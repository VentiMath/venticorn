// Modified for Venticorn.
use std::fmt;

use crate::atom::{Atom, AtomId};
use crate::literal::Literal;

/// A clause is a disjunction (an "or") of literals, universally quantified over some variables.
/// We include the types of the universal variables it is quantified over.
/// It cannot contain existential quantifiers.
#[derive(Debug, Eq, PartialEq, Hash, Clone, serde::Serialize, serde::Deserialize)]
pub struct Clause {
    pub literals: Vec<Literal>,
}

impl fmt::Display for Clause {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.literals.is_empty() {
            return write!(f, "<empty>");
        }
        for (i, literal) in self.literals.iter().enumerate() {
            if i > 0 {
                write!(f, " or ")?;
            }
            write!(f, "{}", literal)?;
        }
        Ok(())
    }
}

/// A canonical clause and the position of each original literal in it.
pub(crate) struct NormalizedClauseTrace {
    pub(crate) clause: Clause,
    pub(crate) trace: ClauseTrace,
}

impl Clause {
    /// Canonicalize a standalone copy without changing its source positions.
    pub fn normalized(&self) -> Self {
        Self::new(self.literals.clone())
    }

    /// Keep binder slots addressable by a separate substitution.
    pub fn normalized_preserving_locals(&self) -> Self {
        Self::new_without_normalizing_ids(self.literals.clone())
    }

    /// Preserve the variable slots shared across a group of clauses.
    /// Only a stand-alone clause can safely renumber its own variables.
    fn new_without_normalizing_ids(literals: Vec<Literal>) -> Self {
        let mut clause = Self { literals };
        clause.clean_literals();
        clause
    }

    pub fn iter_atoms(&self) -> impl Iterator<Item = &Atom> {
        self.literals.iter().flat_map(Literal::iter_atoms)
    }

    /// A fixed point of standalone normalization. Tautologies are a
    /// separate search policy and can still be in normal form.
    pub fn is_normalized(&self) -> bool {
        let mut next = 0usize;
        self.literals
            .iter()
            .all(|l| l.is_normalized() && !l.is_impossible())
            && self.literals.windows(2).all(|p| p[0] < p[1])
            && self.iter_atoms().all(|a| {
                if let Atom::Variable(id) = a {
                    let slot = usize::from(*id);
                    if slot > next {
                        return false;
                    }
                    if slot == next {
                        next += 1;
                    }
                }
                true
            })
    }

    /// Check a normalized clause, not an intermediate proof row.
    pub fn validate(&self) {
        for literal in &self.literals {
            assert!(
                literal.is_normalized(),
                "reversed literal {literal} in clause {self}"
            );
            literal.validate_type();
            assert!(
                !literal.is_impossible() && !literal.is_tautology(),
                "redundant literal in {self}"
            );
        }
        let mut next = 0usize;
        for atom in self.iter_atoms() {
            if let Atom::Variable(id) = atom {
                let id = usize::from(*id);
                assert!(id <= next, "skipped variable in {self}");
                if id == next {
                    next += 1;
                }
            }
        }
        assert!(
            self.literals.windows(2).all(|p| p[0] < p[1]),
            "unsorted clause {self}"
        );
    }

    fn clean_literals(&mut self) {
        self.literals.retain(|l| !l.is_impossible());
        self.literals.sort();
        self.literals.dedup();
    }

    /// Canonicalize a standalone clause after traces have consumed the raw positions.
    pub(crate) fn normalize(&mut self) {
        self.clean_literals();
        self.finish_normalization(None);
    }

    pub fn new(literals: Vec<Literal>) -> Clause {
        let mut clause = Self { literals };
        clause.normalize();
        clause
    }

    /// Normalize the output and return the corresponding original positions.
    pub fn new_with_trace(
        literals: Vec<Literal>,
        trace: Vec<LiteralTrace>,
    ) -> (Self, Vec<LiteralTrace>) {
        let mut positions = ClauseTrace::new(trace);
        let clause = Self::apply_trace(literals, &mut positions);
        (clause, positions.into_inner())
    }

    /// Advance a trace through simplification if the inference supplied one.
    pub fn new_composing_traces(
        literals: Vec<Literal>,
        trace: Option<Vec<LiteralTrace>>,
        updates: &[LiteralTrace],
    ) -> (Self, Option<Vec<LiteralTrace>>) {
        let Some(mut trace) = trace else {
            return (Self::new(literals), None);
        };
        ClauseTrace::compose_entries(&mut trace, updates);
        let (clause, trace) = Self::new_with_trace(literals, trace);
        (clause, Some(trace))
    }

    /// Normalize the output of a reduction and advance the caller's original
    /// positions through sorting, deduplication and orientation changes.
    pub fn apply_trace(literals: Vec<Literal>, trace: &mut ClauseTrace) -> Self {
        let NormalizedClauseTrace {
            clause,
            trace: normalized,
        } = Self::normalize_with_trace(literals);
        trace.compose(&normalized);
        clause
    }

    /// Forward the surviving positions through another normalization.
    pub fn update_trace(literals: Vec<Literal>, trace: &mut [LiteralTrace]) -> Clause {
        let NormalizedClauseTrace {
            clause,
            trace: normalized,
        } = Self::normalize_with_trace(literals);
        ClauseTrace::compose_entries(trace, &normalized);
        clause
    }

    /// Preserve input positions through sorting, duplicate removal, and
    /// variable renumbering. The input literals already have their directions.
    pub fn with_trace(literals: Vec<Literal>) -> (Clause, Vec<LiteralTrace>) {
        let NormalizedClauseTrace { clause, trace } = Self::normalize_with_trace(literals);
        (clause, trace.into_inner())
    }

    pub(crate) fn normalize_with_trace(literals: Vec<Literal>) -> NormalizedClauseTrace {
        let mut trace = vec![LiteralTrace::Impossible; literals.len()];

        // Pair each literal with its initial index.
        let mut indexed_literals: Vec<(Literal, usize)> = literals
            .into_iter()
            .enumerate()
            .filter_map(|(i, lit)| {
                if lit.is_impossible() {
                    None
                } else {
                    Some((lit, i))
                }
            })
            .collect();
        indexed_literals.sort_unstable();

        let mut output_literals = Vec::with_capacity(indexed_literals.len());
        for (literal, input_index) in indexed_literals {
            if !output_literals.is_empty() {
                let last_index = output_literals.len() - 1;
                if literal == output_literals[last_index] {
                    // This literal is a duplicate, but it is in the output.
                    trace[input_index] = LiteralTrace::Output {
                        index: last_index,
                        flipped: false,
                    };
                    continue;
                }
            }
            let output_index = output_literals.len();
            output_literals.push(literal);
            trace[input_index] = LiteralTrace::Output {
                index: output_index,
                flipped: false,
            };
        }
        let mut c = Clause {
            literals: output_literals,
        };
        c.finish_normalization(Some(&mut trace));
        NormalizedClauseTrace {
            clause: c,
            trace: ClauseTrace::new(trace),
        }
    }

    /// Renaming can reverse an equality or change the order of two
    /// otherwise identical shapes. Only a changed order needs another pass.
    /// Each pass decreases the lexicographic sequence of literals: first-use
    /// numbering minimizes the variable names, then orientation and sorting
    /// choose the smaller representation from a finite set of permutations.
    fn finish_normalization(&mut self, mut trace: Option<&mut [LiteralTrace]>) {
        let mut ids = Vec::new();
        loop {
            ids.clear();
            let mut flips = Vec::new();
            for (i, lit) in self.literals.iter_mut().enumerate() {
                if lit.normalize_var_ids(&mut ids) && trace.is_some() {
                    flips.resize(i + 1, false);
                    flips[i] = true;
                }
            }
            if !flips.is_empty() {
                for entry in trace.as_deref_mut().unwrap() {
                    if let LiteralTrace::Output { index, flipped } = entry {
                        *flipped ^= flips.get(*index).copied().unwrap_or(false);
                    }
                }
            }
            if self.literals.windows(2).all(|p| p[0] <= p[1]) {
                break;
            }
            if let Some(entries) = trace.as_deref_mut() {
                let mut indexed: Vec<_> = self.literals.drain(..).enumerate().collect();
                indexed.sort_unstable_by(|a, b| a.1.cmp(&b.1));
                let mut positions = vec![0; indexed.len()];
                for (old, lit) in indexed {
                    positions[old] = self.literals.len();
                    self.literals.push(lit);
                }
                for entry in entries {
                    if let LiteralTrace::Output { index, .. } = entry {
                        *index = positions[*index];
                    }
                }
            } else {
                self.literals.sort_unstable();
            }
        }
    }

    /// Canonicalize a key without renaming its shared witness prefix.
    /// Output order is independent of the input clause's proof trace.
    pub(crate) fn canonical_with_prefix(self, pinned: usize) -> Self {
        let mut clause = Self::new_without_normalizing_ids(self.literals);
        // Compare both sides before using local numbers to break a tie.
        clause.literals.sort_by(Literal::stable_cmp);
        // Replacing a generated witness can change the literal order.
        // Witness slots are shared, but the remaining universally
        // quantified variables are local to this conjunct.
        let mut slots: Vec<_> = (0..pinned).map(|i| i as AtomId).collect();
        for literal in &mut clause.literals {
            literal.normalize_var_ids(&mut slots);
        }
        // Stable clause order ignores some variable identities. Break
        // ties after witness slots have been restored, then renumber
        // only the local variables in the new encounter order.
        if clause.literals.len() > 1 {
            clause.literals.sort_unstable();
            slots.truncate(pinned);
            for literal in &mut clause.literals {
                literal.normalize_var_ids(&mut slots);
            }
        }
        clause
    }

    /// Number variables by first occurrence and orient each literal.
    pub(crate) fn normalize_var_ids(&mut self) {
        let mut ids = Vec::new();
        for literal in &mut self.literals {
            literal.normalize_var_ids(&mut ids);
        }
    }

    /// Pattern keys have already chosen a direction for each equality.
    pub(crate) fn normalize_var_ids_no_flip(&mut self) {
        let mut var_ids = Vec::new();
        for literal in &mut self.literals {
            literal.left.normalize_var_ids(&mut var_ids);
            literal.right.normalize_var_ids(&mut var_ids);
        }
    }

    /// An unsatisfiable clause. Like a lone "false".
    pub fn impossible() -> Clause {
        Clause::new(vec![])
    }

    /// Parse a structural clause fixture without checking declarations.
    /// Use parse_with_context for type-checked input.
    pub fn parse(s: &str) -> Clause {
        Clause::new(
            s.split(" or ")
                .map(|x| Literal::parse(x))
                .collect::<Vec<_>>(),
        )
    }

    /// Sort by the unsigned relations while carrying each original sign.
    /// Do not normalize again here. Equalities on the same terms with
    /// opposite signs must retain their two distinct positions.
    pub fn extract_polarity(&self) -> (Clause, Vec<bool>) {
        let mut pairs: Vec<_> = self
            .literals
            .iter()
            .map(Literal::extract_polarity)
            .collect();
        pairs.sort_unstable_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
        let (literals, signs) = pairs.into_iter().unzip();
        (Clause { literals }, signs)
    }
    pub fn num_quantifiers(&self) -> AtomId {
        let mut answer = 0;
        for literal in &self.literals {
            answer = answer.max(literal.num_quantifiers());
        }
        answer
    }

    pub fn is_tautology(&self) -> bool {
        // Find the index of the first positive literal
        if let Some(first_pos) = self.literals.iter().position(|x| x.positive) {
            // Check for (!p, p) pairs which cause a tautology
            for neg_literal in &self.literals[0..first_pos] {
                for pos_literal in &self.literals[first_pos..] {
                    if neg_literal.left == pos_literal.left
                        && neg_literal.right == pos_literal.right
                    {
                        return true;
                    }
                }
            }
        }

        self.literals.iter().any(|x| x.is_tautology())
    }

    pub fn is_impossible(&self) -> bool {
        self.literals.is_empty()
    }

    pub fn atom_count(&self) -> u32 {
        self.literals.iter().map(|x| x.atom_count()).sum()
    }

    pub fn len(&self) -> usize {
        self.literals.len()
    }

    pub fn has_any_variable(&self) -> bool {
        self.literals.iter().any(|x| x.has_any_variable())
    }

    /// Witnesses in first-use order, including function heads and arguments.
    pub fn find_synthetics(&self) -> Vec<AtomId> {
        fn visit(term: &crate::term::Term, ids: &mut Vec<AtomId>) {
            if let Atom::Symbol(crate::atom::Symbol::Synthetic(id)) = term.get_head() {
                if !ids.contains(id) {
                    ids.push(*id);
                }
            }
            for arg in term.args() {
                visit(arg, ids);
            }
        }
        let mut ids = Vec::new();
        for lit in &self.literals {
            visit(&lit.left, &mut ids);
            visit(&lit.right, &mut ids);
        }
        ids
    }

    pub fn has_synthetic(&self) -> bool {
        self.literals.iter().any(|x| x.has_synthetic())
    }

    pub fn has_scoped_constant(&self) -> bool {
        self.literals.iter().any(|x| x.has_scoped_constant())
    }

    /// Whether this clause contains every literal of the other clause exactly.
    pub fn contains(&self, other: &Clause) -> bool {
        for literal in &other.literals {
            if !self.literals.iter().any(|x| x == literal) {
                return false;
            }
        }
        true
    }

    /// Whether any top level term has the given atom as its head.
    pub fn has_head(&self, atom: &Atom) -> bool {
        self.literals.iter().any(|x| x.has_head(atom))
    }

    /// Whether we are willing to turn this clause into a line of code in a proof.
    pub fn is_printable(&self) -> bool {
        if self.len() > 1 {
            return false;
        }
        if self.has_synthetic() {
            return false;
        }
        true
    }
}

pub use super::trace::{ClauseTrace, LiteralTrace};

#[cfg(test)]
mod trace_tests {
    #[test]
    fn pattern_numbering_keeps_the_selected_direction() {
        let mut pattern = Clause {
            literals: vec![Literal::parse("not x0(x2)"), Literal::parse("x1 = x2")],
        };
        let mut ordinary = pattern.clone();
        pattern.normalize_var_ids_no_flip();
        ordinary.normalize_var_ids();
        assert_eq!(pattern.literals[0], ordinary.literals[0]);
        assert!(!pattern.literals[1].is_normalized());
        pattern.literals[1].flip();
        assert_eq!(pattern, ordinary);
    }

    #[test]
    fn every_duplicate_follows_reorientation_and_sorting() {
        let row = |s: &str| s.split(" or ").map(Literal::parse).collect::<Vec<_>>();
        let inputs = row("not x0(x2) or c0(x0,x1,x2) or x1 = x2 or x1 = x2");
        let crate::clause::NormalizedClauseTrace { clause, trace } =
            Clause::normalize_with_trace(inputs.clone());
        assert_eq!(trace[2], trace[3]);
        assert!(matches!(
            trace[2],
            LiteralTrace::Output { flipped: true, .. }
        ));
        trace.validate(&inputs, &clause);
        assert_eq!(clause, Clause::new(inputs));
        assert_eq!(clause, Clause::new(clause.literals.clone()));

        let inputs = row("not c3(x2) or c1(x0) or c1(x2) or c1(x1)");
        let crate::clause::NormalizedClauseTrace { clause, trace } =
            Clause::normalize_with_trace(inputs.clone());
        trace.validate(&inputs, &clause);
        assert_eq!(clause, Clause::new(inputs));
        assert_eq!(clause, Clause::new(clause.literals.clone()));
        assert_eq!(
            trace[2],
            LiteralTrace::Output {
                index: 1,
                flipped: false
            }
        );
    }

    #[test]
    fn earlier_literals_can_reverse_a_later_variable_equality() {
        let mut ids = Vec::new();
        let mut first = Literal::parse("not x0(x2)");
        let mut next = Literal::parse("c0(x0, x1, x2)");
        let mut last = Literal::parse("x1 = x2");
        assert!(!first.normalize_var_ids(&mut ids));
        assert!(!next.normalize_var_ids(&mut ids));
        assert!(last.normalize_var_ids(&mut ids));
        assert_eq!(last, Literal::parse("x1 = x2"));
        assert_eq!(ids, [0, 2, 1]);
    }

    #[test]
    fn normalization_traces_cover_every_output_and_preserve_sign() {
        let inputs = vec![
            Literal::parse("c1 = c2"),
            Literal::parse("x0 != x0"),
            Literal::parse("c3 != c4"),
            Literal::parse("c1 = c2"),
        ];
        let crate::clause::NormalizedClauseTrace { clause, trace } =
            Clause::normalize_with_trace(inputs.clone());
        assert_eq!(clause, Clause::new(inputs.clone()));
        clause.validate();
        trace.validate(&inputs, &clause);
        let mut wrong = clause.clone();
        wrong.literals[0].positive ^= true;
        assert!(std::panic::catch_unwind(|| trace.validate(&inputs, &wrong)).is_err());
        wrong = clause;
        wrong.literals.push(Literal::parse("c5 = c6"));
        assert!(std::panic::catch_unwind(|| trace.validate(&inputs, &wrong)).is_err());
    }

    #[test]
    fn atom_order_includes_nested_heads_and_both_sides() {
        let clause = Clause::parse("c1(x4,c2(x3)) = x3");
        let atoms: Vec<_> = clause.iter_atoms().map(ToString::to_string).collect();
        assert_eq!(atoms, ["c1", "x0", "c2", "x1", "x1"]);
        clause.validate();
        let gap = Clause {
            literals: vec![Literal::parse("c1(x1) = x1")],
        };
        assert!(std::panic::catch_unwind(|| gap.validate()).is_err());
    }

    #[test]
    fn composing_traces_accumulates_each_reversal_once() {
        use LiteralTrace::*;
        let mut trace = ClauseTrace::new(vec![
            Output {
                index: 1,
                flipped: true,
            },
            Output {
                index: 0,
                flipped: true,
            },
            Impossible,
            Eliminated {
                step: 8,
                flipped: false,
            },
        ]);
        trace.compose(&ClauseTrace::new(vec![
            Eliminated {
                step: 1,
                flipped: false,
            },
            Output {
                index: 0,
                flipped: true,
            },
        ]));
        assert_eq!(
            trace.as_slice(),
            &[
                Output {
                    index: 0,
                    flipped: false
                },
                Eliminated {
                    step: 1,
                    flipped: true
                },
                Impossible,
                Eliminated {
                    step: 8,
                    flipped: false
                }
            ]
        );
    }

    #[test]
    fn boolean_reduction_requires_evidence_for_disappearing_binders() {
        use crate::term::{Term, BOOL};
        let var = |i| Term::atom(BOOL, Atom::Variable(i));
        let opaque = Term::atom(crate::term::ClosedType::new(4), Atom::Variable(2));
        for (guard, expected) in [(var(0), true), (var(2), true), (opaque, false)] {
            let clause = Clause {
                literals: vec![
                    Literal::equals(var(0), var(1)),
                    Literal::not_equals(guard.clone(), guard),
                ],
            };
            for polarity in [true, false] {
                assert_eq!(clause.boolean_reduction(0, polarity).is_some(), expected);
            }
        }
    }

    #[test]
    fn boolean_reduction_preserves_truth_and_bystanders() {
        use crate::term::{Term, BOOL};
        let var = |i| Term::atom(BOOL, Atom::Variable(i));
        let guard = Literal::positive(var(2));
        for equal in [true, false] {
            let pivot = Literal::new(equal, var(0), var(1));
            let c = Clause {
                literals: vec![guard.clone(), pivot.clone(), guard.clone()],
            };
            let rows = [
                c.boolean_reduction(1, true).unwrap(),
                c.boolean_reduction(1, false).unwrap(),
            ];
            for row in &rows {
                assert_eq!(row.len(), 4);
                assert_eq!(row[0], guard);
                assert_eq!(row[3], guard);
                assert!(row[1].right.is_true() && row[2].right.is_true());
                assert_eq!(row[1].left, pivot.left);
                assert_eq!(row[2].left, pivot.right);
            }
            for a in [false, true] {
                for b in [false, true] {
                    for g in [false, true] {
                        let actual = rows
                            .iter()
                            .all(|row| g || row[1].positive == a || row[2].positive == b);
                        assert_eq!(actual, g || ((a == b) == equal));
                    }
                }
            }
            assert!(c.boolean_reduction(0, false).is_none());
            assert!(c.boolean_reduction(3, false).is_none());
        }
        assert!(Clause::parse("c0 = c1")
            .boolean_reduction(0, true)
            .is_none());
    }
    #[test]
    fn ordinary_clauses_compact_variables_after_cleaning() {
        let input = ["c1(x3)", "c1(x3)", "x3 != x3"]
            .map(Literal::parse)
            .to_vec();
        let raw = Clause::new_without_normalizing_ids(input.clone());
        assert_eq!(raw.literals, [Literal::parse("c1(x3)")]);
        assert_eq!(Clause::new(input), Clause::parse("c1(x0)"));
    }

    #[test]
    fn factoring_specializes_other_literals_in_the_same_scope() {
        let original = Clause::parse("c3(x0) = c1 or c3(c2) = c0 or c4(x0)");
        let consequences = original.equality_factorings();
        assert!(consequences
            .iter()
            .any(|c| c.literals.contains(&Literal::parse("c4(c2)")) && !c.has_any_variable()));
        assert!(Clause::parse("c2 = c1 or c2 != c0")
            .equality_factorings()
            .is_empty());
    }

    #[test]
    fn resolution_shares_a_substitution_across_surviving_literals() {
        let clause = Clause::parse("c0(x0) != c0(x1) or c1(x0) or c2(x1)");
        assert_eq!(
            clause.equality_resolutions(),
            [Clause::parse("c1(x0) or c2(x0)")]
        );
        assert!(Clause::parse("x0 != c1(x0) or c2(x0)")
            .equality_resolutions()
            .is_empty());
    }

    use super::*;
    #[test]
    fn a_single_position_retains_its_orientation_unless_impossible() {
        let (_, trace) = Clause::from_traced_literal(Literal::parse("c3 = c1"), true);
        assert_eq!(
            trace,
            [LiteralTrace::Output {
                index: 0,
                flipped: true
            }]
        );
        let (clause, trace) = Clause::from_traced_literal(Literal::parse("c1 != c1"), true);
        assert!(clause.is_impossible());
        assert_eq!(trace, [LiteralTrace::Impossible]);
    }

    #[test]
    fn traced_normalization_agrees_with_the_plain_constructor() {
        let inputs = vec![
            Literal::parse("c3(x7)"),
            Literal::parse("x1 != x1"),
            Literal::parse("c2(x8)"),
            Literal::parse("c3(x7)"),
        ];
        let plain = Clause::new(inputs.clone());
        let (traced, map) = Clause::with_trace(inputs);
        assert_eq!(plain, traced);
        assert_eq!(map[1], LiteralTrace::Impossible);
        assert_eq!(map[0], map[3]);
        assert_ne!(map[0], map[2]);
        assert_eq!(plain.len(), 2);
    }
}

impl Clause {
    /// Normalize a single inference result in its premise's orientation.
    pub fn from_traced_literal(literal: Literal, flipped: bool) -> (Self, Vec<LiteralTrace>) {
        Self::new_with_trace(
            vec![literal],
            vec![LiteralTrace::Output { index: 0, flipped }],
        )
    }

    /// Preserve shared variable positions across the entire witness group.
    /// Ordinary clause normalization would renumber each clause separately.
    pub fn with_variable_prefix(
        &self,
        prefix: &crate::atom::VariablePrefix,
    ) -> Result<Self, &'static str> {
        Ok(Self {
            literals: self
                .literals
                .iter()
                .map(|lit| lit.with_variable_prefix(prefix))
                .collect::<Result<_, _>>()?,
        })
    }
}

#[test]
fn variable_prefix_preserves_function_types_and_nested_sharing() {
    use crate::term::Term;
    let symbol = Atom::Symbol(crate::atom::Symbol::Synthetic(8));
    let prefix = crate::atom::VariablePrefix::new(&[
        Atom::Symbol(crate::atom::Symbol::Synthetic(9)),
        symbol,
    ])
    .unwrap();
    use crate::{
        acorn_type::AcornType,
        term::{BOOL, EMPTY},
    };
    let signature = crate::kernel::type_store::TypeStore::new().add_type(&AcornType::functional(
        vec![AcornType::Empty],
        AcornType::Bool,
    ));
    let function = Term::new(
        BOOL,
        signature,
        symbol,
        vec![Term::atom(EMPTY, Atom::Variable(0))],
    );
    let result = Term::new(
        BOOL,
        signature,
        Atom::Variable(1),
        vec![Term::atom(EMPTY, Atom::Variable(2))],
    );
    let literal = Literal::new(false, function.clone(), function);
    let clause = Clause {
        literals: vec![literal],
    };
    let rewritten = clause.with_variable_prefix(&prefix).unwrap();
    assert_eq!(
        rewritten.literals,
        vec![Literal::new(false, result.clone(), result)]
    );
    assert!(clause.has_synthetic());
    assert_eq!(clause.find_synthetics(), vec![8]);
    assert!(rewritten.find_synthetics().is_empty());
}

#[test]
fn typed_clauses_round_trip_through_json() {
    let mut clause = Clause::parse("g1(x0, s2) != c0 or g3(x0)");
    let t = &clause.literals[0].left;
    clause.literals[0].left = crate::term::Term::new(
        t.get_term_type(),
        crate::kernel::type_store::TypeStore::new().add_type(
            &crate::acorn_type::AcornType::functional(
                vec![crate::acorn_type::AcornType::Bool; t.args().len().max(1)],
                crate::acorn_type::AcornType::Bool,
            ),
        ),
        t.head(),
        t.args().to_vec(),
    );
    let json = serde_json::to_string(&clause).unwrap();
    assert_eq!(serde_json::from_str::<Clause>(&json).unwrap(), clause);
    assert!(serde_json::from_str::<Clause>(r#"{"literals":[{}]}"#).is_err());
}

#[test]
fn in_place_normalization_matches_construction() {
    let mut clause = Clause {
        literals: vec![
            Literal::parse("c0(x4)"),
            Literal::parse("x4 != x4"),
            Literal::parse("c0(x4)"),
        ],
    };
    let expected = Clause::new(clause.literals.clone());
    clause.normalize();
    assert_eq!(clause, expected);
    assert_eq!(clause, Clause::parse("c0(x0)"));
    clause.normalize();
    assert_eq!(clause, expected);
}

#[test]
fn signed_relations_round_trip_after_sorting() {
    let original = Clause::parse("c0 or not c2 or c3 != c4");
    let (key, signs) = original.extract_polarity();
    assert!(key.literals.iter().all(|l| l.positive));
    let recovered = Clause::new(
        key.literals
            .into_iter()
            .zip(signs)
            .map(|(mut l, p)| {
                l.positive = p;
                l
            })
            .collect(),
    );
    assert_eq!(original, recovered);
    assert_eq!(
        Clause::parse("not c0 or c2 or c3 = c4")
            .extract_polarity()
            .0,
        original.extract_polarity().0
    );
}

#[test]
fn extensionality_requires_independent_inputs() {
    let yes = Clause::parse("c1(x0, x1) = c2(x0, x1)");
    assert_eq!(yes.extensionality(), Some(Literal::parse("c1 = c2")));
    for no in [
        "c1(x0) != c2(x0)",
        "c1(c0) = c2(c0)",
        "c1(x0, x0) = c2(x0, x0)",
        "c1(x0) = c2(x1)",
        "c1(x0) = c2(x0) or c3",
        "c1(x0(c0)) = c2(x0(c0))",
        "x0(x0) = c2(x0)",
        "c1(x0, x1) = c2(x1, x0)",
    ] {
        assert_eq!(Clause::parse(no).extensionality(), None, "{no}");
    }
}

#[test]
fn extensionality_requires_a_closed_prefix() {
    for no in [
        "c2(x0, x0) = c1(x0)",
        "c2(c3(x0), x0) = c1(x0)",
        "c2(c3(x1), x0) = c1(x0)",
        "c2(c3, x0) = c1(c4, x0)",
    ] {
        assert_eq!(Clause::parse(no).extensionality(), None, "{no}");
    }
    let mut clause = Clause::parse("c2(c3, x0) = c1(x0)");
    let got = clause.extensionality().unwrap();
    assert_eq!(got, Literal::parse("c2(c3) = c1"));
    let unit = &mut clause.literals[0];
    std::mem::swap(&mut unit.left, &mut unit.right);
    assert_eq!(clause.extensionality(), Some(got));
}

/// The fully typed representation used in search and certificate checking.
pub use Clause as FatClause;

impl Clause {
    /// Check the shared input scope before simplifying or renumbering.
    pub fn with_context(
        literals: Vec<Literal>,
        context: &super::local_context::LocalContext,
    ) -> Result<Self, &'static str> {
        context.check_literals(&literals)?;
        Ok(Self::new(literals))
    }
}

impl Clause {
    /// Derive the scope from the current literals so edits cannot leave a stale cache.
    pub fn get_local_context(&self) -> Result<super::local_context::LocalContext, &'static str> {
        super::local_context::LocalContext::from_literals(&self.literals)
    }
}

impl Clause {
    /// Preserve input positions for a trace. No simplification or reorientation.
    pub fn from_literals_unnormalized(
        literals: Vec<Literal>,
        local: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<Self, &'static str> {
        let clause = Self { literals };
        clause.validate_in(local, kernel)?;
        Ok(clause)
    }
    pub fn validate_in(
        &self,
        local: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<(), &'static str> {
        for lit in &self.literals {
            if lit
                .left
                .iter_vars()
                .chain(lit.right.iter_vars())
                .any(|(_, ty)| ty == crate::term::EMPTY)
            {
                return Err("variable has Empty type");
            }
            lit.validate_in(local, kernel)?;
        }
        Ok(())
    }
}

impl Clause {
    /// Check input declarations before a factoring and verify the renumbered outputs.
    pub fn equality_factorings_in(
        &self,
        local: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<Vec<Self>, &'static str> {
        self.validate_in(local, kernel)?;
        let clauses = self.equality_factorings();
        for c in &clauses {
            c.validate_in(&c.get_local_context()?, kernel)?;
        }
        Ok(clauses)
    }
}
#[test]
fn factoring_rejects_a_foreign_signature_before_simplifying() {
    use crate::acorn_type::AcornType;
    let (k, terms) =
        super::kernel_context::KernelContext::test_constants(&[AcornType::Bool], false);
    let c = Clause {
        literals: vec![Literal::positive(terms[0].clone())],
    };
    let local = c.get_local_context().unwrap();
    assert!(c.equality_factorings_in(&local, &k).unwrap().is_empty());
    assert!(c
        .equality_factorings_in(&local, &super::kernel_context::KernelContext::new())
        .is_err());
}

impl Clause {
    pub fn parse_with_context(
        s: &str,
        local: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<Self, &'static str> {
        let clause = super::compact_clause::ThinClause::parse_with_context(s, local, kernel)?
            .materialize(kernel)?;
        #[cfg(any(test, feature = "validate"))]
        clause.validate_in(&clause.get_local_context()?, kernel)?;
        Ok(clause)
    }
}

#[test]
fn checked_clause_parsing_rejects_bad_signatures_before_normalizing() {
    use crate::{acorn_type::AcornType, kernel::kernel_context::KernelContext};
    let mut k = KernelContext::new();
    let b = AcornType::Bool;
    k.test_symbols(&["left", "right"], &b);
    k.test_symbol("predicate", AcornType::functional(vec![b.clone()], b));
    let mut parse = |s: &str| k.test_clause(s, &[]);
    for text in [
        "c0(c1)",
        "c2 = c0",
        "c2(c2)",
        "x0 = c0",
        "c2(c1,c0)",
        "c0(c1) = c0(c1)",
    ] {
        assert!(parse(text).is_err(), "{text}");
    }
    assert_eq!(parse("c2(c0) = c1").unwrap().len(), 1);
}

#[test]
fn empty_placeholders_cannot_serve_as_clause_variables() {
    use super::{kernel_context::KernelContext, local_context::LocalContext};
    use crate::{
        atom::Atom,
        literal::Literal,
        term::{Term, EMPTY},
    };
    let var = Term::atom(EMPTY, Atom::Variable(0));
    let c = Clause {
        literals: vec![Literal::positive(var)],
    };
    assert_eq!(
        c.validate_in(&LocalContext::new(vec![EMPTY]), &KernelContext::new()),
        Err("variable has Empty type")
    );
}

#[test]
fn extensionality_depends_on_distinct_inputs_not_their_numbering() {
    use crate::term::Term;
    let eq = |a, b| Clause {
        literals: vec![Literal::equals(Term::parse(a), Term::parse(b))],
    };
    assert!(eq("c0(c4, x8, x3)", "c1(x8, x3)")
        .extensionality()
        .is_some());
    assert!(eq("c0(c4, x8, x8)", "c1(x8, x8)")
        .extensionality()
        .is_none());
}

#[test]
fn pinned_slots_survive_when_a_local_appears_first() {
    // Clause::parse would already renumber every slot by first use.
    let raw = |text| Clause::new_without_normalizing_ids(vec![Literal::parse(text)]);
    let a = raw("c1(x2, x1, x0)").canonical_with_prefix(2);
    let b = raw("c1(x3, x1, x0)").canonical_with_prefix(2);
    assert_eq!(a, b);
    assert_ne!(a, raw("c1(x2, x0, x1)").canonical_with_prefix(2));
}

#[test]
fn eliminating_a_literal_keeps_the_types_of_reordered_binders() {
    use crate::term::{ClosedType, Term, BOOL};
    let x = Term::atom(ClosedType::new(4), Atom::Variable(7));
    let y = Term::atom(BOOL, Atom::Variable(3));
    let mut predicate = Term::parse("c3(x0)");
    predicate = Term::new(
        BOOL,
        predicate.get_head_type(),
        predicate.head(),
        vec![x.clone()],
    );
    let inputs = vec![
        Literal::new(false, x.clone(), x),
        Literal::negative(predicate),
        Literal::positive(y),
    ];
    let crate::clause::NormalizedClauseTrace { clause, trace } =
        Clause::normalize_with_trace(inputs.clone());
    assert_eq!(clause, Clause::new(inputs.clone()));
    assert_eq!(clause.len(), 2);
    let ctx = clause.get_local_context().unwrap();
    assert_eq!(ctx.types().len(), 2);
    for (id, ty) in clause
        .literals
        .iter()
        .flat_map(|l| l.left.iter_vars().chain(l.right.iter_vars()))
    {
        assert_eq!(ctx.get_var_type(id as usize), Some(ty));
    }
    assert!(ctx.types().contains(&BOOL));
    assert!(ctx.types().contains(&ClosedType::new(4)));
    trace.validate(&inputs, &clause);
}

#[test]
fn cleaning_a_bound_row_keeps_sparse_slots() {
    let row = Clause {
        literals: vec![Literal::parse("c0(x7)"); 2],
    };
    let local = row.normalized_preserving_locals();
    assert_eq!(local.literals, vec![Literal::parse("c0(x7)")]);
    assert_eq!(local.normalized(), Clause::parse("c0(x0)"));
    assert_eq!(row.len(), 2);
}
