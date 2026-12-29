// Modified for Venticorn.
use serde::{Deserialize, Serialize};

use crate::kernel::atom::Atom;
use crate::kernel::compact_literal::ThinLiteral;
use crate::kernel::local_context::LocalContext;

/// A thin clause stores the structure of a clause without type information.
/// Like Clause, it represents a disjunction (an "or") of literals.
/// Type information is stored separately in the TypeStore and SymbolTable,
/// along with a LocalContext that tracks the types of variables in the clause.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub struct ThinClause {
    pub literals: Vec<ThinLiteral>,
    pub context: LocalContext,
}

impl ThinClause {
    pub fn new(literals: Vec<ThinLiteral>, context: LocalContext) -> ThinClause {
        ThinClause { literals, context }
    }

    /// Create an impossible clause (empty clause, represents false).
    pub fn impossible() -> ThinClause {
        ThinClause {
            literals: vec![],
            context: LocalContext::empty(),
        }
    }

    /// Get the number of literals in this clause.
    pub fn len(&self) -> usize {
        self.literals.len()
    }

    pub fn is_empty(&self) -> bool {
        self.literals.is_empty()
    }

    /// Check if this is an empty (impossible) clause.
    pub fn is_impossible(&self) -> bool {
        self.literals.is_empty()
    }

    /// Check if this clause is a tautology (contains a tautological literal or contradictory pair).
    pub fn is_tautology(&self) -> bool {
        self.literals.iter().enumerate().any(|(i, literal)| {
            literal.is_tautology()
                || self.literals[..i]
                    .iter()
                    .any(|other| literal.equals_negated(other))
        })
    }

    /// Check if this clause contains any variables.
    pub fn has_any_variable(&self) -> bool {
        self.literals.iter().any(|x| x.has_any_variable())
    }

    /// Check if this clause contains any local constants.
    pub fn has_scoped_constant(&self) -> bool {
        self.literals.iter().any(|x| x.has_scoped_constant())
    }

    /// Check if this clause contains any synthetic atoms.
    pub fn has_synthetic(&self) -> bool {
        self.literals.iter().any(|x| x.has_synthetic())
    }

    /// Count the total number of atoms across all literals.
    pub fn atom_count(&self) -> usize {
        self.literals.iter().map(|x| x.atom_count()).sum()
    }

    /// Get the least unused variable index.
    pub fn least_unused_variable(&self) -> usize {
        self.literals
            .iter()
            .map(|x| x.least_unused_variable())
            .max()
            .unwrap_or(0)
    }

    /// Iterate over all atoms in all literals.
    pub fn iter_atoms(&self) -> impl Iterator<Item = &Atom> + '_ {
        self.literals
            .iter()
            .flat_map(|literal| literal.iter_atoms())
    }

    /// Check if this clause contains all literals from another clause.
    pub fn contains(&self, other: &ThinClause) -> bool {
        if !other.literals.is_empty() && self.context != other.context {
            return false;
        }
        for literal in &other.literals {
            if !self.literals.iter().any(|x| x == literal) {
                return false;
            }
        }
        true
    }

    /// Check if any top level term has the given atom as its head.
    pub fn has_head(&self, atom: &Atom) -> bool {
        for literal in &self.literals {
            if literal.left.get_head_atom() == atom || literal.right.get_head_atom() == atom {
                return true;
            }
        }
        false
    }
}

#[test]
fn complements_are_order_independent_and_variables_have_local_types() {
    use super::compact_term::ThinTerm;
    use crate::term::{BOOL, EMPTY};
    let p = ThinLiteral::positive(ThinTerm::atom(Atom::Variable(0)));
    let yes = LocalContext::booleans(1);
    let no = LocalContext::new(vec![EMPTY]);
    let clause = ThinClause::new(vec![p.clone(), p.negate()], yes.clone());
    assert!(clause.is_tautology());
    assert_eq!(clause.atom_count(), 2);
    assert_eq!(clause.context.get_var_type(0), Some(BOOL));
    assert_eq!(clause.context.get_var_type(1), None);
    assert!(!clause.contains(&ThinClause::new(vec![p], no)));
    assert!(clause.contains(&ThinClause::impossible()));
}

/// Compact clauses may enter the typed kernel only with a complete,
/// matching signature for both sides of every literal. This conversion
/// preserves positions and orientation. It establishes no proof premises.
impl ThinClause {
    pub fn materialize(
        &self,
        table: &super::symbol_table::SymbolTable,
    ) -> Result<crate::clause::Clause, &'static str> {
        self.context.validate_in(table.type_store())?;
        let mut literals = Vec::with_capacity(self.literals.len());
        for literal in &self.literals {
            let left = literal.left.materialize(&self.context, table)?;
            let right = literal.right.materialize(&self.context, table)?;
            if left.get_term_type() != right.get_term_type() {
                return Err("incompatible literal types");
            }
            literals.push(crate::literal::Literal {
                positive: literal.positive,
                left,
                right,
            });
        }
        Ok(crate::clause::Clause { literals })
    }
}

#[test]
fn materialize_checks_argument_order_signatures_and_orientation() {
    use super::compact_term::{
        ThinTerm,
        ThinTermComponent::{Application, Atom as Leaf},
    };
    use crate::acorn_type::AcornType;
    use crate::term::{BOOL, EMPTY};
    let mut table = super::symbol_table::SymbolTable::new();
    let function = table.add_type(&AcornType::new_functional(
        vec![AcornType::Bool],
        AcornType::Bool,
    ));
    let f = Leaf(Atom::Variable(0));
    let a = Leaf(Atom::True);
    let term = ThinTerm::new(vec![f, Application { span: 3 }, f, a]).unwrap();
    let lit = ThinLiteral::oriented(false, ThinTerm::atom(Atom::True), term);
    let valid = ThinClause::new(vec![lit.clone()], LocalContext::new(vec![function]));
    let clause = valid.materialize(&table).unwrap();
    let l = &clause.literals[0];
    assert!(!l.positive);
    assert!(l.left.is_true());
    assert_eq!(l.right.get_term_type(), BOOL);
    assert_eq!(l.right.get_head_type(), function);
    assert!(l.right.get_arg(0).get_arg(0).is_true());
    table.check_clause(&clause);
    assert!(ThinClause::new(vec![lit], LocalContext::booleans(1))
        .materialize(&table)
        .is_err());
    let bad = ThinLiteral::positive(ThinTerm::atom(Atom::Variable(0)));
    assert!(ThinClause::new(vec![bad], LocalContext::new(vec![EMPTY]))
        .materialize(&table)
        .is_err());
}

use std::fmt;
impl fmt::Display for ThinClause {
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

impl ThinClause {
    /// Renumber the variable types in lockstep with occurrences. Reject a
    /// malformed input before changing it, even if simplification would erase it.
    pub fn normalize(&mut self) -> Result<(), &'static str> {
        if self.least_unused_variable() > self.context.len() {
            return Err("unbound variable");
        }
        for lit in &mut self.literals {
            if !lit.is_normalized() {
                lit.flip();
            }
        }
        self.literals.retain(|l| !l.is_impossible());
        self.literals.sort_unstable();
        self.literals.dedup();
        loop {
            self.normalize_var_ids_no_flip()?;
            for lit in &mut self.literals {
                if !lit.is_normalized() {
                    lit.flip();
                }
            }
            if self.literals.windows(2).all(|w| w[0] <= w[1]) {
                return Ok(());
            }
            self.literals.sort_unstable();
        }
    }
}
#[test]
fn normalization_preserves_slots_and_rejects_missing_variables() {
    use super::compact_term::ThinTerm;
    use crate::term::{BOOL, EMPTY};
    let y = ThinTerm::atom(Atom::Variable(1));
    let lit = ThinLiteral::positive(y);
    let mut c = ThinClause::new(vec![lit.clone(), lit], LocalContext::booleans(1));
    let original = c.clone();
    assert_eq!(c.normalize(), Err("unbound variable"));
    assert_eq!(c, original);
    c.context = LocalContext::new(vec![EMPTY, BOOL]);
    c.normalize().unwrap();
    assert_eq!(c.context.types(), [BOOL]);
    assert_eq!(c.to_string(), "x0");
    let once = c.clone();
    c.normalize().unwrap();
    assert_eq!(c, once);
}

impl ThinClause {
    pub fn with_context(
        literals: Vec<ThinLiteral>,
        context: &LocalContext,
    ) -> Result<Self, &'static str> {
        let mut clause = Self::new(literals, context.clone());
        clause.normalize()?;
        Ok(clause)
    }
}

impl ThinClause {
    pub fn get_local_context(&self) -> &LocalContext {
        &self.context
    }
}

impl ThinClause {
    /// Retain unused declarations as well as occurrence order until normalization.
    pub fn from_typed(
        clause: &crate::clause::Clause,
        context: LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<Self, &'static str> {
        clause.validate_in(&context, kernel)?;
        use super::compact_term::ThinTerm;
        let mut literals = Vec::with_capacity(clause.len());
        for l in &clause.literals {
            literals.push(ThinLiteral {
                positive: l.positive,
                left: ThinTerm::encode(&l.left)?,
                right: ThinTerm::encode(&l.right)?,
            });
        }
        Ok(Self { context, literals })
    }
}
#[test]
fn compact_storage_keeps_raw_trace_positions() {
    use crate::term::{Term, BOOL};
    let kernel = super::kernel_context::KernelContext::new();
    let context = LocalContext::booleans(2);
    let l = crate::literal::Literal {
        positive: false,
        left: Term::new_true(),
        right: Term::atom(BOOL, Atom::Variable(1)),
    };
    let c =
        crate::clause::Clause::from_literals_unnormalized(vec![l.clone(), l], &context, &kernel)
            .unwrap();
    assert!(ThinClause::from_typed(&c, LocalContext::empty(), &kernel).is_err());
    let encoded = ThinClause::from_typed(&c, context, &kernel).unwrap();
    assert_eq!(encoded.len(), 2);
    assert_eq!(encoded.literals[0].right.atomic_variable(), Some(1));
    assert_eq!(encoded.materialize(&kernel).unwrap(), c);
}

impl ThinClause {
    /// Compact the declarations without moving or reversing a trace position.
    pub fn normalize_var_ids_no_flip(&mut self) -> Result<(), &'static str> {
        let (indices, projected) = self.context.variable_projection(self.iter_atoms())?;
        for lit in &mut self.literals {
            lit.left = lit.left.remap_variables(&indices)?;
            lit.right = lit.right.remap_variables(&indices)?;
        }
        self.context = projected;
        Ok(())
    }

    pub fn validate_in(
        &self,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<(), &'static str> {
        self.context.validate_in(kernel.type_store())?;
        for literal in &self.literals {
            literal.validate_in(&self.context, kernel)?;
        }
        Ok(())
    }
    pub fn from_literals_unnormalized(
        literals: Vec<ThinLiteral>,
        context: LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<Self, &'static str> {
        let c = Self { literals, context };
        c.validate_in(kernel)?;
        Ok(c)
    }
}
#[test]
fn compact_trace_remapping_keeps_direction_and_multiplicity() {
    use super::compact_term::ThinTerm;
    use crate::term::BOOL;
    let k = super::kernel_context::KernelContext::new();
    let lit = ThinLiteral::oriented(true, ThinTerm::new_true(), ThinTerm::new_variable(2));
    let mut c = ThinClause::from_literals_unnormalized(
        vec![lit.clone(), lit],
        LocalContext::booleans(3),
        &k,
    )
    .unwrap();
    c.normalize_var_ids_no_flip().unwrap();
    assert!(c.literals[0].left.is_true());
    assert_eq!(c.literals[1].right.atomic_variable(), Some(0));
    assert_eq!(c.context.types(), vec![BOOL]);
}

impl ThinClause {
    pub(super) fn encode_result(
        c: crate::clause::Clause,
        k: &super::kernel_context::KernelContext,
    ) -> Result<Self, &'static str> {
        Self::from_typed(&c, c.get_local_context()?, k)
    }
    pub fn injectivities(
        &self,
        k: &super::kernel_context::KernelContext,
    ) -> Result<Vec<Self>, &'static str> {
        self.materialize(k)?
            .injectivities_in(Some(k.type_store()))
            .into_iter()
            .map(|c| Self::encode_result(c, k))
            .collect()
    }
    pub fn extensionality(
        &self,
        k: &super::kernel_context::KernelContext,
    ) -> Result<Option<Self>, &'static str> {
        self.materialize(k)?
            .extensionality_with(|ty, arg| ty.apply(k.type_store(), arg))
            .map(|l| Self::encode_result(crate::clause::Clause::new(vec![l]), k))
            .transpose()
    }
    pub fn boolean_reductions(
        &self,
        k: &super::kernel_context::KernelContext,
    ) -> Result<Vec<Self>, &'static str> {
        let mut out = Vec::new();
        self.materialize(k)?.visit_boolean_reductions(|_, _, ls| {
            out.push(Self::encode_result(crate::clause::Clause::new(ls), k))
        });
        out.into_iter().collect()
    }
}
#[test]
fn compact_reductions_use_the_parent_signature() {
    use super::compact_term::ThinTerm;
    let k = super::kernel_context::KernelContext::new();
    let c = ThinClause::new(
        vec![ThinLiteral::equals(
            ThinTerm::new_variable(0),
            ThinTerm::new_variable(1),
        )],
        LocalContext::booleans(2),
    );
    let out = c.boolean_reductions(&k).unwrap();
    assert_eq!(out.len(), 2);
    for row in out {
        row.validate_in(&k).unwrap();
    }
}

impl ThinClause {
    pub fn equality_resolutions(
        &self,
        k: &super::kernel_context::KernelContext,
    ) -> Result<Vec<Self>, &'static str> {
        self.materialize(k)?
            .equality_resolutions_in(Some(k.type_store()))
            .into_iter()
            .map(|c| Self::encode_result(c, k))
            .collect()
    }
    pub fn equality_factorings(
        &self,
        k: &super::kernel_context::KernelContext,
    ) -> Result<Vec<Self>, &'static str> {
        self.materialize(k)?
            .equality_factorings()
            .into_iter()
            .map(|c| Self::encode_result(c, k))
            .collect()
    }
    pub fn normalize_with_trace(
        &self,
        k: &super::kernel_context::KernelContext,
    ) -> Result<(Self, super::trace::ClauseTrace), &'static str> {
        let crate::clause::NormalizedClauseTrace { clause: c, trace } =
            crate::clause::Clause::normalize_with_trace(self.materialize(k)?.literals);
        Ok((Self::encode_result(c, k)?, trace))
    }
}
#[test]
fn compact_resolution_and_duplicate_traces_agree_with_typed_rules() {
    use super::compact_term::ThinTerm;
    let kernel = super::kernel_context::KernelContext::new();
    let local = LocalContext::booleans(1);
    let lit = ThinLiteral::negative(ThinTerm::new_variable(0));
    let raw = ThinClause::new(vec![lit.clone(), lit], local);
    let (one, trace) = raw.normalize_with_trace(&kernel).unwrap();
    assert_eq!(trace.as_slice().len(), 2);
    assert_eq!(one.len(), 1);
    let out = one.equality_resolutions(&kernel).unwrap();
    assert_eq!(out, vec![ThinClause::impossible()]);
}

impl ThinClause {
    pub fn parse_with_context(
        s: &str,
        local: &LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<Self, &'static str> {
        if s.trim() == "<empty>" {
            return Ok(Self::impossible());
        }
        let literals = s
            .split(" or ")
            .map(ThinLiteral::try_parse)
            .collect::<Result<Vec<_>, _>>()?;
        let mut c = Self::from_literals_unnormalized(literals, local.clone(), kernel)?;
        c.normalize()?;
        Ok(c)
    }
}

#[test]
fn extensionality_requires_distinct_functions_and_a_shared_argument() {
    use crate::acorn_type::AcornType;
    let f = AcornType::new_functional(vec![AcornType::Bool], AcornType::Bool);
    let (k, _) = super::kernel_context::KernelContext::test_constants(&[f.clone(), f], true);
    let local = LocalContext::booleans(2);
    let reduce = |s| {
        ThinClause::parse_with_context(s, &local, &k)
            .unwrap()
            .extensionality(&k)
            .unwrap()
    };
    assert!(reduce("c0(x0) = c1(x0)").is_some());
    assert!(reduce("c0(x0) = c0(x1)").is_none());
    assert!(reduce("c0 = c1").is_none());
}

#[test]
fn factoring_projects_the_unifier_output_instead_of_the_input_prefix() {
    use crate::{
        acorn_type::AcornType,
        term::{BOOL, EMPTY},
    };
    // Use an ordinary result type. Boolean comparisons follow the
    // propositional rules instead of equality factoring.
    let result = AcornType::Data(
        crate::acorn_type::Datatype::new(crate::module::ModuleId(2), "Item".into()),
        vec![],
    );
    let f = AcornType::new_functional(vec![AcornType::Bool], result.clone());
    let (k, _) =
        super::kernel_context::KernelContext::test_constants(&[f, result.clone(), result], true);
    let local = LocalContext::new(vec![EMPTY, BOOL, BOOL]);
    let c = ThinClause::from_literals_unnormalized(
        vec![
            ThinLiteral::parse("c0(x1) = c1"),
            ThinLiteral::parse("c0(x2) = c2"),
        ],
        local,
        &k,
    )
    .unwrap();
    let outputs = c.equality_factorings(&k).unwrap();
    assert!(!outputs.is_empty());
    for result in outputs {
        assert_eq!(result.get_local_context().types(), [BOOL]);
        result.materialize(&k).unwrap();
    }
}

#[test]
fn checked_clause_parsers_share_the_same_normalized_scope() {
    let k = super::kernel_context::KernelContext::new();
    let local = LocalContext::booleans(3);
    for text in ["x2 or x2", "not x2 or x1", "x1 = x0", "<empty>", "x3"] {
        let flat = ThinClause::parse_with_context(text, &local, &k).and_then(|c| c.materialize(&k));
        assert_eq!(
            flat,
            crate::clause::Clause::parse_with_context(text, &local, &k)
        );
    }
}

#[test]
fn extensionality_recovers_residual_types_for_two_fixed_prefixes() {
    use crate::acorn_type::AcornType;
    use AcornType::Bool;
    let f = |n| AcornType::new_functional(vec![Bool; n], Bool);
    let (k, _) =
        super::kernel_context::KernelContext::test_constants(&[f(2), f(2), Bool, Bool], true);
    let local = LocalContext::booleans(2);
    let parse = |s| ThinClause::parse_with_context(s, &local, &k).unwrap();
    let reduce = |s| parse(s).extensionality(&k).unwrap();
    assert_eq!(
        reduce("c0(c2, x0) = c1(c3, x0)")
            .unwrap()
            .materialize(&k)
            .unwrap(),
        parse("c0(c2) = c1(c3)").materialize(&k).unwrap()
    );
    assert_eq!(
        reduce("c0(c2, x0) = c0(c3, x0)")
            .unwrap()
            .materialize(&k)
            .unwrap(),
        parse("c0(c2) = c0(c3)").materialize(&k).unwrap()
    );
    assert!(reduce("c0(c2, x0) = c0(c2, x0)").is_none());
    assert!(reduce("c0(x0, x0) = c1(c3, x0)").is_none());
    assert!(reduce("c0(c2, x0) != c1(c3, x0)").is_none());
}

#[test]
fn extensionality_aligns_inputs_from_the_right() {
    use crate::acorn_type::AcornType;
    use AcornType::Bool;
    let f = |n| AcornType::new_functional(vec![Bool; n], Bool);
    let (k, _) =
        super::kernel_context::KernelContext::test_constants(&[f(3), f(2), Bool, Bool], true);
    let local = LocalContext::booleans(2);
    let parse = |s| ThinClause::parse_with_context(s, &local, &k).unwrap();
    let reduce = |s| parse(s).extensionality(&k).unwrap();
    let expected = parse("c0(c2, c3) = c1(c2)").materialize(&k).unwrap();
    for s in ["c0(c2, c3, x0) = c1(c2, x0)", "c1(c2, x0) = c0(c2, c3, x0)"] {
        assert_eq!(reduce(s).unwrap().materialize(&k).unwrap(), expected);
    }
    assert!(reduce("c0(c2, x0, x0) = c1(c2, x0)").is_none());
    assert!(reduce("c0(c2, c3, x0) = c1(c2, x1)").is_none());
}
