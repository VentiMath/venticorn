// Modified for Venticorn.
//! Structural inferences share one set of typed rules across storage modes.
use super::{trace::LiteralTrace, typed_clause::Clause, typed_literal::Literal};
impl Clause {
    /// Replace one Boolean comparison by one of its two consequences. Keep
    /// the original variable IDs and order until the inference trace is built.
    pub(crate) fn boolean_reduction(
        &self,
        index: usize,
        left_positive: bool,
    ) -> Option<Vec<Literal>> {
        let pivot = self.literals.get(index)?;
        if pivot.left.get_term_type() != crate::term::BOOL
            || pivot.right.get_term_type() != crate::term::BOOL
            || pivot.left.is_true()
            || pivot.right.is_true()
            || pivot.left == pivot.right
        {
            return None;
        }
        // Both pivot operands survive the split. A raw bystander,
        // however, can disappear during normalization (x != x). Never
        // discard its last binder without independent evidence. Bool
        // always has true. For other types retain the guard, even when
        // another impossible literal mentions the same variable.
        for lit in &self.literals {
            if lit.is_impossible()
                && lit.left.iter_vars().any(|(id, ty)| {
                    if ty == crate::term::BOOL {
                        return false;
                    }
                    !self.literals.iter().any(|other| {
                        !other.is_impossible()
                            && (other.left.has_variable(id) || other.right.has_variable(id))
                    })
                })
            {
                return None;
            }
        }
        let mut out = Vec::with_capacity(self.len() + 1);
        out.extend_from_slice(&self.literals[..index]);
        out.push(Literal::new(
            left_positive,
            pivot.left.clone(),
            crate::term::Term::new_true(),
        ));
        out.push(Literal::new(
            left_positive ^ pivot.positive,
            pivot.right.clone(),
            crate::term::Term::new_true(),
        ));
        out.extend_from_slice(&self.literals[index + 1..]);
        Some(out)
    }

    pub(crate) fn visit_boolean_reductions(&self, mut emit: impl FnMut(usize, bool, Vec<Literal>)) {
        for i in 0..self.len() {
            for positive in [true, false] {
                if let Some(row) = self.boolean_reduction(i, positive) {
                    emit(i, positive, row);
                } else {
                    break;
                }
            }
        }
    }

    pub(crate) fn extensionality(&self) -> Option<Literal> {
        self.extensionality_with(|_, _| None)
    }

    /// Strip a shared suffix of independent universal inputs from a
    /// positive unit. Ground prefixes on both sides need a type lookup.
    pub(crate) fn extensionality_with(
        &self,
        apply: impl Fn(
            crate::term::ClosedType,
            crate::term::ClosedType,
        ) -> Option<crate::term::ClosedType>,
    ) -> Option<Literal> {
        use crate::term::Term;
        let [unit] = self.literals.as_slice() else {
            return None;
        };
        let (a, b) = (&unit.left, &unit.right);
        if !unit.positive
            || a == b
            || a.head().is_variable()
            || b.head().is_variable()
            || a.get_term_type() != b.get_term_type()
        {
            return None;
        }
        let (long, short) = if a.args().len() >= b.args().len() {
            (a, b)
        } else {
            (b, a)
        };
        let mut n = 0;
        for (l, r) in long.args().iter().rev().zip(short.args().iter().rev()) {
            if l != r || l.atomic_variable().is_none() {
                break;
            }
            n += 1;
        }
        if n == 0 {
            return None;
        }
        let (fixed, inputs) = long.args().split_at(long.args().len() - n);
        let other = &short.args()[..short.args().len() - n];
        if fixed.iter().chain(other).any(Term::has_any_variable) {
            return None;
        }
        for (index, arg) in inputs.iter().enumerate() {
            let id = arg.atomic_variable()?;
            if inputs[..index]
                .iter()
                .any(|prev| prev.atomic_variable() == Some(id))
            {
                return None;
            }
        }
        let ty = if other.is_empty() {
            if fixed.is_empty() && long.get_head_type() != short.get_head_type() {
                return None;
            }
            short.get_head_type()
        } else {
            let residual = |term: &Term, args: &[Term]| {
                args.iter().try_fold(term.get_head_type(), |ty, arg| {
                    apply(ty, arg.get_term_type())
                })
            };
            let ty = residual(long, fixed)?;
            if ty != residual(short, other)? {
                return None;
            }
            ty
        };
        Some(Literal::equals(
            Term::new(ty, long.get_head_type(), long.head(), fixed.to_vec()),
            Term::new(ty, short.get_head_type(), short.head(), other.to_vec()),
        ))
    }

    /// The contrapositive of congruence: if there is only one distinct
    /// argument pair in disagreement, that pair must be unequal. Repeated
    /// positions and reversed occurrences express the same condition.
    pub(crate) fn differing_argument(target: &Literal) -> Option<usize> {
        Self::disagreement(target, true)
    }

    fn disagreement(target: &Literal, repeated: bool) -> Option<usize> {
        let (l, r) = (&target.left, &target.right);
        if target.positive
            || l.head() != r.head()
            || l.get_head_type() != r.get_head_type()
            || l.get_term_type() != r.get_term_type()
            || l.num_args() != r.num_args()
        {
            return None;
        }
        let first = l.args().iter().zip(r.args()).position(|(a, b)| a != b)?;
        let (x, y) = (&l.args()[first], &r.args()[first]);
        if x.get_term_type() != y.get_term_type() {
            return None;
        }
        for (a, b) in l.args().iter().zip(r.args()).skip(first + 1) {
            if a != b && (!repeated || (!(a == x && b == y) && !(a == y && b == x))) {
                return None;
            }
        }
        Some(first)
    }

    pub(crate) fn visit_injectivities(
        &self,
        repeated: bool,
        needs_witness: impl Fn(crate::term::ClosedType) -> bool,
        mut emit: impl FnMut(usize, usize, Vec<Literal>, bool),
    ) {
        for (i, target) in self.literals.iter().enumerate() {
            if let Some(j) = Self::disagreement(target, repeated) {
                let mut literals = self.literals.clone();
                let (literal, flipped) = Literal::new_with_flip(
                    false,
                    target.left.args()[j].clone(),
                    target.right.args()[j].clone(),
                );
                literals[i] = literal;
                // From f(x, a) != f(x, b) we may only drop the common
                // argument x if it exists or survives in a side condition.
                // Check the original variable IDs before normalization.
                if target.has_any_variable()
                    && target
                        .left
                        .iter_vars()
                        .chain(target.right.iter_vars())
                        .any(|(id, ty)| {
                            needs_witness(ty)
                                && !literals.iter().any(|lit| {
                                    !lit.is_impossible()
                                        && (lit.left.has_variable(id) || lit.right.has_variable(id))
                                })
                        })
                {
                    continue;
                }
                emit(i, j, literals, flipped);
            }
        }
    }

    pub fn injectivities(&self) -> Vec<Clause> {
        self.injectivities_in(None)
    }

    pub(crate) fn injectivities_in(
        &self,
        store: Option<&crate::type_store::TypeStore>,
    ) -> Vec<Clause> {
        let mut results = vec![];
        self.visit_injectivities(
            true,
            |ty| store.is_some_and(|s| s.needs_witness(ty)),
            |_, _, literals, _| {
                let clause = Clause::new(literals);
                if !clause.is_tautology() {
                    results.push(clause);
                }
            },
        );
        results
    }

    /// Factor the leading equality against a later equality in either direction.
    /// Positions refer to the unreduced pair and the remaining literals.
    pub(crate) fn visit_equality_factorings(
        &self,
        mut emit: impl FnMut(usize, bool, bool, Vec<Literal>, Vec<LiteralTrace>),
    ) {
        use crate::unifier::{Scope, Unifier};
        let Some(st_literal) = self.literals.first() else {
            return;
        };
        // For predicates, unifying the applications can remove duplicate
        // disjuncts under substitution. Unifying the shared truth constant
        // instead would produce a new Boolean comparison for every pair.
        let predicate = st_literal.left.get_term_type() == crate::term::BOOL;
        if !st_literal.positive || (predicate && !st_literal.right.is_true()) {
            return;
        }
        for (first_forwards, s, t) in st_literal.both_term_pairs() {
            for i in 1..self.literals.len() {
                let uv_literal = &self.literals[i];
                if !uv_literal.positive
                    || (predicate
                        && (!uv_literal.right.is_true()
                            || s.is_true()
                            || st_literal.left.head() != uv_literal.left.head()))
                {
                    continue;
                }

                for (second_forwards, u, v) in uv_literal.both_term_pairs() {
                    if predicate && u.is_true() {
                        continue;
                    }
                    // The variables are all in the same scope, which we will call "left".
                    let mut unifier = Unifier::new();
                    if !unifier.unify(Scope::LEFT, s, Scope::LEFT, u) {
                        continue;
                    }
                    let mut literals = Vec::with_capacity(self.len());
                    let mut positions = Vec::with_capacity(self.len());
                    let mut push = |(literal, flipped)| {
                        positions.push(LiteralTrace::Output {
                            index: literals.len(),
                            flipped,
                        });
                        literals.push(literal);
                    };
                    push(Literal::new_with_flip(
                        false,
                        unifier.apply(Scope::LEFT, t),
                        unifier.apply(Scope::LEFT, v),
                    ));
                    push(unifier.apply_with_direction(Scope::LEFT, uv_literal));
                    for (j, lit) in self.literals.iter().enumerate().skip(1) {
                        if j != i {
                            push(unifier.apply_with_direction(Scope::LEFT, lit));
                        }
                    }
                    emit(i, first_forwards, second_forwards, literals, positions);
                }
            }
        }
    }

    /// Return just the normalized, non-tautological consequences for checking.
    pub fn equality_factorings(&self) -> Vec<Clause> {
        let mut results = Vec::new();
        self.visit_equality_factorings(|_, _, _, literals, _| {
            let clause = Clause::new(literals);
            if !clause.is_tautology() && !results.contains(&clause) {
                results.push(clause);
            }
        });
        results
    }

    /// Resolve one negative equality at a time, preserving the position
    /// and orientation of each surviving literal before normalization.
    pub(crate) fn visit_equality_resolutions(
        &self,
        needs_witness: impl Fn(crate::term::ClosedType) -> bool,
        mut emit: impl FnMut(usize, Vec<Literal>, Vec<LiteralTrace>),
    ) {
        use crate::unifier::{Scope, Unifier};
        for i in 0..self.literals.len() {
            // See if we can eliminate the ith literal.
            let literal = &self.literals[i];
            if literal.positive {
                // Negative literals come before positive ones so we're done
                break;
            }

            // The variables are in the same scope, which we will call "left".
            let mut unifier = Unifier::new();
            if !unifier.unify(Scope::LEFT, &literal.left, Scope::LEFT, &literal.right) {
                continue;
            }

            // One position for each original literal, including the pivot.
            let mut literals = Vec::with_capacity(self.len() - 1);
            let mut positions = Vec::with_capacity(self.len());
            for (j, lit) in self.literals.iter().enumerate() {
                if j == i {
                    positions.push(LiteralTrace::Impossible);
                } else {
                    let (literal, flipped) = unifier.apply_with_direction(Scope::LEFT, lit);
                    positions.push(LiteralTrace::Output {
                        index: literals.len(),
                        flipped,
                    });
                    literals.push(literal);
                }
            }

            // Applying the unifier can identify several binders. Only
            // variables still present in a surviving literal remain bound.
            // Erasing the last occurrence requires an independent witness.
            if literal
                .left
                .iter_vars()
                .chain(literal.right.iter_vars())
                .any(|(_, ty)| needs_witness(ty))
                && [&literal.left, &literal.right].into_iter().any(|term| {
                    unifier
                        .apply(Scope::LEFT, term)
                        .iter_vars()
                        .any(|(id, ty)| {
                            needs_witness(ty)
                                && !literals.iter().any(|lit| {
                                    !lit.is_impossible()
                                        && (lit.left.has_variable(id) || lit.right.has_variable(id))
                                })
                        })
                })
            {
                continue;
            }
            emit(i, literals, positions);
        }
    }

    pub fn equality_resolutions(&self) -> Vec<Clause> {
        self.equality_resolutions_in(None)
    }

    pub(crate) fn equality_resolutions_in(
        &self,
        store: Option<&crate::type_store::TypeStore>,
    ) -> Vec<Clause> {
        let mut output = vec![];
        self.visit_equality_resolutions(
            |ty| store.is_some_and(|s| s.needs_witness(ty)),
            |_, literals, _| {
                let clause = Clause::new(literals);
                if !clause.is_tautology() {
                    output.push(clause);
                }
            },
        );
        output
    }
}

#[test]
fn congruence_needs_one_unordered_disagreement() {
    for text in ["c0(c1, c1) != c0(c2, c2)", "c0(c1, c2) != c0(c2, c1)"] {
        assert_eq!(
            Clause::parse(text).injectivities(),
            vec![Clause::parse("c1 != c2")]
        );
    }
    for text in [
        "c0(c1, c1) != c0(c2, c3)",
        "c0(c1, c1) = c0(c2, c2)",
        "c0(c1, c1) != c4(c2, c2)",
    ] {
        assert!(Clause::parse(text).injectivities().is_empty());
    }
}

#[test]
fn congruence_keeps_binders_of_possibly_empty_types() {
    for (input, count) in [
        ("c0(x0, c1) != c0(x0, c2)", 0),
        ("c0(c1, x0) != c0(c2, x0) or c3(x0)", 1),
        ("c0(x0, c1) != c0(x0, c2) or c3(x1)", 0),
        ("c0(x0, x0) != c0(x0, c1)", 1),
    ] {
        let mut emitted = 0;
        Clause::parse(input).visit_injectivities(true, |_| true, |_, _, _, _| emitted += 1);
        assert_eq!(emitted, count, "{input}");
    }
}

#[test]
fn factoring_leaves_boolean_alternatives_to_propositional_reduction() {
    use crate::atom::{Atom, Symbol};
    use crate::term::{Term, BOOL};
    let t = |id| Term::atom(BOOL, Atom::Symbol(Symbol::GlobalConstant(id)));
    let signed = Clause::new(vec![Literal::positive(t(0)), Literal::positive(t(1))]);
    assert!(signed.equality_factorings().is_empty());
    let equalities = Clause::new(vec![
        Literal::equals(t(0), t(1)),
        Literal::equals(t(0), t(2)),
    ]);
    assert!(equalities.equality_factorings().is_empty());
    assert!(equalities.boolean_reduction(0, true).is_some());
    assert!(!Clause::parse("c0 = c1 or c0 = c2")
        .equality_factorings()
        .is_empty());
}

impl Clause {
    // Every variable in a peelable unit belongs to its shared suffix.
    // A sibling mentioning such a variable would restrict the input
    // domain, so the pointwise equality would not justify peeling.
    pub(crate) fn guarded_extensionalities(
        &self,
        types: Option<&crate::type_store::TypeStore>,
    ) -> Vec<Self> {
        let mut out = vec![];
        for (i, lit) in self.literals.iter().enumerate() {
            if !lit.positive || !lit.left.has_any_variable() || !lit.right.has_any_variable() {
                continue;
            }
            let unit = Self {
                literals: vec![lit.clone()],
            };
            let Some(eq) = unit.extensionality_with(|ty, arg| ty.apply(types?, arg)) else {
                continue;
            };
            if self.literals.iter().enumerate().any(|(j, other)| {
                j != i
                    && lit
                        .left
                        .iter_vars()
                        .any(|(id, _)| other.left.has_variable(id) || other.right.has_variable(id))
            }) {
                continue;
            }
            let mut row = self.literals.clone();
            row[i] = eq;
            out.push(Self::new(row));
        }
        out
    }
}

#[test]
fn extensionality_keeps_independent_guards_and_rejects_shared_inputs() {
    let guarded = Clause::parse("not c0 or c1(x0) = c2(x0)");
    assert_eq!(
        guarded.guarded_extensionalities(None),
        [Clause::parse("not c0 or c1 = c2")]
    );
    for c in [
        "not c0(x0) or c1(x0) = c2(x0)",
        "c0 != c3(x0) or c1(x0) = c2(x0)",
        "not c0 or c1(x0) != c2(x0)",
    ] {
        assert!(Clause::parse(c).guarded_extensionalities(None).is_empty());
    }
}

#[test]
fn unify_predicate_inputs_without_factoring_on_truth() {
    use crate::atom::{Atom, Symbol};
    use crate::term::{Term, BOOL};
    let p = |arg| {
        Literal::positive(Term::new(
            BOOL,
            crate::term::EMPTY,
            Atom::Symbol(Symbol::GlobalConstant(3)),
            vec![Term::atom(BOOL, arg)],
        ))
    };
    let fact = p(Atom::Symbol(Symbol::GlobalConstant(4)));
    let c = Clause::new(vec![p(Atom::Variable(0)), fact.clone()]);
    assert_eq!(c.equality_factorings(), [Clause::new(vec![fact])]);
}
