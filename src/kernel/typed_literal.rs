// Modified for Venticorn.
use std::cmp::Ordering;
use std::fmt;

use crate::atom::{Atom, AtomId};
use crate::term::Term;

// Literals are always boolean-valued.
// In normalized form, left is the "larger" term.
// Literals like "foo(a, b, c)" are treated as equalities having both
// a left and a right side, by making a right side equal to the special constant "true".
#[derive(Clone, Debug, Eq, PartialEq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Literal {
    pub positive: bool,
    pub left: Term,
    pub right: Term,
}

impl fmt::Display for Literal {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.positive {
            if self.is_boolean() {
                write!(f, "{}", self.left)
            } else {
                write!(f, "{} = {}", self.left, self.right)
            }
        } else {
            if self.is_boolean() {
                write!(f, "not {}", self.left)
            } else {
                write!(f, "{} != {}", self.left, self.right)
            }
        }
    }
}

impl Literal {
    fn needs_flip(left: &Term, right: &Term) -> bool {
        left.extended_kbo_cmp(right) == Ordering::Less
    }

    /// Renumber across both sides in encounter order. The caller must
    /// propagate a reversal to every trace pointing at this literal.
    pub fn normalize_var_ids(&mut self, var_ids: &mut Vec<crate::atom::AtomId>) -> bool {
        self.left.normalize_var_ids(var_ids);
        self.right.normalize_var_ids(var_ids);
        let flipped = Self::needs_flip(&self.left, &self.right);
        if flipped {
            self.flip();
        }
        flipped
    }

    /// Reverse an equation or disequation without changing its sign.
    pub fn flip(&mut self) {
        std::mem::swap(&mut self.left, &mut self.right);
    }

    // Normalizes the direction.
    // The larger term should be on the left of the literal.
    pub fn new(positive: bool, left: Term, right: Term) -> Literal {
        Self::new_with_flip(positive, left, right).0
    }

    /// Return the normalized literal and whether the input sides changed places.
    pub fn new_with_flip(positive: bool, left: Term, right: Term) -> (Literal, bool) {
        // Substitution can move a Boolean argument into proposition
        // position. Canonicalize false only at the root of either side.
        // Nested occurrences still denote data, e.g. f(false).
        let signed = |term: Term| {
            if term.is_atomic()
                && term.head() == Atom::Symbol(crate::atom::Symbol::False)
                && term.get_term_type() == crate::term::BOOL
                && term.get_head_type() == crate::term::BOOL
            {
                (Term::new_true(), true)
            } else {
                (term, false)
            }
        };
        let (left, a) = signed(left);
        let (right, b) = signed(right);
        let positive = positive ^ a ^ b;
        let flipped = Self::needs_flip(&left, &right);
        let mut literal = Literal {
            positive,
            left,
            right,
        };
        if flipped {
            literal.flip();
        }
        (literal, flipped)
    }

    pub fn get_term_at_path(
        &self,
        left: bool,
        path: &[crate::term::PathStep],
        types: &crate::type_store::TypeStore,
    ) -> Option<std::borrow::Cow<'_, Term>> {
        let side = if left { &self.left } else { &self.right };
        side.application().at_path(path)?.materialize(types)
    }

    /// Replace a subterm and report whether the original sides traded places.
    pub fn replace_at_path(
        &self,
        left: bool,
        path: &[crate::term::PathStep],
        replacement: Term,
    ) -> (Literal, bool) {
        let (side, other) = if left {
            (&self.left, &self.right)
        } else {
            (&self.right, &self.left)
        };
        let (output, flipped) = Self::new_with_flip(
            self.positive,
            side.replace_at_path(path, replacement)
                .expect("valid rewrite position"),
            other.clone(),
        );
        (output, flipped ^ !left)
    }

    pub fn positive(term: Term) -> Literal {
        Literal::new(true, term, Term::new_true())
    }

    pub fn negative(term: Term) -> Literal {
        Literal::new(false, term, Term::new_true())
    }

    pub fn equals(left: Term, right: Term) -> Literal {
        Literal::new(true, left, right)
    }

    pub fn not_equals(left: Term, right: Term) -> Literal {
        Literal::new(false, left, right)
    }

    pub fn from_signed_term(term: Term, positive: bool) -> Self {
        Self::new(positive, term, Term::new_true())
    }
    pub fn true_value() -> Self {
        Self::positive(Term::new_true())
    }
    pub fn false_value() -> Self {
        Self::negative(Term::new_true())
    }
    pub fn is_true_value(&self) -> bool {
        self.positive && self.left.is_true() && self.right.is_true()
    }
    pub fn is_false_value(&self) -> bool {
        !self.positive && self.left.is_true() && self.right.is_true()
    }

    /// Return the unsigned relation with its original sign.
    pub fn extract_polarity(&self) -> (Literal, bool) {
        let mut relation = self.clone();
        relation.positive = true;
        (relation, self.positive)
    }

    pub fn negate(&self) -> Literal {
        Literal {
            positive: !self.positive,
            left: self.left.clone(),
            right: self.right.clone(),
        }
    }

    /// Parse a structural literal fixture without checking declarations.
    /// Use parse_with_context for type-checked input.
    pub fn parse(s: &str) -> Literal {
        if s.contains(" != ") {
            let mut parts = s.split(" != ");
            let left = Term::parse(parts.next().unwrap());
            let right = Term::parse(parts.next().unwrap());
            Literal::not_equals(left, right)
        } else if s.contains(" = ") {
            let mut parts = s.split(" = ");
            let left = Term::parse(parts.next().unwrap());
            let right = Term::parse(parts.next().unwrap());
            Literal::equals(left, right)
        } else if s.starts_with("not ") {
            let term = Term::parse(&s[4..]);
            Literal::negative(term)
        } else {
            let term = Term::parse(s);
            Literal::positive(term)
        }
    }

    // Returns true if this literal is a tautology, i.e. foo = foo
    pub fn is_tautology(&self) -> bool {
        self.positive && self.left == self.right
    }

    // Returns whether this literal is syntactically impossible, i.e. foo != foo
    pub fn is_impossible(&self) -> bool {
        !self.positive && self.left == self.right
    }

    // Returns whether this literal is a boolean literal, i.e. "foo" or "!foo"
    pub fn is_boolean(&self) -> bool {
        self.right.is_true()
    }

    pub fn num_quantifiers(&self) -> AtomId {
        self.left
            .least_unused_variable()
            .max(self.right.least_unused_variable())
    }

    pub fn map(&self, f: &mut impl FnMut(&Term) -> Term) -> Literal {
        Literal::new(self.positive, f(&self.left), f(&self.right))
    }

    pub fn replace_atom(&self, atom: &Atom, replacement: &Atom) -> Literal {
        self.map(&mut |term| term.replace_atom(atom, replacement))
    }

    pub fn atom_count(&self) -> u32 {
        self.left.atom_count() + self.right.atom_count()
    }

    pub fn has_any_variable(&self) -> bool {
        self.left.has_any_variable() || self.right.has_any_variable()
    }

    pub fn has_scoped_constant(&self) -> bool {
        self.left.has_scoped_constant() || self.right.has_scoped_constant()
    }

    // Whether the components of this literal are strictly ordered according to the KBO.
    pub fn strict_kbo(&self) -> bool {
        match self.left.kbo_cmp(&self.right) {
            Ordering::Less => panic!("kbo inconsistency"),
            Ordering::Equal => false,
            Ordering::Greater => true,
        }
    }

    // Helper function to treat a literal as two terms.
    pub fn oriented_terms(&self, forwards: bool) -> (&Term, &Term) {
        if forwards {
            (&self.left, &self.right)
        } else {
            (&self.right, &self.left)
        }
    }

    // For a literal s = t, get a vector with:
    // (true, s, t)
    // (false, t, s)
    pub fn both_term_pairs(&self) -> Vec<(bool, &Term, &Term)> {
        vec![
            (true, &self.left, &self.right),
            (false, &self.right, &self.left),
        ]
    }

    // Returns (right, left) with normalized var ids.
    pub fn normalized_reversed(&self) -> (Term, Term) {
        let mut var_ids = vec![];
        let mut right = self.right.clone();
        right.normalize_var_ids(&mut var_ids);
        let mut left = self.left.clone();
        left.normalize_var_ids(&mut var_ids);
        (right, left)
    }

    pub fn iter_atoms(&self) -> impl Iterator<Item = &Atom> {
        self.left.iter_atoms().chain(self.right.iter_atoms())
    }

    pub fn least_unused_variable(&self) -> AtomId {
        self.left
            .least_unused_variable()
            .max(self.right.least_unused_variable())
    }

    pub fn is_normalized(&self) -> bool {
        !Self::needs_flip(&self.left, &self.right)
    }

    /// Check the local invariants without constructing a second literal.
    pub fn validate(&self) {
        self.validate_type();
        assert!(self.is_normalized(), "reversed literal {self}");
    }

    pub fn validate_type(&self) {
        if self.left.get_term_type() != self.right.get_term_type() {
            panic!(
                "Literal type mismatch: {} has type {} but {} has type {}",
                self.left,
                self.left.get_term_type(),
                self.right,
                self.right.get_term_type()
            );
        }
    }

    // An extension of the kbo ordering on literals.
    // Ignores sign.
    pub(crate) fn stable_cmp(&self, other: &Literal) -> Ordering {
        self.positive
            .cmp(&other.positive)
            .then_with(|| other.left.stable_cmp(&self.left))
            .then_with(|| other.right.stable_cmp(&self.right))
    }

    pub fn extended_kbo_cmp(&self, other: &Literal) -> Ordering {
        let left_cmp = self.left.extended_kbo_cmp(&other.left);
        if left_cmp != Ordering::Equal {
            return left_cmp;
        }
        self.right.extended_kbo_cmp(&other.right)
    }

    pub fn has_synthetic(&self) -> bool {
        self.left.has_synthetic() || self.right.has_synthetic()
    }

    // Whether either side of the literal has this as its head.
    pub fn has_head(&self, head: &Atom) -> bool {
        self.left.get_head() == head || self.right.get_head() == head
    }
}

// Literals are ordered so that you can normalize a clause by sorting its literals.
// This is using a traditional saturation-based ordering, which might not really make sense.
// Anyway.
// Negative literals come first. We depend on that in miscellaneous places.
// Then, we order backwards by term ordering for the left term.
// Then, backwards (I guess?) for the right term.
impl PartialOrd for Literal {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        let positive_cmp = self.positive.cmp(&other.positive);
        if positive_cmp != Ordering::Equal {
            return Some(positive_cmp);
        }

        let left_cmp = other.left.extended_kbo_cmp(&self.left);
        if left_cmp != Ordering::Equal {
            return Some(left_cmp);
        }

        Some(other.right.extended_kbo_cmp(&self.right))
    }
}

impl Ord for Literal {
    fn cmp(&self, other: &Self) -> Ordering {
        self.partial_cmp(other).unwrap()
    }
}

impl Literal {
    pub fn with_variable_prefix(
        &self,
        prefix: &crate::atom::VariablePrefix,
    ) -> Result<Self, &'static str> {
        Ok(Self::new(
            self.positive,
            self.left.with_variable_prefix(prefix)?,
            self.right.with_variable_prefix(prefix)?,
        ))
    }
}

/// The fully typed representation used in search and certificate checking.
pub use Literal as FatLiteral;

impl Literal {
    pub fn validate_in(
        &self,
        local: &crate::kernel::local_context::LocalContext,
        kernel: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<crate::term::ClosedType, &'static str> {
        let ty = self.left.get_term_type_with_context(local, kernel)?;
        if ty != self.right.get_term_type_with_context(local, kernel)? {
            return Err("incompatible literal types");
        }
        Ok(ty)
    }
}

impl Literal {
    /// Reverse a rewrite pattern without treating its two sides as separate binders.
    pub fn normalized_reversed_in(
        &self,
        local: &super::local_context::LocalContext,
    ) -> Result<(Term, Term, super::local_context::LocalContext), &'static str> {
        local.check_literals(std::slice::from_ref(self))?;
        let mut ids = vec![];
        let (mut right, mut left) = (self.right.clone(), self.left.clone());
        right.normalize_var_ids(&mut ids);
        left.normalize_var_ids(&mut ids);
        Ok((right, left, local.project(&ids)?))
    }
}
#[test]
fn reversing_a_literal_uses_one_permutation() {
    let local =
        super::local_context::LocalContext::new(vec![crate::term::EMPTY, crate::term::BOOL]);
    let l = Literal {
        positive: true,
        left: Term::atom(crate::term::BOOL, Atom::Variable(1)),
        right: Term::new_true(),
    };
    let (_, left, out) = l.normalized_reversed_in(&local).unwrap();
    assert_eq!(left.atomic_variable(), Some(0));
    assert_eq!(out.types(), vec![crate::term::BOOL]);
}

impl Literal {
    pub fn parse_with_context(
        s: &str,
        local: &super::local_context::LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<Self, &'static str> {
        let lit = super::compact_literal::ThinLiteral::try_parse(s)?;
        let left = lit.left.materialize(local, kernel)?;
        let right = lit.right.materialize(local, kernel)?;
        if left.get_term_type() != right.get_term_type() {
            return Err("incompatible literal types");
        }
        Ok(Self::new(lit.positive, left, right))
    }
}

#[test]
fn literal_validation_checks_each_occurrence_in_context() {
    use crate::{
        atom::Atom,
        kernel::{kernel_context::KernelContext, local_context::LocalContext},
        term::{BOOL, EMPTY},
    };
    let k = KernelContext::new();
    let local = LocalContext::new(vec![BOOL, EMPTY]);
    let x = Term::atom(BOOL, Atom::Variable(0));
    let y = Term::atom(BOOL, Atom::Variable(1));
    let lit = Literal::new(true, x, y);
    assert!(lit.validate_in(&local, &k).is_err());
}

impl Literal {
    pub(crate) fn needs_element(&self, domains: &[crate::term::ClosedType]) -> bool {
        !domains.is_empty()
            && self.has_any_variable()
            && self
                .left
                .iter_vars()
                .chain(self.right.iter_vars())
                .any(|(_, ty)| domains.contains(&ty))
    }
}

#[test]
fn stable_literal_order_compares_the_right_side_before_variable_ids() {
    let x = Literal::parse("c0(x3, x5) = c1");
    let y = Literal::parse("c0(x0, x2) = c1");
    let z = Literal::parse("c0(x0, x2) = c2");
    assert_eq!(x.stable_cmp(&y), Ordering::Equal);
    assert_eq!(x.stable_cmp(&z), y.stable_cmp(&z));
    assert_ne!(x.stable_cmp(&z), Ordering::Equal);
    assert_ne!(x.cmp(&y), Ordering::Equal);
}

#[test]
fn a_substituted_false_reverses_only_its_own_side() {
    let no = Term::boolean_data(false);
    let x = Term::atom(crate::term::BOOL, Atom::Variable(0));
    assert_eq!(
        Literal::equals(x.clone(), no.clone()),
        Literal::negative(x.clone())
    );
    assert_eq!(
        Literal::not_equals(no.clone(), x.clone()),
        Literal::positive(x)
    );
    assert!(Literal::equals(no.clone(), no.clone()).is_true_value());
    assert!(Literal::positive(no).is_false_value());
}
