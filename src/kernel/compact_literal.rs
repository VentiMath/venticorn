// Modified for Venticorn.
use serde::{Deserialize, Serialize};

use crate::kernel::atom::{Atom, AtomId};
use crate::kernel::compact_term::ThinTerm;
use crate::kernel::local_context::LocalContext;
use crate::kernel::typed_term::TypeId;

/// A thin literal stores the structure of a literal without type information.
/// Like Literal, it represents an equation (or inequality) between two terms.
/// Type information is stored separately in the TypeStore and SymbolTable.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub struct ThinLiteral {
    pub positive: bool,
    pub left: ThinTerm,
    pub right: ThinTerm,
}

impl ThinLiteral {
    pub fn new(positive: bool, left: ThinTerm, right: ThinTerm) -> ThinLiteral {
        Self::new_with_flip(positive, left, right).0
    }

    /// Preserve side positions from unnormalized proof traces.
    pub fn oriented(positive: bool, left: ThinTerm, right: ThinTerm) -> Self {
        Self {
            positive,
            left,
            right,
        }
    }

    /// Construct an ordered equality and report the change of direction.
    pub fn new_with_flip(positive: bool, left: ThinTerm, right: ThinTerm) -> (Self, bool) {
        let mut result = Self::oriented(positive, left, right);
        let flipped = !result.is_normalized();
        if flipped {
            result.flip();
        }
        (result, flipped)
    }

    /// Create a positive literal from a single term (term = true).
    pub fn positive(term: ThinTerm) -> ThinLiteral {
        ThinLiteral::new(true, term, ThinTerm::atom(Atom::True))
    }

    /// Create a negative literal from a single term (not term, i.e., term != true).
    pub fn negative(term: ThinTerm) -> ThinLiteral {
        ThinLiteral::new(false, term, ThinTerm::atom(Atom::True))
    }

    /// Create an equality literal (left = right).
    pub fn equals(left: ThinTerm, right: ThinTerm) -> ThinLiteral {
        ThinLiteral::new(true, left, right)
    }

    /// Create an inequality literal (left != right).
    pub fn not_equals(left: ThinTerm, right: ThinTerm) -> ThinLiteral {
        ThinLiteral::new(false, left, right)
    }

    /// Create a literal representing the value "true" (true = true).
    pub fn true_value() -> ThinLiteral {
        ThinLiteral::new(true, ThinTerm::atom(Atom::True), ThinTerm::atom(Atom::True))
    }

    /// Create a literal representing the value "false" (true != true).
    pub fn false_value() -> ThinLiteral {
        ThinLiteral::new(
            false,
            ThinTerm::atom(Atom::True),
            ThinTerm::atom(Atom::True),
        )
    }

    /// Negate this literal (flip positive/negative).
    pub fn negate(&self) -> ThinLiteral {
        ThinLiteral {
            positive: !self.positive,
            left: self.left.clone(),
            right: self.right.clone(),
        }
    }

    /// Check if this literal is a tautology (foo = foo with positive=true).
    pub fn is_tautology(&self) -> bool {
        self.positive && self.left == self.right
    }

    /// Check if this literal is impossible (foo != foo).
    pub fn is_impossible(&self) -> bool {
        !self.positive && self.left == self.right
    }

    /// Check if this is a signed term (right side is "true").
    pub fn is_signed_term(&self) -> bool {
        self.right.is_true()
    }

    /// Check if this literal represents the value "true" (true = true).
    pub fn is_true_value(&self) -> bool {
        self.positive && self.left.is_true() && self.right.is_true()
    }

    /// Check if this literal represents the value "false" (true != true).
    pub fn is_false_value(&self) -> bool {
        !self.positive && self.left.is_true() && self.right.is_true()
    }

    /// Check if this literal contains any variables.
    pub fn has_any_variable(&self) -> bool {
        self.left.has_any_variable() || self.right.has_any_variable()
    }

    /// Check if this literal contains any local constants.
    pub fn has_scoped_constant(&self) -> bool {
        self.left.has_scoped_constant() || self.right.has_scoped_constant()
    }

    /// Check if this literal contains any synthetic atoms.
    pub fn has_synthetic(&self) -> bool {
        self.left.has_synthetic() || self.right.has_synthetic()
    }

    /// Count the total number of atoms in both terms.
    pub fn atom_count(&self) -> usize {
        self.left.atom_count() + self.right.atom_count()
    }

    /// Get the type of a variable if it appears in this literal.
    pub fn var_type(&self, i: AtomId, context: &LocalContext) -> Option<TypeId> {
        // Check if the variable appears in left or right term
        if self.left.has_variable(i) || self.right.has_variable(i) {
            context.get_var_type(i as usize)
        } else {
            None
        }
    }

    /// Apply a function to both terms in this literal.
    pub fn map(&self, f: &mut impl FnMut(&ThinTerm) -> ThinTerm) -> ThinLiteral {
        ThinLiteral::new(self.positive, f(&self.left), f(&self.right))
    }

    /// Replace an atom with another atom in both terms.
    pub fn replace_atom(&self, atom: &Atom, replacement: &Atom) -> ThinLiteral {
        ThinLiteral {
            positive: self.positive,
            left: self.left.replace_atom(atom, replacement),
            right: self.right.replace_atom(atom, replacement),
        }
    }

    /// Get the least unused variable index across both terms.
    pub fn least_unused_variable(&self) -> usize {
        self.left
            .least_unused_variable()
            .max(self.right.least_unused_variable())
    }

    /// Iterate over all atoms in both terms.
    pub fn iter_atoms(&self) -> impl Iterator<Item = &Atom> + '_ {
        self.left.iter_atoms().chain(self.right.iter_atoms())
    }

    /// Check if these two literals are negations of each other.
    pub fn equals_negated(&self, other: &ThinLiteral) -> bool {
        self.positive != other.positive && self.left == other.left && self.right == other.right
    }

    /// Get both term pairs for matching (for use in equality reasoning).
    /// Returns (forward, left, right) and (backward, right, left).
    pub fn both_term_pairs(&self) -> Vec<(bool, &ThinTerm, &ThinTerm)> {
        vec![
            (true, &self.left, &self.right),
            (false, &self.right, &self.left),
        ]
    }
}

impl ThinLiteral {
    pub fn is_normalized(&self) -> bool {
        self.left.extended_kbo_cmp(&self.right) != std::cmp::Ordering::Less
    }
}

use std::fmt;
impl fmt::Display for ThinLiteral {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.positive {
            if self.is_signed_term() {
                write!(f, "{}", self.left)
            } else {
                write!(f, "{} = {}", self.left, self.right)
            }
        } else {
            if self.is_signed_term() {
                write!(f, "not {}", self.left)
            } else {
                write!(f, "{} != {}", self.left, self.right)
            }
        }
    }
}

impl ThinLiteral {
    pub fn flip(&mut self) {
        std::mem::swap(&mut self.left, &mut self.right)
    }
    pub fn extended_kbo_cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.left
            .extended_kbo_cmp(&other.left)
            .then_with(|| self.right.extended_kbo_cmp(&other.right))
    }
}
impl PartialOrd for ThinLiteral {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for ThinLiteral {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.positive
            .cmp(&other.positive)
            .then_with(|| other.extended_kbo_cmp(self))
    }
}

impl ThinLiteral {
    pub fn try_parse(s: &str) -> Result<Self, &'static str> {
        let s = s.trim();
        let lit = if let Some((a, b)) = s.split_once(" != ") {
            Self::not_equals(ThinTerm::try_parse(a)?, ThinTerm::try_parse(b)?)
        } else if let Some((a, b)) = s.split_once(" = ") {
            Self::equals(ThinTerm::try_parse(a)?, ThinTerm::try_parse(b)?)
        } else if let Some(t) = s.strip_prefix("not ") {
            Self::negative(ThinTerm::try_parse(t)?)
        } else {
            Self::positive(ThinTerm::try_parse(s)?)
        };
        Ok(lit)
    }
    pub fn parse(s: &str) -> Self {
        Self::try_parse(s).expect("invalid compact literal")
    }
}
#[test]
fn parse_signed_literal() {
    assert_eq!(ThinLiteral::parse("not c0(x0)").to_string(), "not c0(x0)");
    assert!(ThinLiteral::try_parse("x0 = x1 = c0").is_err());
}

impl ThinLiteral {
    pub fn has_any_applied_variable(&self) -> bool {
        self.left.has_any_applied_variable() || self.right.has_any_applied_variable()
    }
    pub fn validate_in(
        &self,
        local: &LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<TypeId, &'static str> {
        let ty = self.left.get_term_type_with_context(local, kernel)?;
        if self.right.get_term_type_with_context(local, kernel)? != ty {
            return Err("incompatible literal types");
        }
        Ok(ty)
    }
    pub fn typed_atoms_in(
        &self,
        local: &LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<Vec<(TypeId, Atom)>, &'static str> {
        let mut atoms = self.left.typed_atoms_in(local, kernel)?;
        atoms.extend(self.right.typed_atoms_in(local, kernel)?);
        Ok(atoms)
    }
    pub fn normalized_reversed_in(
        &self,
        local: &LocalContext,
    ) -> Result<(ThinTerm, ThinTerm, LocalContext), &'static str> {
        let mut slots = vec![None; self.least_unused_variable()];
        let mut ids = Vec::new();
        for a in self.right.iter_atoms().chain(self.left.iter_atoms()) {
            if let Atom::Variable(i) = a {
                let slot = &mut slots[usize::from(*i)];
                if slot.is_none() {
                    *slot = Some(AtomId::try_from(ids.len()).map_err(|_| "variable overflow")?);
                    ids.push(*i);
                }
            }
        }
        let remap: Vec<_> = slots.into_iter().map(Option::unwrap_or_default).collect();
        Ok((
            self.right.remap_variables(&remap)?,
            self.left.remap_variables(&remap)?,
            local.project(&ids)?,
        ))
    }
    pub fn with_variable_prefix(
        &self,
        prefix: &super::atom::VariablePrefix,
    ) -> Result<Self, &'static str> {
        Ok(Self::new(
            self.positive,
            self.left.with_variable_prefix(prefix)?,
            self.right.with_variable_prefix(prefix)?,
        ))
    }
}
#[test]
fn reverse_compact_literal_preserves_shared_function_slot() {
    let local = LocalContext::new(vec![crate::term::BOOL, crate::term::EMPTY]);
    let l = ThinLiteral::oriented(true, ThinTerm::parse("x1(x0)"), ThinTerm::parse("x1(c0)"));
    assert!(l.has_any_applied_variable());
    let (a, b, slots) = l.normalized_reversed_in(&local).unwrap();
    assert_eq!(a, ThinTerm::parse("x0(c0)"));
    assert_eq!(b, ThinTerm::parse("x0(x1)"));
    assert_eq!(slots.var_types, vec![crate::term::EMPTY, crate::term::BOOL]);
}

impl ThinLiteral {
    pub fn parse_with_context(
        s: &str,
        local: &LocalContext,
        kernel: &super::kernel_context::KernelContext,
    ) -> Result<Self, &'static str> {
        let lit = Self::try_parse(s)?;
        lit.validate_in(local, kernel)?;
        Ok(lit)
    }
}

#[test]
fn order_both_polarities_and_record_direction_once() {
    for sign in [true, false] {
        let x = ThinTerm::new_variable(0);
        let t = ThinTerm::new_true();
        let (lit, flipped) = ThinLiteral::new_with_flip(sign, t.clone(), x.clone());
        assert!(flipped);
        assert_eq!(lit, ThinLiteral::new(sign, t.clone(), x.clone()));
        assert_eq!((lit, false), ThinLiteral::new_with_flip(sign, x, t));
    }
}
