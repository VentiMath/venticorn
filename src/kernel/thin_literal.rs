// Modified for Venticorn.
use serde::{Deserialize, Serialize};

use crate::kernel::atom::{Atom, AtomId};
use crate::kernel::fat_term::TypeId;
use crate::kernel::local_context::LocalContext;
use crate::kernel::thin_term::ThinTerm;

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
        ThinLiteral {
            positive,
            left,
            right,
        }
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
        let mut lit = if let Some((a, b)) = s.split_once(" != ") {
            Self::not_equals(ThinTerm::try_parse(a)?, ThinTerm::try_parse(b)?)
        } else if let Some((a, b)) = s.split_once(" = ") {
            Self::equals(ThinTerm::try_parse(a)?, ThinTerm::try_parse(b)?)
        } else if let Some(t) = s.strip_prefix("not ") {
            Self::negative(ThinTerm::try_parse(t)?)
        } else {
            Self::positive(ThinTerm::try_parse(s)?)
        };
        if !lit.is_normalized() {
            lit.flip();
        }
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
