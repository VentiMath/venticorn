// Modified for Venticorn.
use serde::{Deserialize, Serialize};

use crate::kernel::atom::Atom;
use crate::kernel::context::Context;
use crate::kernel::thin_literal::ThinLiteral;

/// A thin clause stores the structure of a clause without type information.
/// Like Clause, it represents a disjunction (an "or") of literals.
/// Type information is stored separately in the TypeStore and SymbolTable,
/// along with a Context that tracks the types of variables in the clause.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub struct ThinClause {
    pub literals: Vec<ThinLiteral>,
    pub context: Context,
}

impl ThinClause {
    pub fn new(literals: Vec<ThinLiteral>, context: Context) -> ThinClause {
        ThinClause { literals, context }
    }

    /// Create an impossible clause (empty clause, represents false).
    pub fn impossible() -> ThinClause {
        ThinClause {
            literals: vec![],
            context: Context::empty(),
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
    pub fn has_local_constant(&self) -> bool {
        self.literals.iter().any(|x| x.has_local_constant())
    }

    /// Check if this clause contains any synthetic atoms.
    pub fn has_synthetic(&self) -> bool {
        self.literals.iter().any(|x| x.has_synthetic())
    }

    /// Count the total number of atoms across all literals.
    pub fn atom_count(&self) -> usize {
        self.literals.iter().map(|x| x.atom_count()).sum()
    }

    /// Count the number of positive literals.
    pub fn num_positive_literals(&self) -> usize {
        self.literals.iter().filter(|x| x.positive).count()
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
    use super::thin_term::ThinTerm;
    use crate::term::{BOOL, EMPTY};
    let p = ThinLiteral::positive(ThinTerm::atom(Atom::Variable(0)));
    let yes = Context::new(vec![BOOL]);
    let no = Context::new(vec![EMPTY]);
    let clause = ThinClause::new(vec![p.clone(), p.negate()], yes.clone());
    assert!(clause.is_tautology());
    assert_eq!(clause.atom_count(), 2);
    assert_eq!(clause.num_positive_literals(), 1);
    assert_eq!(p.var_type(0, &yes), Some(BOOL));
    assert_eq!(p.var_type(1, &yes), None);
    assert!(!clause.contains(&ThinClause::new(vec![p], no)));
    assert!(clause.contains(&ThinClause::impossible()));
}
