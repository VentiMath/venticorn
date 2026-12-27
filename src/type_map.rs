// Modified for Venticorn.
use std::collections::HashMap;

use crate::acorn_type::AcornType;

use crate::clause::Clause;
use crate::literal::Literal;
use crate::term::Term;

// Compatibility exports; the term representation owns these identifiers.
pub use crate::term::{TypeId, BOOL, EMPTY};

// The Acorn language allows a rich variety of types, where each value has an AcornType, and where
// functions can be polymorphic.
// The low-level prover only understands simple typing, where each value has a TypeId, and there
// is no polymorphism.
// The TypeStore is a mapping between the two.
#[derive(Clone)]
pub struct TypeStore {
    // type_to_type_id[acorn_type] is the TypeId
    type_to_type_id: HashMap<AcornType, TypeId>,

    // type_id_to_type[type_id] is the AcornType
    type_id_to_type: Vec<AcornType>,
}

impl Default for TypeStore {
    fn default() -> Self {
        Self::new()
    }
}

impl TypeStore {
    pub fn new() -> TypeStore {
        let mut map = TypeStore {
            type_to_type_id: HashMap::new(),
            type_id_to_type: vec![],
        };
        map.add_type(&AcornType::Empty);
        map.add_type(&AcornType::Bool);
        map
    }

    // Returns the id for the new type.
    pub fn add_type(&mut self, acorn_type: &AcornType) -> TypeId {
        if let Some(type_id) = self.type_to_type_id.get(acorn_type) {
            return *type_id;
        }
        if !acorn_type.is_normalized() {
            panic!("Type {} is not normalized", acorn_type);
        }
        // Keep child identities available when a binder or application
        // refers to only one part of a registered signature.
        match acorn_type {
            AcornType::Function(ft) => {
                for arg in &ft.arg_types {
                    self.add_type(arg);
                }
                self.add_type(&ft.return_type);
            }
            AcornType::Data(_, params) => {
                for param in params {
                    self.add_type(param);
                }
            }
            _ => {}
        }
        let id =
            TypeId::new(u16::try_from(self.type_id_to_type.len()).expect("type store exhausted"));
        self.type_id_to_type.push(acorn_type.clone());
        self.type_to_type_id.insert(acorn_type.clone(), id);
        id
    }

    pub(crate) fn type_id(&self, ty: &AcornType) -> Option<TypeId> {
        self.type_to_type_id.get(ty).copied()
    }

    pub(crate) fn try_get_type(&self, type_id: TypeId) -> Option<&AcornType> {
        self.type_id_to_type.get(usize::from(type_id))
    }

    pub fn get_type(&self, type_id: TypeId) -> &AcornType {
        &self.type_id_to_type[usize::from(type_id)]
    }

    // Panics if the term has an invalid type id, or one that does not match its type.
    // Checks all type ids in the term, recursively.
    pub fn check_term(&self, term: &Term) {
        // The head has type (A -> B) when the term has type B, so the term's type should
        // have been constructed first.
        assert!(term.get_term_type() <= term.get_head_type());

        // Make sure the type you get when applying the head to its arguments is the
        // same as the term type
        let mut calculated_type = self.get_type(term.get_head_type()).clone();
        for arg in term.args() {
            calculated_type = calculated_type.apply(self.get_type(arg.get_term_type()));
        }
        assert_eq!(calculated_type, *self.get_type(term.get_term_type()));

        // Recurse
        for arg in term.args() {
            self.check_term(arg);
        }
    }

    pub fn check_literal(&self, literal: &Literal) {
        self.check_term(&literal.left);
        self.check_term(&literal.right);
        assert_eq!(literal.left.get_term_type(), literal.right.get_term_type());
    }

    pub fn check_clause(&self, clause: &Clause) {
        for literal in &clause.literals {
            self.check_literal(literal);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_type_store_defaults() {
        let map = TypeStore::new();
        assert_eq!(map.get_type(EMPTY), &AcornType::Empty);
        assert_eq!(map.get_type(BOOL), &AcornType::Bool);
    }
}
