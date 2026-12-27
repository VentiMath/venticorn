// Modified for Venticorn.
use serde::{Deserialize, Serialize};

use crate::term::TypeId;

/// A context stores type information for variables.
/// This is used with thin terms/literals/clauses to track variable types
/// without embedding them in the term structure itself.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub struct LocalContext {
    /// The types of variables, indexed by variable id.
    /// var_types[i] is the type of variable x_i.
    pub var_types: Vec<TypeId>,
}

impl LocalContext {
    pub fn new(var_types: Vec<TypeId>) -> LocalContext {
        LocalContext { var_types }
    }

    pub fn empty() -> LocalContext {
        LocalContext { var_types: vec![] }
    }

    /// Get the type of a variable by its id.
    pub fn get_var_type(&self, var_id: usize) -> Option<TypeId> {
        self.var_types.get(var_id).copied()
    }
}

impl LocalContext {
    /// Reconstruct a dense variable scope without guessing types for holes.
    pub fn from_variables(
        vars: impl IntoIterator<Item = (crate::atom::AtomId, TypeId)>,
    ) -> Result<Self, &'static str> {
        let mut slots = Vec::new();
        for (id, ty) in vars {
            let i = usize::from(id);
            if slots.len() <= i {
                slots.resize(i + 1, None);
            }
            if let Some(prev) = slots[i].replace(ty) {
                if prev != ty {
                    return Err("conflicting variable types");
                }
            }
        }
        slots
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .map(Self::new)
            .ok_or("missing variable type")
    }
}
#[test]
fn infer_scope_in_id_order() {
    use crate::term::{BOOL, EMPTY};
    let scope = LocalContext::from_variables([(1, BOOL), (0, EMPTY), (1, BOOL)]).unwrap();
    assert_eq!(scope.var_types, vec![EMPTY, BOOL]);
    assert!(LocalContext::from_variables([(1, BOOL)]).is_err());
    assert!(LocalContext::from_variables([(0, BOOL), (0, EMPTY)]).is_err());
}
