// Modified for Venticorn.
//! Closed kernel types share child identities with the surrounding type store.
use super::type_store::TypeId;

/// A ground identifier is separate from the identity of a parameterized type.
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub struct GroundTypeId(pub(super) TypeId);

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
pub enum ClosedType {
    Ground(GroundTypeId),
    Application {
        constructor: GroundTypeId,
        arguments: Box<[TypeId]>,
    },
    /// One argument and the remaining type after consuming it.
    Pi {
        input: TypeId,
        output: TypeId,
    },
}
impl GroundTypeId {
    pub fn to_type_id(self) -> TypeId {
        self.0
    }
}
impl ClosedType {
    pub fn as_ground(&self) -> Option<GroundTypeId> {
        match self {
            Self::Ground(g) => Some(*g),
            _ => None,
        }
    }
    pub fn as_pi(&self) -> Option<(TypeId, TypeId)> {
        match self {
            Self::Pi { input, output } => Some((*input, *output)),
            _ => None,
        }
    }
    pub fn apply(&self, argument: TypeId) -> Option<TypeId> {
        let (input, output) = self.as_pi()?;
        (argument == input).then_some(output)
    }
}
#[test]
fn a_closed_arrow_requires_the_declared_input() {
    use crate::term::{BOOL, EMPTY};
    let arrow = ClosedType::Pi {
        input: BOOL,
        output: EMPTY,
    };
    assert_eq!(arrow.apply(BOOL), Some(EMPTY));
    assert_eq!(arrow.apply(EMPTY), None);
    assert_eq!(ClosedType::Ground(GroundTypeId(BOOL)).apply(BOOL), None);
}
