// Modified for Venticorn.
//! Closed kernel types share child identities with the surrounding type store.
use std::fmt;
/// A closed monomorphic type interned in one kernel. Children share the
/// same store. The wire representation remains a checked 16-bit index.
/// A decoded handle must be resolved against the declaring kernel.
#[derive(
    Clone,
    Copy,
    Debug,
    Default,
    Eq,
    PartialEq,
    Ord,
    PartialOrd,
    Hash,
    serde::Serialize,
    serde::Deserialize,
)]
#[serde(transparent)]
#[repr(transparent)]
pub struct ClosedType(u16);

impl ClosedType {
    pub const MAX: Self = Self(u16::MAX);
    /// Construct a wire value. Validate it in the receiving kernel before use.
    pub const fn from_wire(id: u16) -> Self {
        Self(id)
    }
    pub(crate) const fn new(id: u16) -> Self {
        Self(id)
    }
    pub const fn as_u16(self) -> u16 {
        self.0
    }
}

impl From<ClosedType> for usize {
    fn from(id: ClosedType) -> Self {
        usize::from(id.0)
    }
}

impl fmt::Display for ClosedType {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        self.0.fmt(f)
    }
}

pub const EMPTY: ClosedType = ClosedType::new(0);
pub const BOOL: ClosedType = ClosedType::new(1);

impl ClosedType {
    pub const fn bool() -> Self {
        BOOL
    }
    pub const fn empty() -> Self {
        EMPTY
    }
    pub fn kind(self, store: &super::type_store::TypeStore) -> Option<&ClosedTypeKind> {
        store.closed_type(self)
    }
    pub fn apply(self, store: &super::type_store::TypeStore, argument: Self) -> Option<Self> {
        self.kind(store)?.apply(argument)
    }
}

/// A ground identifier is separate from the identity of a parameterized type.
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub struct GroundTypeId(pub(super) ClosedType);

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
pub enum ClosedTypeKind {
    Ground(GroundTypeId),
    Application {
        constructor: GroundTypeId,
        arguments: Box<[ClosedType]>,
    },
    /// One argument and the remaining type after consuming it.
    Pi {
        input: ClosedType,
        output: ClosedType,
    },
}
/// Canonical ground identities for the two built-in types.
pub const GROUND_EMPTY: GroundTypeId = GroundTypeId(EMPTY);
pub const GROUND_BOOL: GroundTypeId = GroundTypeId(BOOL);

impl GroundTypeId {
    pub const fn to_closed_type(self) -> ClosedType {
        self.0
    }
}
impl ClosedTypeKind {
    pub fn as_ground(&self) -> Option<GroundTypeId> {
        match self {
            Self::Ground(g) => Some(*g),
            _ => None,
        }
    }
    pub fn as_pi(&self) -> Option<(ClosedType, ClosedType)> {
        match self {
            Self::Pi { input, output } => Some((*input, *output)),
            _ => None,
        }
    }
    pub fn apply(&self, argument: ClosedType) -> Option<ClosedType> {
        let (input, output) = self.as_pi()?;
        (argument == input).then_some(output)
    }
}
#[test]
fn a_closed_arrow_requires_the_declared_input() {
    use crate::term::{BOOL, EMPTY};
    let arrow = ClosedTypeKind::Pi {
        input: BOOL,
        output: EMPTY,
    };
    assert_eq!(arrow.apply(BOOL), Some(EMPTY));
    assert_eq!(arrow.apply(EMPTY), None);
    assert_eq!(ClosedTypeKind::Ground(GroundTypeId(BOOL)).apply(BOOL), None);
}
