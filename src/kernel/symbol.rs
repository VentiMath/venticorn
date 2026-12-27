use super::atom::AtomId;
use std::fmt;

/// A named head. Each index belongs to exactly one namespace.
#[derive(
    Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize,
)]
pub enum Symbol {
    GlobalConstant(AtomId),
    LocalConstant(AtomId),
    Monomorph(AtomId),
    Synthetic(AtomId),
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::GlobalConstant(i) => write!(f, "g{}", i),
            Self::LocalConstant(i) => write!(f, "c{}", i),
            Self::Monomorph(i) => write!(f, "m{}", i),
            Self::Synthetic(i) => write!(f, "s{}", i),
        }
    }
}
