use super::atom::AtomId;
use std::fmt;

/// A named head. Each index belongs to exactly one namespace.
#[derive(
    Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize,
)]
pub enum Symbol {
    True,
    False,
    GlobalConstant(AtomId),
    #[serde(rename = "LocalConstant")]
    ScopedConstant(AtomId),
    /// Interned constant applied to its ordered type arguments.
    #[serde(rename = "Monomorph")]
    TypeApplication(AtomId),
    Synthetic(AtomId),
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::True => f.write_str("true"),
            Self::False => f.write_str("false"),
            Self::GlobalConstant(i) => write!(f, "g{}", i),
            Self::ScopedConstant(i) => write!(f, "c{}", i),
            Self::TypeApplication(i) => write!(f, "m{}", i),
            Self::Synthetic(i) => write!(f, "s{}", i),
        }
    }
}
