// Modified for Venticorn.
//! Resolved certificate instructions. A parsed claim still needs evidence.
use crate::clause::Clause;

pub(crate) enum ParsedStep {
    /// An inhabited type supplies a fresh symbol, never a fact.
    Arbitrary,
    /// A matching existential supplies its original symbols and defining facts.
    Witness {
        clauses: Vec<Clause>,
        ids: Vec<crate::atom::AtomId>,
    },
    Claim(Vec<Clause>),
    #[cfg(feature = "bigcert")]
    Application {
        premise: Clause,
        instance: Clause,
    },
}
