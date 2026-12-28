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
    Claim(Clause),
    // Older source proofs can submit a conjunction. Verify all siblings
    // against the same prior facts before admitting any of them.
    Conjunction(Vec<Clause>),
    #[cfg(feature = "bigcert")]
    Application {
        premise: Clause,
        instance: Clause,
    },
}

/// A universal clause and its argument bindings before printing a ground step.
#[cfg(feature = "bigcert")]
pub(crate) struct Application<'a> {
    pub premise: &'a Clause,
    pub substitution: &'a crate::variable_map::VariableMap,
}
