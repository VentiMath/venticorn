// Modified for Venticorn.
//! Resolved certificate instructions. A parsed claim still needs evidence.
use crate::clause::Clause;

pub(crate) enum ParsedStep {
    Witness {
        clauses: Vec<Clause>,
        ids: Option<Vec<crate::atom::AtomId>>,
    },
    Claim(Vec<Clause>),
    #[cfg(feature = "bigcert")]
    Application {
        premise: Clause,
        instance: Clause,
    },
}
