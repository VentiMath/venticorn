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

#[cfg(feature = "bigcert")]
impl Application<'_> {
    /// Explain a failed specialization without interpreting ill-typed terms
    /// as source values. Inspect only the slots used by this premise.
    pub(crate) fn substitution_error(&self) -> String {
        for (id, expected) in self
            .premise
            .literals
            .iter()
            .flat_map(|lit| lit.left.iter_vars().chain(lit.right.iter_vars()))
        {
            let Some(value) = self.substitution.get_mapping(id) else {
                return format!("missing certificate argument x{id}");
            };
            let actual = value.get_term_type();
            if expected != actual {
                return format!(
                    "certificate argument x{id} has type {actual:?}, expected {expected:?}"
                );
            }
            if value.has_any_variable() {
                return format!("certificate argument x{id} is not ground");
            }
        }
        "certificate substitution does not reproduce the requested instance".into()
    }
}
