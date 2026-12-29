// Modified for Venticorn.
//! Resolved certificate instructions. A parsed claim still needs evidence.
use crate::clause::Clause;

pub(crate) enum ParsedStep {
    /// A matching existential supplies its original symbols and defining facts.
    // An instruction can refer to existing evidence, never supply clauses.
    Witness {
        ids: Vec<crate::atom::AtomId>,
    },
    Claim(Clause),
    // Older source proofs can submit a conjunction. Verify all siblings
    // against the same prior facts before admitting any of them.
    Conjunction(Vec<Clause>),
    Application(crate::elaborator::lowering::CheckedApplication),
}

/// A universal clause and its argument bindings before printing a ground step.
pub(crate) struct Application<'a> {
    premise: &'a Clause,
    substitution: &'a crate::variable_map::VariableMap,
}

impl<'a> Application<'a> {
    pub(crate) fn new(
        premise: &'a Clause,
        substitution: &'a crate::variable_map::VariableMap,
    ) -> Result<Self, String> {
        let app = Self {
            premise,
            substitution,
        };
        app.check_scope()?;
        Ok(app)
    }

    pub(crate) fn premise(&self) -> &'a Clause {
        self.premise
    }
    pub(crate) fn substitution(&self) -> &'a crate::variable_map::VariableMap {
        self.substitution
    }

    /// Retain all literal positions until the generic premise has been checked.
    pub(crate) fn specialize_for_display(&self) -> Result<Clause, String> {
        let ground = self
            .substitution
            .specialize_for_replay(self.premise)
            .ok_or_else(|| self.substitution_error())?;
        if ground.has_any_variable() {
            return Err("unbound variable in premise".into());
        }
        Ok(ground)
    }

    /// No substitution may escape its inference scope, including bindings
    /// for unused slots. The normalizer checks used slots against the premise.
    fn check_scope(&self) -> Result<(), String> {
        self.substitution.check_ground_arguments()
    }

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

#[test]
fn an_unused_open_mapping_cannot_escape_the_proof_scope() {
    let premise = Clause::parse("c0(x0)");
    let mut values = crate::variable_map::VariableMap::new();
    values.set(0, crate::term::Term::parse("c1"));
    values.set(2, crate::term::Term::parse("c2(x1)"));
    assert_eq!(
        Application::new(&premise, &values).err().unwrap(),
        "certificate argument x2 is not ground"
    );
}

#[test]
fn display_retains_alternatives_that_coincide_after_application() {
    use crate::{term::Term, variable_map::VariableMap};
    let premise = Clause::parse("c1(x0) != c1(x1) or c2(x0) or c2(x1)");
    let mut values = VariableMap::new();
    for i in 0..2 {
        values.set(i, Term::parse("c0"));
    }
    let raw = Application::new(&premise, &values)
        .unwrap()
        .specialize_for_display()
        .unwrap();
    assert_eq!(raw.len(), 3);
    let checked = values.specialize_clause(&premise).unwrap();
    assert_eq!(checked, Clause::parse("c2(c0)"));
    assert_eq!(checked, raw.normalized());
}

#[test]
fn reject_a_local_slot_even_inside_a_ground_looking_application() {
    let premise = Clause::parse("c0(x0)");
    let mut bindings = crate::variable_map::VariableMap::new();
    bindings.set(0, crate::term::Term::parse("c1(x0)"));
    assert!(Application::new(&premise, &bindings).is_err());
}

#[test]
fn sparse_claim_arguments_cannot_shift_a_surviving_slot() {
    let premise = Clause::parse("c0(x0,x1)");
    let mut args = crate::variable_map::VariableMap::new();
    args.set(0, crate::term::Term::parse("c1"));
    args.set(2, crate::term::Term::parse("c2"));
    let claim = Application::new(&premise, &args).unwrap();
    assert!(claim.specialize_for_display().is_err());
}
