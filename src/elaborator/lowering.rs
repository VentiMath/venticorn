// Modified for Venticorn.
//! Translate checked values into first-order kernel terms. Reading a
//! proof term can resolve existing identities but cannot register them.
use crate::{
    acorn_value::{AcornValue, BinaryOp, FunctionApplication},
    atom::Atom,
    kernel::{
        clausifier::Clausifier,
        extended_term::{Branching, Guard},
        kernel_context::KernelContext,
    },
    literal::Literal,
    symbol_table::{check_normalized_type, NewConstantType},
    term::Term,
};
/// Negation belongs to the result of the whole predicate. In particular,
/// a negative argument cannot be turned into a negative application.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct SignedTerm {
    pub(crate) term: Term,
    pub(crate) negated: bool,
}

impl SignedTerm {
    pub(crate) fn compare(self, rhs: Self, different: bool) -> Literal {
        Literal::new(
            !(different ^ self.negated ^ rhs.negated),
            self.term,
            rhs.term,
        )
    }
}

impl KernelContext {
    /// Constructs a new term from a function application
    /// Function applications that are nested like f(x)(y) are flattened to f(x, y)
    fn term_from_application(
        &self,
        application: &FunctionApplication,
        bindings: Option<&[Term]>,
    ) -> Result<Term, String> {
        let application_type = application.get_type();
        check_normalized_type(&application_type)?;
        let term_type = self.map.get_closed_type(&application_type)?;
        let parts = application
            .iter_spine()
            .enumerate()
            .map(|(i, part)| match part {
                AcornValue::Bool(b) if i > 0 => Ok(Term::boolean_data(*b)),
                _ => self.bound_term(part, bindings),
            })
            .collect::<Result<Vec<_>, _>>()?;
        Term::from_spine(parts, term_type)
    }

    /// Constructs a new term from an AcornValue
    /// Returns an error if it's inconvertible.
    /// Existing callers may supply a Boolean locality flag.
    pub fn term_from_value(
        &mut self,
        value: &AcornValue,
        policy: impl Into<NewConstantType>,
    ) -> Result<Term, String> {
        let policy = policy.into();
        self.register_value(value, policy)?;
        self.bound_term(value, None)
    }

    /// Decode a term using only previously registered constant identities.
    pub(crate) fn bound_term(
        &self,
        value: &AcornValue,
        bindings: Option<&[Term]>,
    ) -> Result<Term, String> {
        match value {
            AcornValue::Variable(i, var_type) => {
                check_normalized_type(var_type)?;
                let declared = self.map.get_closed_type(var_type)?;
                match bindings {
                    None => Ok(Term::atom(declared, Atom::Variable(*i))),
                    Some(stack) => {
                        let t = stack.get(usize::from(*i)).ok_or_else(|| {
                            format!("unbound variable {i} at depth {}", stack.len())
                        })?;
                        if t.get_term_type() != declared {
                            return Err(format!("mistyped variable {i}, expected {var_type}"));
                        }
                        Ok(t.clone())
                    }
                }
            }
            AcornValue::Application(application) => {
                self.term_from_application(application, bindings)
            }
            AcornValue::Constant(c) => self.map.read_constant(c),
            AcornValue::Bool(true) => Ok(Term::new_true()),
            _ => Err(format!("Cannot convert {} to term", value)),
        }
    }
    pub(crate) fn register_value(
        &mut self,
        value: &AcornValue,
        policy: NewConstantType,
    ) -> Result<(), String> {
        self.map.add_from(value, policy)
    }

    /// Read a conditional in a term position without declaring symbols.
    /// An ordinary term is distinct from a malformed conditional.
    pub fn try_value_to_if_term(
        &self,
        value: &AcornValue,
        stack: &[Term],
    ) -> Result<Option<(Literal, Term, Term)>, String> {
        if !matches!(value, AcornValue::IfThenElse(..)) {
            return Ok(None);
        }
        let mut conversion = Clausifier::proof(self);
        let Branching::If(branch) = conversion.term_with_bindings(value, stack)? else {
            return Ok(None);
        };
        let (Guard::Literal(test), a, b) = *branch else {
            return Err("expected a literal condition".into());
        };
        Ok(Some((test, a.into_plain()?, b.into_plain()?)))
    }

    /// Probe a plain operand without allocating witnesses. Unsupported structure
    /// can be handled by the caller, while ill-typed bindings remain errors.
    pub(crate) fn try_plain_term(
        &self,
        value: &AcornValue,
        bindings: Option<&[Term]>,
    ) -> Result<Option<Term>, String> {
        // A Boolean constant inside an application is data. Only the
        // outer proposition can contribute a sign to the literal.
        fn plain(value: &AcornValue) -> bool {
            match value {
                AcornValue::Application(app) => {
                    plain(&app.function)
                        && app
                            .args
                            .iter()
                            .all(|x| matches!(x, AcornValue::Bool(false)) || plain(x))
                }
                _ => value.is_term(),
            }
        }
        if plain(value) {
            self.bound_term(value, bindings).map(Some)
        } else {
            Ok(None)
        }
    }

    /// At a Boolean equality boundary a negation flips the sign of
    /// the comparison. A negated term inside an application cannot be
    /// moved out this way.
    pub(crate) fn try_comparison_term(
        &self,
        mut value: &AcornValue,
        bindings: Option<&[Term]>,
    ) -> Result<Option<SignedTerm>, String> {
        let mut negated = false;
        while let AcornValue::Not(inner) = value {
            negated = !negated;
            value = inner;
        }
        match value {
            AcornValue::Bool(b) => Ok(Some(SignedTerm {
                term: Term::new_true(),
                negated: negated ^ !b,
            })),
            _ => Ok(self
                .try_plain_term(value, bindings)?
                .map(|term| SignedTerm { term, negated })),
        }
    }

    /// An unsupported shape can still be converted as a formula. A missing
    /// binding or malformed term must retain its original diagnostic.
    pub(crate) fn try_bound_literal(
        &self,
        value: &AcornValue,
        bindings: Option<&[Term]>,
    ) -> Result<Option<Literal>, String> {
        let mut value = value;
        let mut negative = false;
        while let AcornValue::Not(inner) = value {
            negative = !negative;
            value = inner;
        }
        if let AcornValue::Binary(op @ (BinaryOp::Equals | BinaryOp::NotEquals), left, right) =
            value
        {
            let Some(a) = self.try_comparison_term(left, bindings)? else {
                return Ok(None);
            };
            let Some(b) = self.try_comparison_term(right, bindings)? else {
                return Ok(None);
            };
            return Ok(Some(
                a.compare(b, negative ^ matches!(op, BinaryOp::NotEquals)),
            ));
        }
        Ok(self
            .try_comparison_term(value, bindings)?
            .map(|v| Literal::from_signed_term(v.term, negative == v.negated)))
    }

    #[cfg(test)]
    pub(crate) fn bound_literal(
        &self,
        value: &AcornValue,
        bindings: Option<&[Term]>,
    ) -> Result<Literal, String> {
        self.try_bound_literal(value, bindings)?
            .ok_or_else(|| format!("Cannot convert {value} to literal"))
    }
}

impl KernelContext {
    fn validate_proof_types(value: &AcornValue) -> Result<(), String> {
        value.validate()?;
        if !value.all_types(&|t| !t.has_empty_slot()) {
            return Err("incomplete type in proof expression".into());
        }
        Ok(())
    }

    pub(super) fn validate_statement(value: &AcornValue) -> Result<(), String> {
        Self::validate_proof_types(value)?;
        if !value.is_bool_type() {
            return Err("expected a Boolean proof statement".into());
        }
        Ok(())
    }

    /// Read a closed term using only identities already in this normalizer.
    /// Logical connectives and witness synthesis are outside this format.
    pub fn value_to_exact_term(&self, value: &AcornValue) -> Result<Term, String> {
        Self::validate_proof_types(value)?;
        self.bound_term(value, Some(&[]))
    }
}
