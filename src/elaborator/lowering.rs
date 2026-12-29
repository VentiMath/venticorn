// Modified for Venticorn.
//! Translate checked values into first-order kernel terms. Reading a
//! proof term can resolve existing identities but cannot register them.
use crate::{
    acorn_value::{AcornValue, BinaryOp, FunctionApplication},
    atom::{Atom, AtomId},
    clause::Clause,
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
    pub(crate) fn register_goal_constants(&mut self, goal: &AcornValue) -> Result<(), String> {
        self.map.register_goal_constants(goal)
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

    fn validate_statement(value: &AcornValue) -> Result<(), String> {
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

impl KernelContext {
    /// Parse a disjunction structurally. In particular, do not distribute,
    /// expand function equality or simplify repeated and reflexive literals.
    pub fn value_to_exact_clause(&self, value: &AcornValue) -> Result<Clause, String> {
        Self::validate_statement(value)?;
        let mut body = value;
        while let AcornValue::ForAll(_, inner) = body {
            body = inner;
        }
        let mut stack = vec![(body, false)];
        let mut literals = vec![];
        while let Some((value, negative)) = stack.pop() {
            match value {
                AcornValue::Not(inner) => stack.push((inner, !negative)),
                AcornValue::Binary(BinaryOp::Or, left, right) if !negative => {
                    stack.push((right, false));
                    stack.push((left, false));
                }
                AcornValue::Binary(BinaryOp::And, left, right) if negative => {
                    stack.push((right, true));
                    stack.push((left, true));
                }
                _ => {
                    let literal = self
                        .try_bound_literal(value, None)?
                        .ok_or("expected a literal in an exact clause")?;
                    literals.push(if negative { literal.negate() } else { literal });
                }
            }
        }
        Ok(Clause { literals })
    }

    /// Invert quotation for a single normalized clause. The raw decoder
    /// intentionally keeps source slots and duplicates for premise applications.
    pub fn lower_clause(&self, value: &AcornValue) -> Result<Clause, String> {
        if matches!(value, AcornValue::Bool(false)) {
            return Ok(Clause::impossible());
        }
        Ok(self.value_to_exact_clause(value)?.normalized())
    }

    /// Split only top-level conjunctions. Each source clause has its own
    /// binder scope, and a malformed suffix invalidates the whole result.
    pub fn value_to_exact_clauses(&self, value: &AcornValue) -> Result<Vec<Clause>, String> {
        let mut stack = vec![value];
        let mut clauses = vec![];
        while let Some(value) = stack.pop() {
            if let AcornValue::Binary(BinaryOp::And, left, right) = value {
                stack.push(right);
                stack.push(left);
            } else {
                clauses.push(self.value_to_exact_clause(value)?);
            }
        }
        Ok(clauses)
    }

    /// Read a quantified clause, leaving other statements to their caller.
    pub fn value_to_exact_forall_clause(
        &self,
        value: &AcornValue,
    ) -> Result<Option<Clause>, String> {
        if matches!(value, AcornValue::ForAll(..)) {
            self.value_to_exact_clause(value).map(Some)
        } else {
            Ok(None)
        }
    }

    /// Resolve arguments in the existing namespace without introducing symbols.
    fn lower_claim_arguments(
        &self,
        params: &[crate::acorn_type::AcornType],
        args: &[AcornValue],
    ) -> Result<crate::variable_map::VariableMap, String> {
        if params.len() != args.len() {
            return Err("incomplete premise application".into());
        }
        let mut substitution = crate::variable_map::VariableMap::new();
        for (i, (ty, arg)) in params.iter().zip(args).enumerate() {
            if ty != &arg.get_type() {
                return Err("mistyped premise argument".into());
            }
            let term = self.value_to_exact_term(arg)?;
            substitution.set(
                AtomId::try_from(i).map_err(|_| "too many premise arguments")?,
                term,
            );
        }
        Ok(substitution)
    }

    /// Decode a fully applied certificate function. Preserve the argument
    /// slots through substitution, before canonicalizing the lookup key.
    #[cfg(test)]
    pub(crate) fn applied_premise(
        &self,
        value: &AcornValue,
    ) -> Result<Option<(Clause, Clause)>, String> {
        Ok(self
            .checked_application(value)?
            .map(CheckedApplication::into_parts))
    }

    pub(crate) fn checked_application(
        &self,
        value: &AcornValue,
    ) -> Result<Option<CheckedApplication>, String> {
        let AcornValue::Application(app) = value else {
            return Ok(None);
        };
        let AcornValue::Lambda(params, body) = app.function.as_ref() else {
            return Ok(None);
        };
        Self::validate_statement(value)?;
        if params.len() != app.args.len() {
            return Err("incomplete premise application".into());
        }
        let premise =
            self.value_to_exact_clause(&AcornValue::forall(params.clone(), body.as_ref().clone()))?;
        // An inlined constant function such as function(x: T) { true }(t)
        // has no premise variables. Check it as an ordinary ground line.
        if !premise.has_any_variable() {
            return Ok(None);
        }
        // A closed lambda argument may reduce a predicate application to
        // a literal. Keep the exact universal premise as a separate obligation.
        // Never allocate a new function while reading the resulting clause.
        // False denotes a signed literal, not a standalone kernel term.
        // Substitute in source space in that case, keeping the premise intact
        // for the independent universal lookup. Never simplify the disjunction.
        if app
            .args
            .iter()
            .any(|arg| matches!(arg, AcornValue::Bool(false) | AcornValue::Lambda(..)))
        {
            let ground = if app.args.iter().any(AcornValue::is_lambda) {
                let term = crate::elaborator::to_term::to_term(value)?;
                crate::elaborator::to_term::normalize_term(&term)?
            } else {
                value.clone().expand_lambdas(0)
            };
            let instance = self.value_to_exact_clause(&ground)?;
            if instance.has_any_variable() {
                return Err("unbound variable in premise".into());
            }
            return Ok(Some(CheckedApplication(premise, instance)));
        }
        let substitution = self.lower_claim_arguments(params, &app.args)?;
        let instance = crate::kernel::certificate_step::Application::new(&premise, &substitution)?
            .specialize_for_display()?;
        Ok(Some(CheckedApplication(premise, instance)))
    }

    /// Decode an evaluated proof condition with no authority to declare symbols.
    pub(crate) fn proof_condition(&self, value: &AcornValue) -> Result<Vec<Clause>, String> {
        Self::validate_statement(value)?;
        Clausifier::proof(self).clauses(value)
    }

    /// An ordinary claim can be read directly without building a list of clauses.
    /// Leave conjunctions and formulas requiring the proof clausifier to their caller.
    pub(crate) fn read_single_claim(&self, value: &AcornValue) -> Result<Option<Clause>, String> {
        if matches!(value, AcornValue::Binary(BinaryOp::And, ..))
            || Self::needs_proof_clausifier(value)
        {
            return Ok(None);
        }
        self.value_to_exact_clause(value).map(Some)
    }

    fn needs_proof_clausifier(value: &AcornValue) -> bool {
        matches!(value, AcornValue::Not(inner) if matches!(inner.as_ref(),AcornValue::Exists(..)))
            || matches!(value, AcornValue::Bool(_))
            || value.contains_lambda()
    }

    /// Preserve the literal multiplicity used to check an explicit line.
    /// The read-only clausifier handles lifted closures and Boolean constants.
    /// Ordinary source claims must already have clause shape.
    pub(crate) fn checker_clauses(&self, value: &AcornValue) -> Result<Vec<Clause>, String> {
        // A negated existential is a universal obligation. Open the
        // binders together so all uses share their original slots.
        if Self::needs_proof_clausifier(value) {
            self.proof_clauses(value)
        } else {
            self.value_to_exact_clauses(value)
        }
    }

    /// Sort only the proof view. Quoting needs the original literal order.
    pub(crate) fn proof_clauses(&self, value: &AcornValue) -> Result<Vec<Clause>, String> {
        let mut clauses = self.clauses_from_value(value)?;
        for clause in &mut clauses {
            clause.literals.sort();
        }
        Ok(clauses)
    }

    /// Read a universally quantified disjunction without allocating new names.
    /// Preserve source order, duplicate occurrences and bound variable slots.
    pub fn clause_from_value(&self, value: &AcornValue) -> Result<Clause, String> {
        value.validate()?;
        if !value.is_bool_type() {
            return Err("a clause must be Boolean".into());
        }
        let mut clauses = Clausifier::proof(self).cnf(value)?.into_iter();
        if clauses.len() != 1 {
            return Err("expected a single clause".into());
        }
        Ok(Clause {
            literals: clauses.next().unwrap(),
        })
    }

    /// Split a checked conjunction into source clauses without simplifying
    /// their literal positions. Each conjunct may bind its own variables.
    pub fn clauses_from_value(&self, value: &AcornValue) -> Result<Vec<Clause>, String> {
        Self::validate_statement(value)?;
        Ok(Clausifier::proof(self)
            .cnf(value)?
            .into_iter()
            .map(|literals| Clause { literals })
            .collect())
    }
}

#[test]
fn claim_arguments_require_the_existing_namespace_and_exact_arity() {
    use crate::{acorn_type::AcornType, module::ModuleId};
    let arg = AcornValue::constant(ModuleId(2), "flag".into(), vec![], AcornType::Bool);
    let args = std::slice::from_ref(&arg);
    let params = &[AcornType::Bool];
    let mut k = KernelContext::new();
    assert!(k.lower_claim_arguments(params, args).is_err());
    k.register_value(&arg, NewConstantType::Local).unwrap();
    assert!(k.lower_claim_arguments(&[], args).is_err());
    assert!(k.lower_claim_arguments(params, &[]).is_err());
    assert!(k.lower_claim_arguments(params, args).is_ok());
}

/// Only the typed decoder may pair a universal premise with an instance.
/// The checker must still establish that this premise is available.
pub(crate) struct CheckedApplication(Clause, Clause);
impl CheckedApplication {
    pub(crate) fn instance(&self) -> &Clause {
        &self.1
    }
    pub(crate) fn into_parts(self) -> (Clause, Clause) {
        (self.0, self.1)
    }
}

#[test]
fn mistyped_argument_cannot_create_an_ex_falso_application() {
    use crate::acorn_type::AcornType;
    let opaque = AcornType::Data(
        crate::acorn_type::Datatype::new(crate::module::ModuleId::FIRST_NORMAL, "Other".into()),
        vec![],
    );
    let body = AcornValue::not_equals(
        AcornValue::Variable(0, opaque.clone()),
        AcornValue::Variable(0, opaque.clone()),
    );
    let claim = AcornValue::Application(FunctionApplication {
        function: Box::new(AcornValue::Lambda(vec![opaque], Box::new(body))),
        args: vec![AcornValue::Bool(true)],
    });
    assert!(KernelContext::new().checked_application(&claim).is_err());
}
