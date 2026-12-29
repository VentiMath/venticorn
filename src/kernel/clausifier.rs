// Modified for Venticorn.
//! One clausifier owns the local variable stack and accumulated
//! definitions for a single conversion. Only the facts constructor can
//! allocate symbols. Proof decoding borrows a read-only context.
pub mod cnf;
use super::{
    extended_term::{Branching, ExtendedTerm, Guard},
    kernel_context::KernelContext,
};
#[cfg(test)]
use crate::module::ModuleId;
use crate::{
    acorn_type::AcornType,
    acorn_value::{AcornValue, FunctionApplication},
    atom::{Atom, AtomId},
    clause::Clause,
    literal::Literal,
    term::Term,
};
use std::collections::HashMap;

use crate::cnf::Cnf;
use crate::symbol_table::check_normalized_type;

/// Only the fact path can reserve existential identities.
enum Symbols<'a> {
    Facts(&'a mut KernelContext),
    Proof(&'a KernelContext),
}

impl Symbols<'_> {
    fn get(&self) -> &KernelContext {
        match self {
            Self::Facts(n) => n,
            Self::Proof(n) => n,
        }
    }
    fn declare(&mut self, ty: AcornType) -> Result<AtomId, String> {
        match self {
            Self::Facts(n) => n.declare_synthetic_atom(ty),
            Self::Proof(_) => Err("a proof claim cannot create a witness".into()),
        }
    }
}

/// One stack slot per source binder. Variable IDs remain fresh across sibling
/// branches because distribution may put both branches in the same clause.
pub(crate) struct Clausifier<'a> {
    symbols: Symbols<'a>,
    stack: Vec<Term>,
    // An argument can itself be a variable. Only universal binders supply
    // new parameters for a witness, never aliases passed to a lambda.
    universals: Vec<usize>,
    external_vars: Vec<Term>,
    // External bindings may be sparse. New binders occupy dense slots after them.
    external_width: usize,
    declared: crate::kernel::local_context::LocalContext,
    // Definitions are unconditional. They must not be distributed into the
    // surrounding formula, even when it is negated or occurs in a disjunct.
    definitions: Vec<crate::kernel::compact_clause::ThinClause>,
    // Only occurrences with the same lexical bindings can share a definition.
    lambdas: Vec<(AcornValue, Vec<Term>, Term)>,
}

impl<'a> Clausifier<'a> {
    pub(crate) fn new(symbols: &'a mut KernelContext) -> Self {
        Self::with_symbols(Symbols::Facts(symbols))
    }

    pub(crate) fn proof(symbols: &'a KernelContext) -> Self {
        Self::with_symbols(Symbols::Proof(symbols))
    }

    // All temporary binders and definitions are local to this conversion.
    // Only the Facts variant can publish newly declared symbols.
    fn with_symbols(symbols: Symbols<'a>) -> Self {
        Self {
            symbols,
            stack: vec![],
            universals: vec![],
            external_vars: vec![],
            external_width: 0,
            declared: crate::kernel::local_context::LocalContext::empty(),
            definitions: Vec::new(),
            lambdas: Vec::new(),
        }
    }

    /// Only facts expand function equality. Proof claims retain the
    /// original typed literal and cannot allocate new witnesses.
    pub(crate) fn fact_clauses(&mut self, value: &AcornValue) -> Result<Vec<Clause>, String> {
        let mut clauses = self.single_conclusion(value)?;
        if self.definitions.is_empty() {
            return Ok(clauses);
        }
        {
            let mut out = Vec::with_capacity(self.definitions.len() + clauses.len());
            let k = self.symbols.get().kernel_context();
            for c in self.definitions.drain(..) {
                out.push(crate::kernel::stored_definition::recover(c, k)?);
            }
            out.append(&mut clauses);
            Ok(out)
        }
    }

    /// An asserted conjunction needs both projections. Resolve a private
    /// Boolean head immediately instead of allocating it and then submitting
    /// its definition and the assertion to the prover. Nested connectives
    /// still use both implications when another clause needs that head.
    fn single_conclusion(&mut self, value: &AcornValue) -> Result<Vec<Clause>, String> {
        if let Some(row) = self.try_inline_literal_body(value)? {
            return Ok(row.into_clauses());
        }
        self.clauses(value)
    }

    fn save_definition(&mut self, cnf: Cnf) -> Result<(), String> {
        let kernel = self.symbols.get().kernel_context();
        for c in cnf.into_clauses() {
            self.definitions
                .push(crate::kernel::stored_definition::store(c, kernel)?);
        }
        Ok(())
    }

    /// Lower a functional comparison in its current lexical scope instead of
    /// rewriting every ancestor. A negated equality needs a shared input
    /// witnessing disagreement. Proof claims cannot allocate such witnesses.
    fn compare_functions(
        &mut self,
        left: &AcornValue,
        right: &AcornValue,
        signature: &crate::acorn_type::FunctionType,
        different: bool,
    ) -> Result<Cnf, String> {
        if left.is_term() && right.is_term() {
            // Only two concrete names can stay opaque. Partial applications
            // need a shared input to expose their definitions, and function
            // variables may be instantiated by such applications later.
            // Keep the witness scoped, including over abstract domains.
            if different
                && !signature.arg_types.iter().any(AcornType::has_arbitrary)
                && matches!(left, AcornValue::Constant(_))
                && matches!(right, AcornValue::Constant(_))
            {
                let a = self.comparison_operand(left)?;
                let b = self.comparison_operand(right)?;
                return Ok(a.compare(b, false));
            }
            return self.pointwise(left, right, signature, different);
        }
        let depth = AtomId::try_from(self.stack.len()).map_err(|_| "too many function binders")?;
        let width = AtomId::try_from(signature.arg_types.len())
            .map_err(|_| "too many function arguments")?;
        let end = depth
            .checked_add(width)
            .ok_or("too many function binders")?;
        let apply = |f: &AcornValue| {
            let args = (depth..end)
                .zip(&signature.arg_types)
                .map(|(id, ty)| AcornValue::Variable(id, ty.clone()))
                .collect();
            AcornValue::apply(f.clone().insert_stack(depth, width), args)
        };
        let a = apply(left);
        let b = apply(right);
        if different {
            // Disagreement is existential, even when the domain may be empty.
            let body = AcornValue::not_equals(a, b);
            self.quantified(&signature.arg_types, &body, false, false)
        } else {
            self.quantified(&signature.arg_types, &AcornValue::equals(a, b), true, false)
        }
    }

    fn pointwise(
        &mut self,
        left: &AcornValue,
        right: &AcornValue,
        signature: &crate::acorn_type::FunctionType,
        different: bool,
    ) -> Result<Cnf, String> {
        let a = self.comparison_operand(left)?;
        let b = self.comparison_operand(right)?;
        let ty = self
            .symbols
            .get()
            .map
            .get_closed_type(&signature.return_type)?;
        let start = self.stack.len();
        let bind = if different {
            self.push_witnesses(&signature.arg_types)
        } else {
            self.push_universals(&signature.arg_types)
        };
        let result = bind.map(|()| {
            let args = &self.stack[start..];
            a.apply(args, ty).compare(b.apply(args, ty), !different)
        });
        self.restore_scope(start);
        result
    }

    pub(crate) fn clauses(&mut self, value: &AcornValue) -> Result<Vec<Clause>, String> {
        // Conditions can allocate variables after the surrounding lexical stack was built.
        let cnf = self.cnf(value)?;
        if self.external_width != 0 {
            return Ok(cnf.into_clauses());
        }
        let mut clauses = Vec::new();
        for row in cnf {
            self.declared.check_literals(&row)?;
            if !row.iter().any(Literal::is_tautology) {
                clauses.push(Clause::new(row));
            }
        }
        Ok(clauses)
    }

    pub(crate) fn cnf(&mut self, value: &AcornValue) -> Result<Cnf, String> {
        self.term_cnf(value, false)
    }

    /// A propositional clause can bypass compound term conversion.
    /// Bail out before mutating the stack or allocating names. Functional
    /// comparisons must still emit pointwise facts on the full path.
    fn try_inline_literal_body(&self, value: &AcornValue) -> Result<Option<Cnf>, String> {
        use crate::acorn_value::BinaryOp;
        let mut pending = vec![value];
        let mut out = Cnf::false_value();
        while let Some(x) = pending.pop() {
            if let AcornValue::Binary(BinaryOp::Or, left, right) = x {
                pending.push(right);
                pending.push(left);
                continue;
            }
            if let AcornValue::Binary(BinaryOp::Equals | BinaryOp::NotEquals, left, _) = x {
                if left.get_type().is_functional() || x.contains_match() {
                    return Ok(None);
                }
            }
            let Some(literal) = self.symbols.get().try_bound_literal(x, Some(&self.stack))? else {
                return Ok(None);
            };
            out = out.or(Cnf::from_literal(literal));
        }
        Ok(Some(out))
    }
    // Use a closed predicate for a positive universal below a connective.
    // Its checked definition supplies both polarities. Never introduce an
    // inhabitant of an uncertain domain or allocate names while reading claims.
    fn branch_cnf(&mut self, value: &AcornValue, negative: bool) -> Result<Cnf, String> {
        if !negative
            && self.stack.len() == self.universals.len()
            && self.external_vars.is_empty()
            && matches!(self.symbols, Symbols::Facts(_))
        {
            if let AcornValue::ForAll(types, body) = value {
                if body.is_term()
                    && types
                        .iter()
                        .all(|t| self.symbols.get().proof_scope().inhabited(t))
                {
                    let term = self.define_boolean(value)?;
                    return Ok(Cnf::from_literal(Literal::positive(term)));
                }
            }
        }
        self.term_cnf(value, negative)
    }

    fn term_cnf(&mut self, value: &AcornValue, negate: bool) -> Result<Cnf, String> {
        use crate::elaborator::to_term::Formula;
        use crate::kernel::logic::Logic;
        match Formula::view(value) {
            Formula::Connective(Logic::Eq, left, inverted, right)
                if matches!(
                    (left, right),
                    (AcornValue::ForAll(..), AcornValue::Bool(true))
                        | (AcornValue::Bool(true), AcornValue::ForAll(..))
                ) =>
            {
                let all = if matches!(left, AcornValue::ForAll(..)) {
                    left
                } else {
                    right
                };
                self.branch_cnf(all, negate ^ inverted)
            }
            Formula::Connective(Logic::Eq, left, inverted, right) => {
                if AcornValue::compare_match_arms(left, right)
                    || !left.is_bool_type() && value.contains_match()
                {
                    self.match_cases(value, negate)
                } else {
                    self.comparison(left, right, negate ^ inverted)
                }
            }
            Formula::Connective(op, x, negative, y) => {
                if op == Logic::Or && !negative && !negate {
                    // Proof reading never creates symbols. A closed fact can
                    // share a conjunction by defining a Boolean in both
                    // directions, leaving just one literal in the outer row.
                    if self.stack.is_empty()
                        && self.external_vars.is_empty()
                        && matches!(self.symbols, Symbols::Facts(_))
                    {
                        let pair = |v: &AcornValue| match Formula::view(v) {
                            Formula::Connective(Logic::And, a, false, b) => {
                                a.is_term() && b.is_term() && a.is_bool_type() && b.is_bool_type()
                            }
                            _ => false,
                        };
                        let (left, right) = (pair(x), pair(y));
                        if (left || right) && (left || x.is_term()) && (right || y.is_term()) {
                            let mut branch = |v: &AcornValue, share: bool| -> Result<Cnf, String> {
                                if share {
                                    Ok(Cnf::from_literal(Literal::positive(
                                        self.define_boolean(v)?,
                                    )))
                                } else {
                                    self.term_cnf(v, false)
                                }
                            };
                            return Ok(branch(x, left)?.or(branch(y, right)?));
                        }
                    }
                    if let Some(row) = self.try_inline_literal_body(value)? {
                        return Ok(row);
                    }
                }
                // Opening an induction conclusion here keeps its predicate
                // directly available to matching. A private predicate would
                // capture every outer parameter and require a second join.
                // Explicitly quoted literals still go through branch_cnf.
                let guarded = op == Logic::Or && negative;
                let inline = !self.stack.is_empty() || (guarded && !x.is_term());
                let mut lower = |v: &AcornValue, sign| {
                    if inline {
                        self.term_cnf(v, sign)
                    } else {
                        self.branch_cnf(v, sign)
                    }
                };
                let a = lower(x, negate ^ negative)?;
                let b = lower(y, negate)?;
                Ok(if (op == Logic::And) ^ negate {
                    a.and(b)
                } else {
                    a.or(b)
                })
            }
            Formula::Negative(x) => self.term_cnf(x, !negate),
            Formula::Quantified(all, types, body) => {
                self.quantified(types, body, all ^ negate, negate)
            }
            Formula::Conditional(c, x, y) => {
                if let Some(arm) = Self::selected_arm(c, x, y) {
                    return self.term_cnf(arm, negate);
                }
                let guard = self.guard(c)?;
                let a = self.term_cnf(x, negate)?;
                let b = self.term_cnf(y, negate)?;
                Ok(guard.select(a, b))
            }
            Formula::Leaf(value) => match value {
                AcornValue::Match(_, cases) => {
                    self.symbols.get().map.match_symbols(cases)?;
                    // Boolean matches are conjunctions of guarded cases. Keep
                    // the entire conjunction under the requested polarity.
                    let depth =
                        AtomId::try_from(self.stack.len()).map_err(|_| "too many match binders")?;
                    let expanded = value.clone().replace_match(depth)?.expand_lambdas(depth);
                    self.term_cnf(&expanded, negate)
                }
                AcornValue::Application(app) if self.reduce_lambda_head(app) => {
                    if let Some(cnf) = self.apply_lambda(app, |c, body| c.term_cnf(body, negate))? {
                        return Ok(cnf);
                    }
                    // Partial and curried calls still need capture-free substitution.
                    let reduced = self.reduce_application(value)?;
                    self.term_cnf(&reduced, negate)
                }

                AcornValue::Application(_) if value.contains_match() => {
                    self.match_cases(value, negate)
                }
                AcornValue::Try(..) => Err("postfix ? is unsupported in proofs".into()),
                _ => self.predicate(value, negate),
            },
        }
    }

    fn predicate(&mut self, value: &AcornValue, negate: bool) -> Result<Cnf, String> {
        if let Some(signed) = self
            .symbols
            .get()
            .try_comparison_term(value, Some(&self.stack))?
        {
            return Ok(Cnf::from_literal(Literal::from_signed_term(
                signed.term,
                !(signed.negated ^ negate),
            )));
        }
        if let AcornValue::Application(app) = value {
            return Ok(self.apply_terms(app)?.predicate(negate));
        }
        Err(format!("Cannot convert {value} to literal"))
    }

    // Collapse before allocating witnesses or expanding the other operands.
    // Callers have already checked the types of the complete input.
    fn selected_arm<'arm>(
        c: &AcornValue,
        yes: &'arm AcornValue,
        no: &'arm AcornValue,
    ) -> Option<&'arm AcornValue> {
        match c {
            AcornValue::Bool(true) => Some(yes),
            AcornValue::Bool(false) => Some(no),
            _ if yes == no => Some(yes),
            _ => None,
        }
    }

    fn guard(&mut self, value: &AcornValue) -> Result<Guard, String> {
        if !value.is_bool_type() {
            return Err("expected a Boolean condition".into());
        }
        if let Some(literal) = self
            .symbols
            .get()
            .try_bound_literal(value, Some(&self.stack))?
        {
            return Ok(Guard::Literal(literal));
        }
        Ok(Guard::Formula {
            negative: self.term_cnf(value, true)?,
            positive: self.term_cnf(value, false)?,
        })
    }

    pub(crate) fn term_with_bindings(
        &mut self,
        value: &AcornValue,
        stack: &[Term],
    ) -> Result<ExtendedTerm, String> {
        self.external_width = 0;
        self.declared = crate::kernel::local_context::LocalContext::empty();
        self.stack = stack.to_vec();
        self.external_vars.clear();
        // External bindings can contain applied variables or share a
        // variable. Recover each free head just once, in first-use order.
        self.universals.clear();
        let mut seen = HashMap::new();
        for t in stack {
            for (id, ty) in t.iter_vars() {
                match seen.insert(id, ty) {
                    Some(old) if old != ty => {
                        return Err(format!("inconsistent type for variable {id}"))
                    }
                    Some(_) => continue,
                    None => {
                        self.external_vars.push(Term::atom(ty, Atom::Variable(id)));
                        self.external_width = self.external_width.max(usize::from(id) + 1);
                    }
                }
            }
        }
        self.branching_term(value)
    }

    fn reduce_lambda_head(&self, app: &FunctionApplication) -> bool {
        let mut head = app.function.as_ref();
        while let AcornValue::Application(inner) = head {
            head = &inner.function;
        }
        // Generated proof lines must match the instantiated clause before
        // beta reduction. Use only a definition already present in this scope.
        head.is_lambda() && self.closed_function(head).is_none()
    }

    /// Bind a saturated lambda without copying its body. Arguments are
    /// read in the caller's scope, before any parameter becomes visible.
    fn apply_lambda<T>(
        &mut self,
        app: &FunctionApplication,
        lower: impl FnOnce(&mut Self, &AcornValue) -> Result<T, String>,
    ) -> Result<Option<T>, String> {
        let AcornValue::Lambda(params, body) = app.function.as_ref() else {
            return Ok(None);
        };
        if params.len() != app.args.len() || !app.args.iter().all(AcornValue::is_term) {
            return Ok(None);
        }
        let start = self.stack.len();
        let result = (|| {
            for (arg, param) in app.args.iter().zip(params) {
                let expected = self.symbols.get().map.get_closed_type(param)?;
                let term = self
                    .symbols
                    .get()
                    .bound_term(arg, Some(&self.stack[..start]))?;
                if term.get_term_type() != expected {
                    return Err("wrong lambda argument type".into());
                }
                self.stack.push(term);
            }
            lower(self, body)
        })();
        self.restore_scope(start);
        result.map(Some)
    }

    fn reduce_application(&self, value: &AcornValue) -> Result<AcornValue, String> {
        let depth = AtomId::try_from(self.stack.len()).map_err(|_| "too many lambda binders")?;
        Ok(value.clone().expand_lambdas(depth))
    }

    /// The head has already been checked for a reducible lambda.
    fn apply_terms(&mut self, app: &FunctionApplication) -> Result<ExtendedTerm, String> {
        let AcornType::Function(signature) = app.function.get_type() else {
            return Err("expected a function in term application".into());
        };
        if app.args.is_empty() || app.args.len() > signature.arg_types.len() {
            return Err("wrong argument count in term application".into());
        }
        let result = signature.applied_type(app.args.len());
        check_normalized_type(&result)?;
        let ty = self.symbols.get().map.get_closed_type(&result)?;
        if matches!(app.function.as_ref(), AcornValue::IfThenElse(..))
            && app.args.iter().all(AcornValue::is_term)
        {
            let heads = self.branching_term(&app.function)?;
            let args = app
                .args
                .iter()
                .map(|arg| self.symbols.get().bound_term(arg, Some(&self.stack)))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(heads.apply(&args, ty));
        }
        let head = self.branching_term(&app.function)?;
        // Split one ground Boolean argument on its truth value. Keep
        // a shared definition for predicates with captured variables. Avoid
        // cross products with other compound arguments and never duplicate
        // a quantifier, a match or a computation with scoped witnesses.
        let mut inline = None;
        if self.stack.is_empty() && self.external_vars.is_empty() && app.function.is_term() {
            for (index, arg) in app.args.iter().enumerate() {
                if arg.is_term() {
                    continue;
                }
                if inline.is_some()
                    || !matches!(arg,AcornValue::Binary(crate::acorn_value::BinaryOp::And|crate::acorn_value::BinaryOp::Or,a,b) if a.is_term() && b.is_term() && a.is_bool_type() && b.is_bool_type())
                {
                    inline = None;
                    break;
                }
                inline = Some(index);
            }
        }
        let arguments = app.args.iter().enumerate().map(|(index, arg)| {
            if inline == Some(index) {
                Ok(Branching::If(Box::new((
                    self.guard(arg)?,
                    Branching::Plain(Term::boolean_data(true)),
                    Branching::Plain(Term::boolean_data(false)),
                ))))
            } else {
                self.branching_term(arg)
            }
        });
        head.apply_branches(arguments, ty)
    }

    fn closed_function(&self, value: &AcornValue) -> Option<Term> {
        if !self.stack.is_empty() || !self.external_vars.is_empty() {
            return None;
        }
        self.symbols
            .get()
            .closed_lambdas
            .iter()
            .find_map(|(v, term)| (v == value).then(|| term.clone()))
            .or_else(|| {
                self.symbols
                    .get()
                    .lifted_lambdas
                    .iter()
                    .find_map(|(v, term)| {
                        // The renderer prints the entire abstraction followed by
                        // its captures. Use the unapplied head before lowering them.
                        (v == value).then(|| Term::atom(term.get_head_type(), term.head()))
                    })
            })
    }

    // Match a closed use of a previously lifted function. Only ordinary
    // typed constants can instantiate its outer universal parameters.
    // Check the whole substituted expression, including nested binders,
    // before using the existing symbol in search or replay.
    fn instantiated_lambda(&self, value: &AcornValue) -> Option<Term> {
        if !self.external_vars.is_empty() {
            return None;
        }
        let depth = AtomId::try_from(self.stack.len()).ok()?;
        let n = self.symbols.get();
        for (key, term) in &n.lifted_lambdas {
            if term.num_args() == 0 {
                continue;
            }
            let AcornValue::Lambda(types, body) = key else {
                continue;
            };
            if body.get_type() != value.get_type() {
                continue;
            }
            let mut captures = vec![None; types.len()];
            infer_captures(body, value, &mut captures);
            let Some(arguments) = captures.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            // A rendered application may sit inside a witness condition.
            // Shift the closed instance's own binders past every outer
            // slot. A reference to any of those slots must fail this test.
            let mut instance = body.as_ref().clone().bind_values(0, 0, &arguments);
            let mut overflow = false;
            if depth != 0 {
                visit_variables(&mut instance, &mut |slot| {
                    if let Some(shifted) = slot.checked_add(depth) {
                        *slot = shifted;
                    } else {
                        overflow = true;
                    }
                });
            }
            if overflow || instance != *value {
                continue;
            }
            let terms = arguments
                .iter()
                .map(|v| n.bound_term(v, None))
                .collect::<Result<Vec<_>, _>>()
                .ok()?;
            return Some(term.replace_args(terms));
        }
        None
    }

    /// Name a function in argument position and constrain it at arbitrary
    /// inputs. The definition is independent of the polarity of its use.
    fn lambda_term(
        &mut self,
        value: &AcornValue,
        params: &[AcornType],
        body: &AcornValue,
    ) -> Result<ExtendedTerm, String> {
        // The same closed function must denote the same object across
        // facts, even if it is only ever passed to opaque predicates.
        let closed = self.stack.is_empty() && self.external_vars.is_empty();
        if let Some(term) = self.closed_function(value) {
            return Ok(Branching::Plain(term));
        }
        if let Some(term) = self.instantiated_lambda(value) {
            return Ok(Branching::Plain(term));
        }
        if let Some((_, _, term)) = self
            .lambdas
            .iter()
            .find(|(v, scope, _)| v == value && scope == &self.stack)
        {
            return Ok(Branching::Plain(term.clone()));
        }
        // An existing universal abstraction can be applied to any typed
        // arguments, including local aliases supplied by proof replay.
        // Only publish a fresh abstraction if all captures are universal.
        let mut lifted = None;
        let function = if !closed && self.external_vars.is_empty() {
            AtomId::try_from(self.stack.len()).map_err(|_| "too many lambda captures")?;
            let mut body = value.clone();
            let mut slots = vec![false; self.stack.len()];
            visit_variables(&mut body, &mut |i| {
                if let Some(used) = slots.get_mut(*i as usize) {
                    *used = true;
                }
            });
            let mut indices = vec![0; slots.len()];
            let mut args = Vec::new();
            for (i, used) in slots.iter().enumerate() {
                if *used {
                    indices[i] = args.len() as AtomId;
                    args.push(self.stack[i].clone());
                }
            }
            // Remove only unused outer slots. All inner binders move by
            // the same amount, preserving their relative indices.
            let unused = (slots.len() - args.len()) as AtomId;
            visit_variables(&mut body, &mut |i| {
                *i = indices
                    .get(*i as usize)
                    .copied()
                    .unwrap_or_else(|| *i - unused)
            });
            let types: Vec<_> = args
                .iter()
                .map(|t| self.symbols.get().map.get_type(t.get_term_type()).clone())
                .collect();
            let key = AcornValue::lambda(types.clone(), body);
            if types.is_empty() {
                if let Some((_, term)) = self
                    .symbols
                    .get()
                    .closed_lambdas
                    .iter()
                    .find(|(v, _)| v == &key)
                {
                    return Ok(Branching::Plain(term.clone()));
                }
            }
            if let Some((_, term)) = self
                .symbols
                .get()
                .lifted_lambdas
                .iter()
                .find(|(v, _)| v == &key)
            {
                return Ok(Branching::Plain(term.replace_args(args)));
            }
            if self.universals.len() == self.stack.len() {
                lifted = Some(key);
                self.witness_term(&value.get_type(), &args, &types)?
            } else {
                self.make_witness(&value.get_type())?
            }
        } else {
            self.make_witness(&value.get_type())?
        };
        let start = self.stack.len();
        let definition = (|| -> Result<Cnf, String> {
            self.push_universals(params)?;
            let output = body.get_type();
            let result = self.symbols.get().map.get_closed_type(&output)?;
            let applied = Branching::Plain(function.clone()).apply(&self.stack[start..], result);
            if output == AcornType::Bool {
                let positive = self.term_cnf(body, false)?;
                let negative = self.term_cnf(body, true)?;
                Ok(Cnf::define_predicate(
                    applied.into_plain()?,
                    positive,
                    negative,
                ))
            } else {
                Ok(applied.compare(self.branching_term(body)?, true))
            }
        })();
        self.restore_scope(start);
        self.save_definition(definition?)?;
        if closed {
            if let Symbols::Facts(n) = &mut self.symbols {
                n.closed_lambdas.push((value.clone(), function.clone()));
            }
        } else if let Some(key) = lifted {
            if let Symbols::Facts(n) = &mut self.symbols {
                if function.num_args() == 0 {
                    n.closed_lambdas.push((key, function.clone()));
                } else {
                    n.lifted_lambdas.push((key, function.clone()));
                }
            }
        } else {
            self.lambdas
                .push((value.clone(), self.stack.clone(), function.clone()));
        }
        Ok(Branching::Plain(function))
    }

    /// Name a Boolean used as data. Reserve its head before either
    /// polarity can introduce dependent witnesses, and record both
    /// directions of the definition before returning the head.
    /// Introduce a Boolean for a formula and record both implications.
    /// This generated definition carries no existential choice of its own.
    fn define_boolean(&mut self, value: &AcornValue) -> Result<Term, String> {
        let term = self.make_witness(&AcornType::Bool)?;
        let positive = self.term_cnf(value, false)?;
        let negative = self.term_cnf(value, true)?;
        self.save_definition(Cnf::define_predicate(term.clone(), positive, negative))?;
        Ok(term)
    }

    fn branching_term(&mut self, value: &AcornValue) -> Result<ExtendedTerm, String> {
        if matches!(value, AcornValue::Try(..)) {
            return Err("postfix ? is unsupported in proofs".into());
        }
        if let AcornValue::Lambda(params, body) = value {
            return self.lambda_term(value, params, body);
        }
        if let AcornValue::Application(app) = value {
            if self.reduce_lambda_head(app) {
                if let Some(term) = self.apply_lambda(app, Self::branching_term)? {
                    return Ok(term);
                }
                let reduced = self.reduce_application(value)?;
                return self.branching_term(&reduced);
            }
            return self.apply_terms(app);
        }
        // An unsigned argument can contain a Boolean value directly.
        // False as a proposition still uses the signed true literal.
        if matches!(value, AcornValue::Bool(false)) {
            return Ok(Branching::Plain(Term::boolean_data(false)));
        }
        // Only fact lowering can introduce a fresh predicate. Proof claims
        // must resolve every name from the caller's existing symbol table.
        if matches!(self.symbols, Symbols::Facts(_))
            && matches!(
                value,
                AcornValue::Binary(..)
                    | AcornValue::Not(..)
                    | AcornValue::ForAll(..)
                    | AcornValue::Exists(..)
            )
        {
            return self.define_boolean(value).map(Branching::Plain);
        }
        let AcornValue::IfThenElse(test, yes, no) = value else {
            return self
                .symbols
                .get()
                .bound_term(value, Some(&self.stack))
                .map(Branching::Plain);
        };
        if !yes.is_type(&no.get_type()) {
            return Err("conditional branches have different types".into());
        }
        if let Some(arm) = Self::selected_arm(test, yes, no) {
            return self.branching_term(arm);
        }
        Ok(Branching::If(Box::new((
            self.guard(test)?,
            self.branching_term(yes)?,
            self.branching_term(no)?,
        ))))
    }

    /// An exhaustive match contributes one guarded consequence per case.
    /// Keep the constructor guard fixed when negating the surrounding claim.
    fn match_cases(&mut self, value: &AcornValue, negate: bool) -> Result<Cnf, String> {
        let start = self.stack.len();
        let depth = AtomId::try_from(start).map_err(|_| "too many match binders")?;
        let (scrutinee, cases) = value
            .extract_one_match(depth)
            .ok_or("match inside a higher-order function cannot be normalized yet")?;
        if cases.is_empty() {
            return Err("match must contain at least one case".into());
        }
        self.symbols.get().map.match_symbols(&cases)?;
        let mut answer = Cnf::true_value();
        for (vars, pattern, result) in cases {
            let count = AtomId::try_from(vars.len()).map_err(|_| "too many pattern variables")?;
            let inner = depth.checked_add(count).ok_or("too many match binders")?;
            let test = AcornValue::equals(scrutinee.clone().insert_stack(depth, count), pattern)
                .expand_lambdas(inner);
            let result = result.expand_lambdas(inner);
            let row = self.push_universals(&vars).and_then(|()| {
                let guard = self.term_cnf(&test, true)?;
                Ok::<_, String>(guard.or(self.term_cnf(&result, negate)?))
            });
            self.restore_scope(start);
            answer = answer.and(row?);
        }
        Ok(answer)
    }

    fn restore_scope(&mut self, start: usize) {
        self.stack.truncate(start);
        while self.universals.last().is_some_and(|i| *i >= start) {
            self.universals.pop();
        }
    }

    fn quantified(
        &mut self,
        types: &[AcornType],
        body: &AcornValue,
        universal: bool,
        negate: bool,
    ) -> Result<Cnf, String> {
        let start = self.stack.len();
        // A concrete side of x = t already supplies the existential witness.
        // Never drop an empty-domain obligation using x = x or t(x).
        if !universal && types.len() == 1 {
            use crate::acorn_value::BinaryOp;
            // A negated universal disequality is the same existential
            // equality. Use its closed operand without reserving a name.
            let equality = if negate {
                BinaryOp::NotEquals
            } else {
                BinaryOp::Equals
            };
            if let AcornValue::Binary(op, a, b) = body {
                if *op == equality {
                    for (bound, example) in [(a, b), (b, a)] {
                        if matches!(bound.as_ref(),AcornValue::Variable(i,ty) if usize::from(*i)==start && ty==&types[0])
                            && example.is_term()
                            && example.is_type(&types[0])
                            && example.validate().is_ok()
                            && self.symbols.get().bound_term(example, Some(&[])).is_ok()
                        {
                            return Ok(Cnf::true_value());
                        }
                    }
                }
            }
        }
        let first = self.external_width + self.declared.len();
        // A universal is still useful as a pattern for a concrete term.
        // Discard only rows that would assume an unsupported domain has a
        // value. Never weaken a user-supplied proof claim.
        let mut guards = Vec::new();
        if universal && matches!(self.symbols, Symbols::Facts(_)) {
            for (index, ty) in types.iter().enumerate() {
                let symbols = self.symbols.get();
                if symbols.proof_scope().inhabited(ty)
                    || self
                        .stack
                        .iter()
                        .any(|term| symbols.map.try_get_type(term.get_term_type()) == Some(ty))
                {
                    continue;
                }
                let mut supplied = false;
                body.for_each_constant(&mut |c| supplied |= &c.instance_type == ty);
                if supplied {
                    continue;
                }
                guards.push(
                    AtomId::try_from(first + index).map_err(|_| "too many quantified variables")?,
                );
            }
        }
        let pushed = if universal {
            self.push_universals(types)
        } else {
            self.push_witnesses(types)
        };
        let result = pushed.and_then(|()| self.term_cnf(body, negate));
        self.restore_scope(start);
        let mut clauses = result?;
        for id in guards {
            clauses.retain_binder(id);
        }
        Ok(clauses)
    }

    fn comparison_operand(&mut self, value: &AcornValue) -> Result<ExtendedTerm, String> {
        match self
            .symbols
            .get()
            .try_plain_term(value, Some(&self.stack))?
        {
            Some(term) => Ok(Branching::Plain(term)),
            None => self.branching_term(value),
        }
    }

    fn comparison(
        &mut self,
        left: &AcornValue,
        right: &AcornValue,
        different: bool,
    ) -> Result<Cnf, String> {
        let n = self.symbols.get();
        let boolean = left.is_bool_type();
        if boolean != right.is_bool_type() {
            return Err("expected terms of the same type in a comparison".into());
        }
        if !boolean {
            if matches!(self.symbols, Symbols::Facts(_)) {
                if let AcornType::Function(signature) = left.get_type() {
                    return self.compare_functions(left, right, &signature, different);
                }
            }
            let a = self.comparison_operand(left)?;
            let b = self.comparison_operand(right)?;
            return Ok(a.compare(b, !different));
        }
        if let Some(a) = n.try_comparison_term(left, Some(&self.stack))? {
            if let Some(b) = n.try_comparison_term(right, Some(&self.stack))? {
                return Ok(Cnf::from_literal(a.compare(b, different)));
            }
        }

        // Compare left with the complement of right for disequality.
        // Lower the two directions separately so quantified occurrences
        // never inherit the opposite polarity's witnesses.
        let next = self.declared.len();
        let witnesses = self.symbols.get().map.synthetic_types().len();
        let left_negative = self.term_cnf(left, true)?;
        let right_match = self.term_cnf(right, different)?;
        // An application can expose a single predicate in just one polarity.
        // Keep separate scopes for quantified occurrences in each direction.
        let left_positive = self.term_cnf(left, false)?;
        let right_mismatch = self.term_cnf(right, !different)?;
        if self.declared.len() == next
            && self.symbols.get().map.synthetic_types().len() == witnesses
        {
            if let (Some((a, x)), Some((b, y))) = (
                left_negative.match_negated(&left_positive),
                right_match.match_negated(&right_mismatch),
            ) {
                return Ok(Cnf::from_literal(Literal::new(
                    x != y,
                    a.clone(),
                    b.clone(),
                )));
            }
        }
        let forward = left_negative.or(right_match);
        Ok(forward.and(left_positive.or(right_mismatch)))
    }

    fn push_universals(&mut self, types: &[AcornType]) -> Result<(), String> {
        for ty in types {
            let id = AtomId::try_from(self.external_width + self.declared.len())
                .map_err(|_| "too many bound variables")?;
            let ty = self.symbols.get().map.get_closed_type(ty)?;
            self.declared.push_var_type(ty)?;
            self.universals.push(self.stack.len());
            self.stack.push(Term::atom(ty, Atom::Variable(id)));
        }

        Ok(())
    }

    fn push_witnesses(&mut self, types: &[AcornType]) -> Result<(), String> {
        let terms = self.make_witnesses(types)?;
        self.stack.extend(terms);
        Ok(())
    }

    /// Allocate one witness with exactly the dependencies of the current scope.
    fn make_witness(&mut self, ty: &AcornType) -> Result<Term, String> {
        let (args, params) = self.witness_inputs();
        self.witness_term(ty, &args, &params)
    }

    /// Construct a whole group against the same outer scope.
    fn make_witnesses(&mut self, types: &[AcornType]) -> Result<Vec<Term>, String> {
        if let [ty] = types {
            return self.make_witness(ty).map(|term| vec![term]);
        }
        let (args, params) = self.witness_inputs();
        types
            .iter()
            .map(|ty| self.witness_term(ty, &args, &params))
            .collect()
    }
    fn witness_inputs(&self) -> (Vec<Term>, Vec<AcornType>) {
        let args: Vec<_> = self
            .external_vars
            .iter()
            .cloned()
            .chain(self.universals.iter().map(|&i| self.stack[i].clone()))
            .collect();
        let params: Vec<_> = args
            .iter()
            .map(|arg| self.symbols.get().map.get_type(arg.get_term_type()).clone())
            .collect();
        (args, params)
    }
    fn witness_term(
        &mut self,
        ty: &AcornType,
        args: &[Term],
        params: &[AcornType],
    ) -> Result<Term, String> {
        let signature = AcornType::functional(params.to_vec(), ty.clone());
        let atom = self.symbols.declare(signature.clone())?;
        let head = self.symbols.get().map.get_closed_type(&signature)?;
        let result = self.symbols.get().map.get_closed_type(ty)?;
        Ok(Term::new(
            result,
            head,
            Atom::Symbol(crate::atom::Symbol::Synthetic(atom)),
            args.to_vec(),
        ))
    }
}

#[cfg(test)]
#[test]
fn failed_quantifiers_restore_the_binding_stack() {
    let n = KernelContext::new();
    let mut cv = Clausifier::proof(&n);
    let invalid = AcornValue::Variable(1, AcornType::Bool);
    assert!(cv
        .quantified(&[AcornType::Bool], &invalid, true, false)
        .is_err());
    assert!(cv.stack.is_empty());
    assert!(cv.universals.is_empty());
}

#[cfg(test)]
#[test]
fn independent_term_conditions_cover_all_pairs() {
    let branch = |test, x, y| {
        Branching::If(Box::new((
            Guard::Literal(Literal::parse(test)),
            Branching::Plain(Term::parse(x)),
            Branching::Plain(Term::parse(y)),
        )))
    };
    let rows: Vec<_> = branch("c1", "c2", "c3")
        .compare(branch("c4", "c5", "c6"), false)
        .into_iter()
        .collect();
    assert_eq!(rows.len(), 4);
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row.len(), 3);
        assert_eq!(row[0], Literal::from_signed_term(Term::parse("c1"), i >= 2));
        assert_eq!(
            row[1],
            Literal::from_signed_term(Term::parse("c4"), i % 2 == 1)
        );
        assert_eq!(
            row[2],
            Literal::new(
                false,
                Term::parse(if i >= 2 { "c3" } else { "c2" }),
                Term::parse(if i % 2 == 1 { "c6" } else { "c5" })
            )
        );
    }
}

#[cfg(test)]
#[test]
fn lambda_in_a_term_position_preserves_the_outer_binding() {
    let n = KernelContext::new();
    let b = AcornType::Bool;
    let v = |i| AcornValue::Variable(i, b.clone());
    let body = AcornValue::IfThenElse(
        Box::new(v(1)),
        Box::new(v(0)),
        Box::new(AcornValue::Bool(true)),
    );
    let apply = AcornValue::apply(AcornValue::lambda(vec![b.clone()], body), vec![v(0)]);

    let x = Term::atom(Term::new_true().get_term_type(), Atom::Variable(0));
    let mut c = Clausifier::proof(&n);
    let term = c
        .term_with_bindings(&apply, std::slice::from_ref(&x))
        .unwrap();
    let Branching::If(branch) = term else {
        panic!("lost conditional")
    };
    assert_eq!(
        *branch,
        (
            Guard::Literal(Literal::positive(x.clone())),
            Branching::Plain(x),
            Branching::Plain(Term::new_true())
        )
    );
}

#[cfg(test)]
#[test]
fn curried_application_reduces_before_term_assembly() {
    let n = KernelContext::new();
    let b = AcornType::Bool;
    let first = AcornValue::lambda(
        vec![b.clone(), b.clone()],
        AcornValue::Variable(0, b.clone()),
    );
    let pick = AcornValue::apply(first, vec![AcornValue::Variable(0, b)]);
    let app = AcornValue::apply(pick, vec![AcornValue::Bool(true)]);
    let x = Term::atom(Term::new_true().get_term_type(), Atom::Variable(2));
    let term = Clausifier::proof(&n)
        .term_with_bindings(&app, std::slice::from_ref(&x))
        .unwrap();
    assert_eq!(term, Branching::Plain(x));
}

#[cfg(test)]
#[test]
fn witness_dependencies_exclude_an_alias_of_a_universal() {
    let mut n = KernelContext::new();
    let mut c = Clausifier::new(&mut n);
    c.push_universals(&[AcornType::Bool]).unwrap();
    c.stack.push(c.stack[0].clone());
    c.push_witnesses(&[AcornType::Bool]).unwrap();
    assert_eq!(c.stack[2].args(), &c.stack[..1]);
    c.restore_scope(1);
    assert_eq!(c.universals, [0]);
    c.restore_scope(0);
    assert!(c.universals.is_empty());
}

#[cfg(test)]
#[test]
fn witness_group_does_not_extend_its_own_scope() {
    let mut n = KernelContext::new();
    let mut c = Clausifier::new(&mut n);
    c.push_universals(&[AcornType::Bool]).unwrap();
    let w = c
        .make_witnesses(&[AcornType::Bool, AcornType::Bool])
        .unwrap();
    assert_eq!(c.stack.len(), 1);
    assert_ne!(w[0].head(), w[1].head());
    for t in w {
        assert_eq!(t.args(), c.stack);
    }
}

#[cfg(test)]
#[test]
fn lambda_aliases_leave_scope_even_on_failure() {
    let n = KernelContext::new();
    let mut c = Clausifier::proof(&n);
    let b = AcornType::Bool;
    let app = AcornValue::apply(
        AcornValue::lambda(vec![b.clone()], AcornValue::Variable(1, b)),
        vec![AcornValue::Bool(true)],
    );
    assert!(c.branching_term(&app).is_err());
    assert!(c.stack.is_empty() && c.universals.is_empty());
}

#[cfg(test)]
#[test]
fn a_signed_lambda_result_cannot_be_used_as_an_unsigned_argument() {
    let n = KernelContext::new();
    let b = AcornType::Bool;
    let lambda = |x| AcornValue::lambda(vec![b.clone()], x);
    let inner = AcornValue::apply(
        lambda(AcornValue::Not(Box::new(AcornValue::Variable(
            0,
            b.clone(),
        )))),
        vec![AcornValue::Bool(true)],
    );
    let mut c = Clausifier::proof(&n);
    assert_eq!(c.cnf(&inner).unwrap(), Cnf::false_value());
    assert_eq!(c.term_cnf(&inner, true).unwrap(), Cnf::true_value());
    assert!(c.branching_term(&inner).is_err());
    assert!(c.stack.is_empty());
}

#[cfg(test)]
#[test]
fn lambda_parameters_are_bound_simultaneously() {
    let n = KernelContext::new();
    let b = AcornType::Bool;
    let v = |i| AcornValue::Variable(i, b.clone());
    let body = AcornValue::IfThenElse(Box::new(v(2)), Box::new(v(3)), Box::new(v(2)));
    let app = AcornValue::apply(
        AcornValue::lambda(vec![b.clone(), b.clone()], body),
        vec![v(1), v(0)],
    );
    let x = |i| Term::atom(Term::new_true().get_term_type(), Atom::Variable(i));
    let mut c = Clausifier::proof(&n);
    let args = [x(4), x(3)];
    let tree = c.term_with_bindings(&app, &args).unwrap();
    assert_eq!(
        tree,
        Branching::If(Box::new((
            Guard::Literal(Literal::positive(x(3))),
            Branching::Plain(x(4)),
            Branching::Plain(x(3))
        )))
    );
    assert_eq!(c.stack, args);
    assert_eq!(c.external_vars, args);
    assert!(c.universals.is_empty());
}

#[cfg(test)]
#[test]
fn compare_only_reachable_pairs_for_a_shared_literal_guard() {
    let test = Literal::parse("c0");
    let pair = |x, y| {
        Branching::If(Box::new((
            Guard::Literal(test.clone()),
            Branching::Plain(Term::parse(x)),
            Branching::Plain(Term::parse(y)),
        )))
    };
    for sign in [false, true] {
        let result = pair("c1", "c2").compare(pair("c3", "c4"), sign);
        let lit = |x, y| Literal::new(sign, Term::parse(x), Term::parse(y));
        assert_eq!(
            result,
            Cnf::literal_if(test.clone(), lit("c1", "c3"), lit("c2", "c4"))
        );
    }
}

#[cfg(test)]
#[test]
fn predicate_comparison_matches_explicit_expansion() {
    let b = AcornType::Bool;
    for arity in 1..=3 {
        let signature = AcornType::functional(vec![b.clone(); arity], b.clone());
        let fun = |s: &str| AcornValue::constant(ModuleId(2), s.into(), vec![], signature.clone());
        for different in [false, true] {
            let value = if different {
                AcornValue::not_equals(fun("f"), fun("g"))
            } else {
                AcornValue::equals(fun("f"), fun("g"))
            };
            let expanded = value.replace_function_equality(0);
            let mut direct = KernelContext::new();
            let mut reference = KernelContext::new();
            let actual = direct
                .lower_proposition_to_clauses(&value, false.into())
                .unwrap();
            let expected = reference
                .lower_proposition_to_clauses(&expanded, false.into())
                .unwrap();
            if different {
                assert!(direct.map.synthetic_types().is_empty());
                assert_eq!(reference.map.synthetic_types().len(), arity);
                assert_eq!(actual.len(), 1);
                assert_eq!(actual[0].len(), 1);
                let lit = &actual[0].literals[0];
                assert!(!lit.positive && lit.left.is_atomic() && lit.right.is_atomic());
                assert_eq!(direct.map.get_type(lit.left.get_term_type()), &signature);
                continue;
            }
            assert_eq!(actual, expected);
            assert_eq!(
                direct.map.synthetic_types(),
                reference.map.synthetic_types()
            );
            assert_eq!(
                direct.map.synthetic_types().len(),
                if different { arity } else { 0 }
            );
        }
    }
}

#[cfg(test)]
#[test]
fn invalid_application_shapes_return_errors_before_lowering() {
    let n = KernelContext::new();
    let mut c = Clausifier::proof(&n);
    let truth = AcornValue::Bool(true);
    let ty = AcornType::functional(vec![AcornType::Bool], AcornType::Bool);
    let head = AcornValue::Variable(0, ty);
    let app = |f, args| FunctionApplication {
        function: Box::new(f),
        args,
    };
    assert!(c
        .apply_terms(&app(truth.clone(), vec![truth.clone()]))
        .is_err());
    assert!(c.apply_terms(&app(head.clone(), vec![])).is_err());
    assert!(c
        .apply_terms(&app(head, vec![truth.clone(), truth]))
        .is_err());
}

#[cfg(test)]
#[test]
fn predicate_inequality_and_negated_equality_stay_direct() {
    let b = AcornType::Bool;
    let ty = AcornType::functional(vec![b.clone(), b.clone()], b);
    let f = |name: &str| AcornValue::constant(ModuleId(2), name.into(), vec![], ty.clone());
    let neq = AcornValue::not_equals(f("f"), f("g"));
    let negated = AcornValue::Not(Box::new(AcornValue::equals(f("f"), f("g"))));
    let mut a = KernelContext::new();
    let mut b = KernelContext::new();
    let direct = a.normalize_value(&neq, false).unwrap();
    assert_eq!(direct, b.normalize_value(&negated, false).unwrap());
    assert_eq!(a.map.synthetic_types(), b.map.synthetic_types());
    assert!(a.map.synthetic_types().is_empty());
    let [clause] = direct.as_slice() else {
        panic!()
    };
    let [lit] = clause.literals.as_slice() else {
        panic!()
    };
    assert!(!lit.positive && lit.left.args().is_empty() && lit.right.args().is_empty());
}

#[cfg(test)]
#[test]
fn external_arguments_contribute_distinct_typed_variable_heads() {
    let mut n = KernelContext::new();
    let b = AcornType::Bool;
    let ty = n
        .map
        .add_type(&AcornType::functional(vec![b.clone()], b.clone()));
    let id = Term::new_true().get_term_type();
    let x = Term::atom(id, Atom::Variable(1));
    let f = Term::atom(ty, Atom::Variable(3));
    let app = Term::new(id, ty, f.head(), vec![x.clone()]);
    let mut c = Clausifier::new(&mut n);
    c.term_with_bindings(&AcornValue::Bool(true), &[app, x.clone()])
        .unwrap();
    assert_eq!(c.external_width + c.declared.len(), 4);
    let w = c.make_witnesses(&[b]).unwrap();
    assert_eq!(w[0].args(), vec![f, x]);
}

#[cfg(test)]
#[test]
fn predicate_comparisons_keep_forwarded_disequality_direct() {
    let b = AcornType::Bool;
    let ty = AcornType::functional(vec![b.clone()], b.clone());
    let pred = |s: &str| AcornValue::constant(ModuleId(2), s.into(), vec![], ty.clone());
    let body = AcornValue::apply(pred("f"), vec![AcornValue::Variable(0, b.clone())]);
    for negated in [false, true] {
        let result = if negated {
            AcornValue::Not(Box::new(body.clone()))
        } else {
            body.clone()
        };
        let lam = AcornValue::lambda(vec![b.clone()], result);
        for different in [false, true] {
            let value = if different {
                AcornValue::not_equals(lam.clone(), pred("g"))
            } else {
                AcornValue::equals(lam.clone(), pred("g"))
            };
            let mut n = KernelContext::new();
            let clauses = n.normalize_value(&value, false).unwrap();
            let [clause] = clauses.as_slice() else {
                panic!("{clauses:?}")
            };
            let [lit] = clause.literals.as_slice() else {
                panic!("{clause:?}")
            };
            assert_eq!(lit.positive, negated == different);
            if different && !negated {
                // A forwarded disequality compares the functions themselves.
                let direct = AcornValue::not_equals(pred("f"), pred("g"));
                let mut reference = KernelContext::new();
                assert_eq!(clauses, reference.normalize_value(&direct, false).unwrap());
                assert!(lit.left.args().is_empty() && lit.right.args().is_empty());
                assert!(n.map.synthetic_types().is_empty());
                continue;
            }
            assert_eq!(lit.left.args(), lit.right.args());
            assert_eq!(lit.left.args().len(), 1);
            assert_eq!(lit.left.args()[0].head().is_variable(), !different);
            assert_eq!(n.map.synthetic_types().len(), usize::from(different));
        }
    }
}

#[cfg(test)]
#[test]
fn generated_witness_retains_nonconsecutive_outer_variables() {
    let mut n = KernelContext::new();
    let b = AcornType::Bool;
    let mut c = Clausifier::new(&mut n);
    c.push_universals(std::slice::from_ref(&b)).unwrap();
    c.push_universals(std::slice::from_ref(&b)).unwrap();
    c.restore_scope(1);
    c.push_universals(std::slice::from_ref(&b)).unwrap();
    let term = c.make_witness(&b).unwrap();
    assert_eq!(term.args(), c.stack);
    assert_eq!(term.args()[1].head(), Atom::Variable(2));
    assert_eq!(
        c.symbols.get().get_synthetic_type(0),
        Some(&AcornType::functional(vec![b.clone(), b.clone()], b))
    );
}

// Collect candidate substitutions only. Equality after substitution
// is the authority, so unsupported shapes simply miss this optimization.
fn infer_captures(pattern: &AcornValue, value: &AcornValue, slots: &mut [Option<AcornValue>]) {
    use AcornValue::*;
    match (pattern, value) {
        (Variable(i, ty), Constant(c))
            if c.instance_type == *ty && !c.global_name().is_internal() =>
        {
            if let Some(slot) = slots.get_mut(usize::from(*i)) {
                slot.get_or_insert_with(|| value.clone());
            }
        }
        (Lambda(_, x), Lambda(_, y)) => infer_captures(x, y, slots),
        (Application(x), Application(y)) => {
            infer_captures(&x.function, &y.function, slots);
            for (a, b) in x.args.iter().zip(&y.args) {
                infer_captures(a, b, slots);
            }
        }
        _ => {}
    }
}

fn visit_variables(value: &mut AcornValue, f: &mut impl FnMut(&mut AtomId)) {
    use AcornValue::*;
    match value {
        Variable(i, _) => f(i),
        Constant(_) | Bool(_) => {}
        Application(app) => {
            visit_variables(&mut app.function, f);
            for arg in &mut app.args {
                visit_variables(arg, f);
            }
        }
        Lambda(_, body) | ForAll(_, body) | Exists(_, body) | Not(body) | Try(body, _) => {
            visit_variables(body, f)
        }
        Binary(_, a, b) => {
            visit_variables(a, f);
            visit_variables(b, f);
        }
        IfThenElse(test, a, b) => {
            visit_variables(test, f);
            visit_variables(a, f);
            visit_variables(b, f);
        }
        Match(input, cases) => {
            visit_variables(input, f);
            for (_, pat, arm) in cases {
                visit_variables(pat, f);
                visit_variables(arm, f);
            }
        }
    }
}

#[test]
fn fact_and_claim_terms_agree_on_negative_implication() {
    let x = AcornValue::Bool(true);
    let y = AcornValue::Bool(false);
    let formula = AcornValue::Not(Box::new(AcornValue::implies(x, y)));
    let mut kernel = KernelContext::new();
    let fact = kernel.normalize_value(&formula, false).unwrap();
    assert_eq!(fact, kernel.proof_condition(&formula).unwrap());
    assert!(fact.is_empty());
}

#[test]
fn shallow_clauses_match_signed_lowering_and_fall_back_before_binding() {
    let mut k = KernelContext::new();
    let a = AcornValue::constant(
        crate::module::ModuleId(2),
        "a".into(),
        vec![],
        AcornType::Bool,
    );
    k.register_value(&a, crate::symbol_table::NewConstantType::Local)
        .unwrap();
    let v = AcornValue::or(a.clone(), AcornValue::or(a.clone().negate(), a.clone()));
    let mut c = Clausifier::new(&mut k);
    assert_eq!(
        c.try_inline_literal_body(&v).unwrap().unwrap(),
        c.term_cnf(&v, false).unwrap()
    );
    let quantified = AcornValue::exists(
        vec![AcornType::Bool],
        AcornValue::Variable(0, AcornType::Bool),
    );
    assert!(c
        .try_inline_literal_body(&AcornValue::or(a, quantified))
        .unwrap()
        .is_none());
    assert!(c.stack.is_empty());
    assert!(k.map.synthetic_types().is_empty());
}

#[test]
fn signed_logical_arguments_preserve_bystanders() {
    use AcornValue as V;
    let mut k = KernelContext::new();
    let atom = |name: &str| {
        V::constant(
            crate::module::ModuleId(2),
            name.into(),
            vec![],
            AcornType::Bool,
        )
    };
    let (a, b, c) = (atom("a"), atom("b"), atom("c"));
    let pair = V::and(a.clone(), b.clone());
    let positive = V::or(c.clone(), pair.clone());
    k.register_value(&positive, crate::symbol_table::NewConstantType::Local)
        .unwrap();
    let mut reader = Clausifier::proof(&k);
    let rows = reader
        .cnf(&positive)
        .unwrap()
        .into_iter()
        .collect::<Vec<_>>();
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0][0], rows[1][0]);
    assert_ne!(rows[0][1], rows[1][1]);
    let negative = V::or(c, pair.negate());
    let neg = reader
        .cnf(&negative)
        .unwrap()
        .into_iter()
        .collect::<Vec<_>>();
    assert_eq!(
        neg,
        vec![vec![
            rows[0][0].clone(),
            rows[0][1].negate(),
            rows[1][1].negate()
        ]]
    );
    assert_eq!(k.witness_counts(), (0, 0));
}

#[test]
fn project_asserted_conjunctions_but_keep_both_directions_of_nested_definitions() {
    let mut k = KernelContext::new();
    let flag = |name: &str| {
        AcornValue::constant(
            crate::module::ModuleId(2),
            name.into(),
            vec![],
            AcornType::Bool,
        )
    };
    let value = AcornValue::and(flag("p"), flag("q"));
    k.register_value(&value, crate::symbol_table::NewConstantType::Local)
        .unwrap();
    let mut c = Clausifier::new(&mut k);
    let projections = c.fact_clauses(&value).unwrap();
    assert_eq!(projections, c.clauses(&value).unwrap());
    assert_eq!(projections.len(), 2);
    assert!(projections.iter().all(|clause| !clause.has_synthetic()));
    assert!(c.definitions.is_empty());
    let nested = AcornValue::or(value, flag("p"));
    let rows = c.fact_clauses(&nested).unwrap();
    assert_eq!(rows.len(), 4);
    assert!(rows.iter().all(Clause::has_synthetic));
    assert!(c.definitions.is_empty());
}

#[test]
fn function_disagreement_supplies_one_scoped_input() {
    let signature = AcornType::functional(vec![AcornType::Bool], AcornType::Bool);
    let f = |name: &str| {
        AcornValue::constant(
            crate::module::ModuleId(2),
            name.into(),
            vec![],
            signature.clone(),
        )
    };
    let neq = AcornValue::not_equals(f("left"), f("right"));
    let expanded = neq.replace_function_equality(0);
    assert!(matches!(&expanded,AcornValue::Exists(types,_) if types==&[AcornType::Bool]));
    let mut k = KernelContext::new();
    let rows = k.normalize_value(&expanded, true).unwrap();
    assert_eq!(k.witness_counts(), (1, 1));
    assert_eq!(rows.len(), 1);
    let lit = &rows[0].literals[0];
    assert!(!lit.positive);
    assert_eq!(lit.left.args(), lit.right.args());
    assert_eq!(lit.left.args().len(), 1);
}

#[test]
fn function_parameters_can_be_instantiated_by_computed_sequences() {
    let signature = AcornType::functional(vec![AcornType::Bool], AcornType::Bool);
    let variable = |i| AcornValue::Variable(i, signature.clone());
    let fact = AcornValue::forall(
        vec![signature.clone(); 2],
        AcornValue::not_equals(variable(0), variable(1)),
    );
    let mut k = KernelContext::new();
    let rows = k.normalize_value(&fact, false).unwrap();
    assert_eq!(rows.len(), 1);
    let [lit] = rows[0].literals.as_slice() else {
        panic!()
    };
    assert!(!lit.positive);
    assert_eq!(lit.left.args(), lit.right.args());
    let [input] = lit.left.args() else { panic!() };
    assert!(input.has_synthetic());
    assert_eq!(input.args().len(), 2);
}

#[test]
fn mixed_function_comparisons_use_one_point_in_either_order() {
    let b = AcornType::Bool;
    let named = |name: &str, args| {
        AcornValue::constant(
            crate::module::ModuleId(2),
            name.into(),
            vec![],
            AcornType::functional(args, b.clone()),
        )
    };
    let f = named("f", vec![b.clone()]);
    let partial = AcornValue::apply(
        named("g", vec![b.clone(), b.clone()]),
        vec![AcornValue::Bool(true)],
    );
    for (left, right) in [(f.clone(), partial.clone()), (partial, f)] {
        let mut k = KernelContext::new();
        let input = AcornValue::not_equals(left, right);
        let rows = k.normalize_value(&input, false).unwrap();
        assert_eq!(k.witness_counts(), (1, 1));
        assert_eq!(rows.len(), 1);
        let [lit] = rows[0].literals.as_slice() else {
            panic!()
        };
        assert!(!lit.positive);
        let a = lit.left.args().last().unwrap();
        let b = lit.right.args().last().unwrap();
        assert_eq!(a, b);
        assert!(a.has_synthetic());
    }
}

#[test]
fn a_leading_universal_still_supplies_a_clause_variable() {
    let value = AcornValue::forall(
        vec![AcornType::Bool],
        AcornValue::Variable(0, AcornType::Bool),
    );
    let mut kernel = KernelContext::new();
    let rows = Clausifier::new(&mut kernel).fact_clauses(&value).unwrap();
    assert_eq!(rows.len(), 1);
    assert!(rows[0].has_any_variable());
    assert!(!rows[0].has_synthetic());
}

#[test]
fn only_facts_may_define_a_closed_universal_in_a_branch() {
    let value = AcornValue::forall(
        vec![AcornType::Bool],
        AcornValue::Variable(0, AcornType::Bool),
    );
    let mut kernel = KernelContext::new();
    let mut c = Clausifier::new(&mut kernel);
    let row = c.branch_cnf(&value, false).unwrap().into_clauses();
    assert!(row[0].has_synthetic());
    assert!(!c.definitions.is_empty());
    let mut proof = Clausifier::proof(&kernel);
    assert!(proof.branch_cnf(&value, false).unwrap().into_clauses()[0].has_any_variable());
}

#[test]
fn a_closed_universal_branch_retains_the_bound_argument() {
    let ty = AcornType::functional(vec![AcornType::Bool], AcornType::Bool);
    let pred = AcornValue::constant(ModuleId(2), "p".into(), vec![], ty);
    let body = AcornValue::apply(pred, vec![AcornValue::Variable(0, AcornType::Bool)]);
    let all = AcornValue::forall(vec![AcornType::Bool], body);
    let gate = AcornValue::constant(ModuleId(2), "gate".into(), vec![], AcornType::Bool);
    let conditional = AcornValue::implies(gate, all);
    let mut kernel = KernelContext::new();
    kernel
        .register_value(&conditional, crate::symbol_table::NewConstantType::Local)
        .unwrap();
    let rows = Clausifier::new(&mut kernel)
        .fact_clauses(&conditional)
        .unwrap();
    let main = rows.last().unwrap();
    assert_eq!(main.literals.len(), 2);
    assert!(main.has_synthetic());
    assert!(!main.has_any_variable());
    assert!(rows.iter().any(Clause::has_any_variable));
}

#[test]
fn mixed_universal_clauses_keep_the_guard_on_the_conclusion() {
    use AcornType::Bool;
    let guard = AcornValue::constant(ModuleId(2), "guard".into(), vec![], Bool);
    let all = AcornValue::forall(vec![Bool], AcornValue::Variable(0, Bool));
    let mixed = AcornValue::or(guard, all);
    let mut k = KernelContext::new();
    k.register_value(&mixed, crate::symbol_table::NewConstantType::Local)
        .unwrap();
    let rows = Clausifier::new(&mut k).fact_clauses(&mixed).unwrap();
    let conclusion = rows.last().unwrap();
    assert_eq!(conclusion.literals.len(), 2);
    assert!(!conclusion.has_any_variable());
    {
        assert_eq!(rows.len(), 3);
        assert!(rows[..2].iter().any(Clause::has_any_variable));
        assert!(rows[..2].iter().all(Clause::has_synthetic));
    }
}

#[test]
fn a_closed_singleton_round_trips_without_opening_the_clause() {
    use crate::elaborator::to_term::{literal_value, quote, to_term};
    let all = AcornValue::forall(
        vec![AcornType::Bool],
        AcornValue::Variable(0, AcornType::Bool),
    );
    let marker = literal_value(all.clone());
    let quoted = quote(&to_term(&marker).unwrap()).unwrap();
    let mut k = KernelContext::new();
    let bare = Clausifier::new(&mut k).fact_clauses(&all).unwrap();
    assert!(bare[0].has_any_variable());
    let closed = Clausifier::new(&mut k).fact_clauses(&quoted).unwrap();
    let conclusion = closed.last().unwrap();
    assert!(!conclusion.has_any_variable());
    assert!(conclusion.has_synthetic());
}

#[test]
fn a_closed_inner_literal_preserves_the_outer_parameter_on_round_trip() {
    use crate::elaborator::to_term::{literal_value, quote, to_term};
    use AcornType::Bool;
    let pred = AcornValue::constant(
        ModuleId(2),
        "p".into(),
        vec![],
        AcornType::functional(vec![Bool, Bool], Bool),
    );
    let args = vec![AcornValue::Variable(0, Bool), AcornValue::Variable(1, Bool)];
    let inner = AcornValue::forall(vec![Bool], AcornValue::apply(pred, args));
    let outer = AcornValue::forall(vec![Bool], literal_value(inner));
    let quoted = quote(&to_term(&outer).unwrap()).unwrap();
    let mut k = KernelContext::new();
    k.register_value(&quoted, crate::symbol_table::NewConstantType::Local)
        .unwrap();
    let rows = Clausifier::new(&mut k).fact_clauses(&quoted).unwrap();
    let result = rows.last().unwrap();
    assert!(result.has_synthetic());
    assert_eq!(result.get_local_context().unwrap().len(), 1);
    assert!(rows
        .iter()
        .any(|row| row.get_local_context().unwrap().len() == 2));
}

#[test]
fn a_quantified_induction_conclusion_does_not_capture_the_outer_predicate() {
    use AcornType::Bool;
    let ty = AcornType::functional(vec![Bool], Bool);
    let pred = AcornValue::Variable(0, ty.clone());
    let at = |arg| AcornValue::apply(pred.clone(), vec![arg]);
    let all = AcornValue::forall(vec![Bool], at(AcornValue::Variable(1, Bool)));
    let value = AcornValue::forall(
        vec![ty],
        AcornValue::implies(at(AcornValue::Bool(true)), all),
    );
    let mut k = KernelContext::new();
    k.register_value(&value, crate::symbol_table::NewConstantType::Local)
        .unwrap();
    let rows = Clausifier::new(&mut k).fact_clauses(&value).unwrap();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].literals.len(), 2);
    assert!(!rows[0].has_synthetic());
    assert_eq!(rows[0].get_local_context().unwrap().len(), 2);
}
