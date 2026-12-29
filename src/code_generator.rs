// Modified for Venticorn.
//! Reconstruct source expressions from checked types and values.
use crate::acorn_type::{AcornType, Datatype, PotentialType, Typeclass};
use crate::acorn_value::{AcornValue, ConstantInstance};
use crate::binding_map::{BindingMap, ModuleSpelling};

use crate::expression::{Declaration, Expression};
use crate::names::{GlobalName, LocalName};

use crate::token::TokenType;

/// Track claims across the direct proof and its counterexample branch.
/// Declarations are emitted separately as each new witness receives a name.
#[derive(Default)]
pub(crate) struct EmittedClaims(std::collections::HashSet<String>);
impl EmittedClaims {
    pub(crate) fn append(&mut self, lines: &mut Vec<String>, code: String) {
        // These spellings also introduce statements. Parentheses force
        // the certificate reader to parse the entire line as a claim.
        let code = if ["forall(", "if ", "if("]
            .iter()
            .any(|s| code.trim_start().starts_with(s))
        {
            format!("({code})")
        } else {
            code
        };
        if self.0.insert(code.clone()) {
            lines.push(code);
        }
    }
}

/// Render one sequence of ground steps with a shared witness namespace
/// and a shared record of claims already printed on the current proof path.
pub(crate) struct ProofRenderer<'a> {
    generator: CodeGenerator<'a>,
    normalizer: &'a crate::kernel::kernel_context::KernelContext,
    emitted: EmittedClaims,
}
impl<'a> ProofRenderer<'a> {
    pub(crate) fn new(
        bindings: &'a BindingMap,
        normalizer: &'a crate::kernel::kernel_context::KernelContext,
    ) -> Self {
        Self {
            generator: CodeGenerator::for_certificate(bindings),
            normalizer,
            emitted: EmittedClaims::default(),
        }
    }
    pub(crate) fn witnesses(
        &mut self,
        step: &crate::proof::GroundStep,
        lines: &mut Vec<String>,
    ) -> Result<(), Error> {
        self.generator
            .clause_witnesses(&step.clause, self.normalizer, lines)
    }
    pub(crate) fn append_instance(
        &mut self,
        application: crate::kernel::certificate_step::Application<'_>,
        step: &crate::proof::GroundStep,
        lines: &mut Vec<String>,
    ) -> Result<bool, Error> {
        // Witness declarations and applications must share a single namespace.
        // A lifted lambda still needs the ordinary inlining path below.
        if step.clause.has_synthetic() {
            let ids = step.clause.find_synthetics();
            if ids
                .iter()
                .any(|id| self.normalizer.closed_lambda(*id).is_some())
            {
                return Ok(false);
            }
            self.generator
                .define_witnesses(&ids, self.normalizer, lines)?;
        }
        let value = self
            .normalizer
            .explicit_instance(
                application.premise(),
                &step.clause,
                application.substitution(),
            )
            .ok_or_else(|| Error::internal(application.substitution_error()))?;
        let code = self.generator.render_value(&value)?;
        self.emitted.append(lines, code);
        Ok(true)
    }

    fn ground_value(&self, step: &crate::proof::GroundStep, positive: bool) -> AcornValue {
        let mut value = self.normalizer.quote_clause(&step.clause);
        if step.clause.has_synthetic() {
            value = value.replace_constants(0, &|c, depth| {
                let lambda = self
                    .normalizer
                    .closed_lambda(c.global_name().synthetic_id()?)?;
                Some(lambda.clone().insert_stack(0, depth))
            });
        }
        if positive {
            value
        } else {
            value.pretty_negate()
        }
    }

    pub(crate) fn append_step(
        &mut self,
        step: &crate::proof::GroundStep,
        positive: bool,
        lines: &mut Vec<String>,
    ) -> Result<(), Error> {
        self.witnesses(step, lines)?;
        let signed = self.ground_value(step, positive);
        signed.try_for_each_conjunct(|term| {
            self.emitted
                .append(lines, self.generator.render_value(&term)?);
            Ok(())
        })
    }
}

/// Names belong to one proof, even when individual statements use different binders.
#[derive(Default)]
struct WitnessNames {
    next: u32,
    by_id: std::collections::HashMap<crate::atom::AtomId, (String, AcornType)>,
}
impl WitnessNames {
    /// Choose a fresh name in this proof. Sibling declarations are reserved
    /// together, before formatting the condition that refers to them.
    fn reserve(
        &mut self,
        bindings: &BindingMap,
        id: crate::atom::AtomId,
        ty: &AcornType,
    ) -> Result<String, Error> {
        if let Some((name, previous)) = self.by_id.get(&id) {
            return if previous == ty {
                Ok(name.clone())
            } else {
                Err(Error::synthetic(name))
            };
        }
        loop {
            let name = format!("s{}", self.next);
            self.next += 1;
            if !bindings.name_in_use(&name) && !bindings.hidden_at_goal(&name) {
                self.by_id.insert(id, (name.clone(), ty.clone()));
                return Ok(name);
            }
        }
    }
}
/// Render proof terms with the aliases and visibility of one source position.
pub struct CodeGenerator<'a> {
    bindings: &'a BindingMap,
    var_names: Vec<String>,
    next_x: u32,
    next_k: u32,
    witnesses: WitnessNames,
    explicit_members: bool,
    citation_project: Option<&'a crate::project::Project>,
}

impl<'a> CodeGenerator<'a> {
    pub fn new(bindings: &'a BindingMap) -> Self {
        Self {
            bindings,
            var_names: Vec::new(),
            next_x: 0,
            next_k: 0,
            witnesses: WitnessNames::default(),
            explicit_members: false,
            citation_project: None,
        }
    }

    // Explicit specializations in a certificate are checked again by
    // elaboration in the proof scope. Never guess a receiver spelling.
    fn for_certificate(bindings: &'a BindingMap) -> Self {
        Self {
            explicit_members: true,
            ..Self::new(bindings)
        }
    }

    /// A declaration can outlive the temporary bindings for its formals. Only
    /// hover is allowed to display those names without a proof-scope lookup.
    pub(crate) fn hover_type(&self, ty: &AcornType) -> Result<String, Error> {
        Ok(self.type_expr(ty, true)?.to_string())
    }

    pub(crate) fn hover_value(
        &self,
        value: &AcornValue,
        spelling: &str,
        show_types: bool,
    ) -> Result<String, Error> {
        let value = value.unapply();
        let label = match value {
            AcornValue::Variable(..) => spelling.to_owned(),
            AcornValue::Constant(c) => {
                let receiver = match c.params.as_slice() {
                    [ty] => self
                        .bindings
                        .concrete_member(ty, c.global_name())
                        .or_else(|| {
                            self.bindings
                                .bound_member(ty.as_typeclass_representative()?, c.global_name())
                        })
                        .map(|member| (ty, member)),
                    _ => None,
                };
                match receiver {
                    Some((ty, member)) => format!("{}.{}", self.hover_type(ty)?, member),
                    None if show_types && !c.params.is_empty() => {
                        let types = c
                            .params
                            .iter()
                            .map(|ty| self.hover_type(ty))
                            .collect::<Result<Vec<_>, _>>()?;
                        format!(
                            "{}[{}]",
                            self.name_to_expr(c.global_name())?,
                            types.join(", ")
                        )
                    }
                    None => self.name_to_expr(c.global_name())?.to_string(),
                }
            }
            _ => Self::new(self.bindings).value_to_code(value)?,
        };
        Ok(format!("{label}: {}", self.hover_type(&value.get_type())?))
    }

    /// Returns an error if this type can't be encoded. For example, it could be a type that
    /// is not obviously accessible from this scope.
    pub(crate) fn type_to_expr(&self, acorn_type: &AcornType) -> Result<Expression, Error> {
        self.type_expr(acorn_type, false)
    }

    fn type_expr(
        &self,
        acorn_type: &AcornType,
        display_formals: bool,
    ) -> Result<Expression, Error> {
        // A scoped index occupies a family argument slot, but the
        // certificate must spell it as the source value binder.
        if let AcornType::Arbitrary(param) | AcornType::Variable(param) = acorn_type {
            if let Some(name) = param.name.strip_prefix("$index.") {
                if self
                    .bindings
                    .index_binders
                    .get(name)
                    .is_some_and(|(_, slot)| slot == acorn_type)
                {
                    return Ok(Expression::generate_identifier(name));
                }
            }
        }
        if let AcornType::Index(v) = acorn_type {
            let mut inner = Self::new(self.bindings);
            inner.var_names = self.var_names.clone();
            inner.explicit_members = self.explicit_members;
            inner.citation_project = self.citation_project;
            return inner.value_to_expr(v);
        }
        if display_formals {
            if let AcornType::Variable(param) | AcornType::Arbitrary(param) = acorn_type {
                return Ok(Expression::generate_identifier(&param.name));
            }
        }
        if let Some(name) = self.bindings.typename_for_type(acorn_type) {
            return Ok(Expression::generate_identifier(name));
        }
        if let AcornType::Function(ft) = acorn_type {
            let mut args = vec![];
            for arg_type in &ft.arg_types {
                args.push(self.type_expr(arg_type, display_formals)?);
            }
            let lhs = if args.len() == 1 && !matches!(ft.arg_types[0], AcornType::Function(_)) {
                args.pop().unwrap()
            } else {
                Expression::generate_grouping(args)
            };
            let rhs = self.type_expr(&ft.return_type, display_formals)?;
            return Ok(Expression::Binary(
                Box::new(lhs),
                TokenType::RightArrow.generate(),
                Box::new(rhs),
            ));
        }

        // A generic signature may refer to the fixed version of its formal
        // inside the proof. Never substitute a same-named but different bound.
        if let AcornType::Variable(param) = acorn_type {
            if matches!(self.bindings.get_type_for_name(&param.name), Some(AcornType::Arbitrary(local)) if local == param)
            {
                return Ok(Expression::generate_identifier(&param.name));
            }
        }
        if let AcornType::Data(datatype, actuals) = acorn_type {
            let head = self
                .datatype_to_expr(datatype, actuals.len())
                .ok_or_else(|| Error::unnamed_type(acorn_type))?;
            return self.parametrize_type_expr(head, actuals, display_formals);
        }
        Err(Error::unnamed_type(acorn_type))
    }

    fn module_to_expr(&self, module: ModuleId) -> Option<Expression> {
        match self.bindings.module_spelling(module)? {
            ModuleSpelling::Local(name) => Some(Expression::generate_identifier(name)),
            ModuleSpelling::Library(path) => Some(Expression::library_module(path)),
        }
    }

    fn datatype_to_expr(&self, datatype: &Datatype, arity: usize) -> Option<Expression> {
        if let Some((alias, expected)) = self.bindings.datatype_alias(datatype) {
            if arity != expected {
                return None;
            }
            return Some(Expression::generate_identifier(alias));
        }
        if datatype.module_id == self.bindings.module_id()
            && self.bindings.has_type_name(&datatype.name)
        {
            return Some(Expression::generate_identifier(&datatype.name));
        }
        Some(
            self.module_to_expr(datatype.module_id)?
                .add_dot_str(&datatype.name),
        )
    }

    fn parametrize_type_expr(
        &self,
        head: Expression,
        actuals: &[AcornType],
        display_formals: bool,
    ) -> Result<Expression, Error> {
        if actuals.is_empty() {
            return Ok(head);
        }
        let arguments = actuals
            .iter()
            .map(|t| self.type_expr(t, display_formals))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Expression::Apply(
            Box::new(head),
            Box::new(Expression::generate_type_arguments(arguments)),
        ))
    }

    /// Find an unused generated variable or witness name across every namespace.
    fn next_indexed_var(&mut self, use_x: bool) -> String {
        let (prefix, index) = if use_x {
            ('x', &mut self.next_x)
        } else {
            ('k', &mut self.next_k)
        };
        loop {
            let name = format!("{prefix}{index}");
            *index += 1;
            if !self.bindings.name_in_use(&name) && !self.bindings.hidden_at_goal(&name) {
                return name;
            }
        }
    }

    fn reserve_witness(
        &mut self,
        id: crate::atom::AtomId,
        ty: &AcornType,
    ) -> Result<String, Error> {
        self.witnesses.reserve(self.bindings, id, ty)
    }

    fn declare_group(
        &mut self,
        group: &crate::elaborator::witness::WitnessGroup,
    ) -> Result<String, Error> {
        let mut declarations = Vec::with_capacity(group.ids().len());
        for (id, ty) in group.declarations() {
            let name = self.reserve_witness(id, ty)?;
            declarations.push(format!("{name}: {}", self.type_to_expr(ty)?));
        }
        match declarations.len() {
            0 => Err(Error::Synthetic("empty witness group".into())),
            1 => Ok(declarations.pop().unwrap()),
            _ => Ok(format!("({})", declarations.join(", "))),
        }
    }

    /// Discover the whole dependency chain before mutating the namespace.
    /// Group ids increase strictly along edges, so a postorder walk emits
    /// prerequisites first without using the call stack for a long chain.
    fn witness_order<'n>(
        &self,
        ids: &[crate::atom::AtomId],
        normalizer: &'n crate::kernel::kernel_context::KernelContext,
    ) -> Result<Vec<&'n crate::elaborator::witness::WitnessGroup>, Error> {
        let mut order = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let mut stack: Vec<_> = ids.iter().rev().map(|&id| (id, false)).collect();
        while let Some((id, ready)) = stack.pop() {
            let group = normalizer
                .get_synthetic_info(id)
                .ok_or_else(|| Error::Synthetic(format!("no definition for witness {id}")))?;
            let first = group.ids()[0];
            if ready {
                order.push(group);
                continue;
            }
            if !seen.insert(first)
                || group
                    .ids()
                    .iter()
                    .all(|id| self.witnesses.by_id.contains_key(id))
            {
                continue;
            }
            stack.push((first, true));
            for clause in group.clauses().iter().rev() {
                for dependency in clause.find_synthetics().into_iter().rev() {
                    if group.ids().contains(&dependency)
                        || normalizer.closed_lambda(dependency).is_some()
                    {
                        continue;
                    }
                    if dependency >= first {
                        return Err(Error::Synthetic("forward witness dependency".into()));
                    }
                    stack.push((dependency, false));
                }
            }
        }
        Ok(order)
    }

    fn define_witnesses(
        &mut self,
        ids: &[crate::atom::AtomId],
        normalizer: &crate::kernel::kernel_context::KernelContext,
        output: &mut Vec<String>,
    ) -> Result<(), Error> {
        // A group is declared as a unit. Every subsequent reference,
        // including references from another branch, reuses those names.
        if ids.iter().all(|id| self.witnesses.by_id.contains_key(id)) {
            return Ok(());
        }
        let ordered = self.witness_order(ids, normalizer)?;
        output.reserve(ordered.len());
        for group in ordered {
            self.emit_witness_group(group, normalizer, output)?;
        }
        Ok(())
    }

    fn emit_witness_group(
        &mut self,
        group: &crate::elaborator::witness::WitnessGroup,
        normalizer: &crate::kernel::kernel_context::KernelContext,
        output: &mut Vec<String>,
    ) -> Result<(), Error> {
        let condition = Self::witness_condition(group, normalizer)?;
        if condition == AcornValue::Bool(true) {
            return Err(Error::UnhandledValue(
                "cannot print an unconstrained witness".into(),
            ));
        }
        let names = self.declare_group(group)?;
        let code = self.render_value(&condition)?;
        output.push(format!("let {names} satisfy {{ {code} }}"));
        Ok(())
    }

    fn witness_condition(
        group: &crate::elaborator::witness::WitnessGroup,
        normalizer: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<AcornValue, Error> {
        let first = group.ids()[0];
        let condition = normalizer
            .denormalize_synthetics(first)
            .map_err(Error::Synthetic)?;
        let condition = condition.replace_constants(0, &|c, depth| {
            let id = c.global_name().synthetic_id()?;
            // A function declared by this very group must keep its
            // bound name in the defining clauses. Expanding it here
            // would erase the evidence for that declaration.
            if group.ids().contains(&id) {
                return None;
            }
            let lambda = normalizer.closed_lambda(id)?;
            Some(lambda.clone().insert_stack(0, depth))
        });
        Ok(condition)
    }

    /// An existing assumption can introduce witnesses without needing to
    /// denormalize or print its claim a second time.
    fn clause_witnesses(
        &mut self,
        clause: &crate::clause::Clause,
        normalizer: &crate::kernel::kernel_context::KernelContext,
        lines: &mut Vec<String>,
    ) -> Result<(), Error> {
        if !clause.has_synthetic() {
            return Ok(());
        }
        let mut ids = clause.find_synthetics();
        ids.retain(|id| normalizer.closed_lambda(*id).is_none());
        self.define_witnesses(&ids, normalizer, lines)
    }

    /// Always leave a clean binder stack after success or failure. Bound
    /// names belong to one expression, even when a proof reuses the generator.
    fn render_value(&mut self, value: &AcornValue) -> Result<String, Error> {
        self.next_x = 0;
        self.next_k = 0;
        let result = self.value_to_expr(value).map(|expr| expr.to_string());
        self.var_names.clear();
        result
    }

    /// Consume the generator when rendering a single expression.
    pub(crate) fn citation(
        mut self,
        project: &'a crate::project::Project,
        value: &AcornValue,
    ) -> Result<String, Error> {
        self.citation_project = Some(project);
        self.render_value(value)
    }

    pub fn value_to_code(mut self, value: &AcornValue) -> Result<String, Error> {
        self.render_value(value)
    }

    /// Render a canonical name without reconstructing its identity from display text.
    pub(crate) fn name_to_expr(&self, name: &GlobalName) -> Result<Expression, Error> {
        if name.is_internal() {
            return Err(Error::synthetic(&name.to_string()));
        }
        let module = name.declaring_module();
        let spelling = name.to_string();
        if module == self.bindings.module_id() && self.bindings.hidden_at_goal(&spelling) {
            return Err(Error::UnhandledValue(
                "name is declared after the selected goal".into(),
            ));
        }
        if let LocalName::Specialized(ty, member) = &name.local_name {
            return Ok(self.type_to_expr(ty)?.add_dot_str(member));
        }
        if let LocalName::Attribute(receiver, member) = &name.local_name {
            if let Some(class) = self.bindings.get_typeclass_for_name(receiver) {
                if self.bindings.typeclass_extension_owner(class, member) == Some(module) {
                    return Ok(Expression::generate_identifier(receiver).add_dot_str(member));
                }
            }
            if let Some(class) = self
                .bindings
                .get_type_for_typename(receiver)
                .and_then(PotentialType::base_datatype)
            {
                if class.name == *receiver
                    && self.bindings.extension_owner(class, member) == Some(module)
                {
                    return Ok(Expression::generate_identifier(receiver).add_dot_str(member));
                }
            }
        }
        let instance;
        let attribute;
        let bare;
        let parts: &[&str] = match &name.local_name {
            LocalName::Instance(class, member, target) => {
                let registered = if module == self.bindings.module_id() {
                    self.bindings
                        .instance_scope(target, class)
                        .is_some_and(|scope| {
                            self.bindings.get_constant_value(scope).is_none()
                                && spelling == format!("{}.{}", scope, member)
                                && self
                                    .bindings
                                    .get_constant_value_named(&name.local_name)
                                    .is_some()
                        })
                } else {
                    self.bindings
                        .imported_instance_matches(module, &spelling, class)
                };
                if !registered {
                    return Err(Error::UnhandledValue(
                        "unregistered canonical instance namespace".into(),
                    ));
                }
                instance = [target.as_str(), class.name.as_str(), member.as_str()];
                &instance
            }
            LocalName::Unqualified(word) if !word.contains('.') => {
                bare = [word.as_str()];
                &bare
            }
            LocalName::Attribute(owner, member)
                if !owner.contains('.') && !member.contains('.') =>
            {
                attribute = [owner.as_str(), member.as_str()];
                &attribute
            }
            _ => {
                return Err(Error::UnhandledValue(
                    "invalid structured constant name".into(),
                ))
            }
        };
        if let LocalName::Attribute(owner, member) = &name.local_name {
            if !member.is_empty() && member.chars().all(|ch| ch.is_ascii_digit()) {
                let numeral = TokenType::Numeral.new_token(member);
                if self
                    .bindings
                    .default_numerals()
                    .is_some_and(|class| class.module_id == module && &class.name == owner)
                {
                    return Ok(Expression::Singleton(numeral));
                }
                // A class name is not a datatype. With a shadowing native digit,
                // preserve the original class and explicit type application.
                if self
                    .bindings
                    .get_typeclass_for_name(owner)
                    .is_some_and(|c| c.module_id == module)
                {
                    let class = if module == self.bindings.module_id() {
                        Expression::generate_identifier(owner)
                    } else {
                        self.module_to_expr(module)
                            .ok_or_else(|| Error::UnimportedModule(module, spelling.clone()))?
                            .add_dot_str(owner)
                    };
                    return Ok(Expression::generate_dot(
                        class,
                        Expression::Singleton(numeral),
                    ));
                }
                let datatype = Datatype::new(module, owner.clone());
                let numeric_type = if module == self.bindings.module_id() {
                    Expression::generate_identifier(owner)
                } else {
                    self.datatype_to_expr(&datatype, 0)
                        .ok_or_else(|| Error::UnimportedModule(module, spelling.clone()))?
                };
                return Ok(Expression::generate_dot(
                    numeric_type,
                    Expression::Singleton(numeral),
                ));
            }
        }
        if module == self.bindings.module_id() {
            return Ok(Expression::generate_identifier_chain(parts));
        }
        if let Some(alias) = self.bindings.constant_alias(name) {
            if !self.bindings.alias_matches(alias, name) {
                return Err(Error::UnhandledValue(
                    "alias refers to a different canonical constant".into(),
                ));
            }
            return Ok(Expression::generate_identifier(alias));
        }
        match &name.local_name {
            LocalName::Instance(class, member, target) => {
                let data = self
                    .bindings
                    .proof_scope()
                    .implementations
                    .iter()
                    .find_map(|(key, owner)| {
                        (*owner == module && key.class == *class && key.data.name == *target)
                            .then(|| key.data.clone())
                    })
                    .unwrap_or_else(|| Datatype::new(module, target.clone()));
                let data_type = AcornType::Data(data, vec![]);
                if let Some(alias) = self.bindings.typename_for_type(&data_type) {
                    return Ok(Expression::generate_identifier(alias)
                        .add_dot_str(&class.name)
                        .add_dot_str(member));
                }
            }
            LocalName::Attribute(owner, member) => {
                let datatype = Datatype::new(module, owner.clone());
                if let Some((alias, _)) = self.bindings.datatype_alias(&datatype) {
                    return Ok(Expression::generate_identifier(alias).add_dot_str(member));
                }
                let interface = Typeclass {
                    module_id: module,
                    name: owner.clone(),
                };
                if let Some(alias) = self.bindings.get_name_for_typeclass(&interface) {
                    return Ok(Expression::generate_identifier(alias).add_dot_str(member));
                }
                let data_type = AcornType::Data(datatype, vec![]);
                if let Some(alias) = self.bindings.typename_for_type(&data_type) {
                    return Ok(Expression::generate_identifier(alias).add_dot_str(member));
                }
            }
            _ => {}
        }
        let qualifier = self
            .module_to_expr(module)
            .ok_or_else(|| Error::UnimportedModule(module, spelling))?;
        Ok(parts
            .iter()
            .fold(qualifier, |left, part| left.add_dot_str(part)))
    }

    /// If use_x is true we use x-variables; otherwise we use k-variables.
    fn generate_quantifier_expr(
        &mut self,
        token_type: TokenType,
        quants: &[AcornType],
        value: &AcornValue,
        use_x: bool,
    ) -> Result<Expression, Error> {
        let initial_var_names_len = self.var_names.len();
        let mut decls = vec![];
        for arg_type in quants {
            let var_name = self.next_indexed_var(use_x);
            let name_token = TokenType::Identifier.new_token(&var_name);
            self.var_names.push(var_name);
            let type_expr = self.type_to_expr(arg_type)?;
            decls.push(Declaration::Typed(name_token, type_expr));
        }
        let subresult = self.value_to_expr(value)?;
        self.var_names.truncate(initial_var_names_len);
        Ok(Expression::Binder(
            token_type.generate(),
            decls,
            Box::new(subresult),
            TokenType::RightBrace.generate(),
        ))
    }

    /// Keep the supplied argument count with the decision to omit actual types.
    fn constant_to_expr(&self, c: &ConstantInstance, supplied: usize) -> Result<Expression, Error> {
        // A family index is represented internally by a parameterized
        // constant. In proof source it names the enclosing value binder.
        if matches!(&c.name.local_name, LocalName::Unqualified(name) if name == "$index") {
            if c.name.module_id == self.bindings.module_id() {
                if let [slot @ (AcornType::Arbitrary(param) | AcornType::Variable(param))] =
                    c.params.as_slice()
                {
                    if let Some(name) = param.name.strip_prefix("$index.") {
                        if self
                            .bindings
                            .index_binders
                            .get(name)
                            .is_some_and(|(ty, bound)| ty == &c.instance_type && bound == slot)
                        {
                            return Ok(Expression::generate_identifier(name));
                        }
                    }
                }
            }
            return Err(Error::unhandled_value("unbound family index"));
        }
        if let Some(id) = c.global_name().synthetic_id() {
            if let Some((name, ty)) = self.witnesses.by_id.get(&id) {
                if c.params.is_empty() && ty == &c.instance_type {
                    return Ok(Expression::generate_identifier(name));
                }
            }
            // The checker binds witnesses under the spelling in the certificate.
            // Only reuse that spelling for the very same, monomorphic witness.
            if let Some(alias) = self.bindings.constant_alias(c.global_name()) {
                if c.params.is_empty()
                    && self.bindings.alias_matches(alias, c.global_name())
                    && self.bindings.get_type_for_constant_name(alias).as_ref()
                        == Some(&c.instance_type)
                {
                    return Ok(Expression::generate_identifier(alias));
                }
            }
            return Err(Error::synthetic(&format!("s{id}")));
        }
        if c.params.iter().any(|p| matches!(p, AcornType::Index(_))) {
            if let Some((module, owner, member)) = c.global_name().attribute_parts() {
                let family = Datatype::new(module, owner.to_string());
                let receiver = AcornType::Data(family, c.params.clone());
                return Ok(self.type_to_expr(&receiver)?.add_dot_str(member));
            }
        }
        // The final module can know instances declared after this goal.
        // Do not make those methods available through a qualified spelling.
        if let [AcornType::Data(data, actuals)] = c.params.as_slice() {
            if let Some((_, owner, _)) = c.global_name().attribute_parts() {
                if let Some(class) = self.bindings.get_typeclass_for_name(owner) {
                    if self.bindings.bound_member(class, c.global_name()).is_some()
                        && (!actuals.is_empty()
                            || !self
                                .bindings
                                .proof_scope()
                                .has_class_membership(data, class))
                    {
                        if self.explicit_members && actuals.is_empty() {
                            return self.parametrize_type_expr(
                                self.name_to_expr(c.global_name())?,
                                &c.params,
                                false,
                            );
                        }
                        return Err(Error::UnhandledValue(
                            "class instance unavailable at this goal".into(),
                        ));
                    }
                }
            }
        }
        // An imported signature may support inference even when we lack
        // the full member inventory required to switch to receiver syntax.
        let keep_actual = matches!(c.params.as_slice(), [receiver @ AcornType::Data(data, _) ]
            if c.global_name().attribute_parts().is_some_and(|(_,owner,_)|
                self.bindings.get_typeclass_for_name(owner).is_some_and(|class|
                    self.bindings.bound_member(class, c.global_name()).is_some()))
            && !self.bindings.can_infer_qualified_member(data, c.global_name())
            && self.bindings.concrete_member(receiver, c.global_name()).is_none());
        if supplied > 0
            && !keep_actual
            && !c.params.is_empty()
            && self.bindings.can_infer_type_arguments(c, supplied)
        {
            return self.name_to_expr(c.global_name());
        }
        if let [receiver] = c.params.as_slice() {
            if let Some(member) = self.bindings.concrete_member(receiver, c.global_name()) {
                if !member.is_empty() && member.bytes().all(|b| b.is_ascii_digit()) {
                    let digit = Expression::Singleton(TokenType::Numeral.new_token(member));
                    if matches!(receiver,AcornType::Data(dt,_) if self.bindings.default_numerals()==Some(dt))
                    {
                        return Ok(digit);
                    }
                    return Ok(Expression::generate_dot(
                        self.type_to_expr(receiver)?,
                        digit,
                    ));
                }
                return Ok(Expression::generate_binary(
                    self.type_to_expr(receiver)?,
                    TokenType::Dot,
                    Expression::generate_identifier(member),
                ));
            }
            if let Some(class) = receiver.as_typeclass_representative() {
                if let Some(member) = self.bindings.bound_member(class, c.global_name()) {
                    return Ok(Expression::generate_binary(
                        self.type_to_expr(receiver)?,
                        TokenType::Dot,
                        Expression::generate_identifier(member),
                    ));
                }
            }
        }
        // Only an application with enough typed arguments can omit these.
        self.parametrize_type_expr(self.name_to_expr(c.global_name())?, &c.params, false)
    }

    // Equality by itself has no inferable domain. Only shorten it when
    // the receiving function supplies an explicit argument type.
    fn operator_argument(&self, value: &AcornValue) -> Option<Expression> {
        use crate::acorn_value::BinaryOp;
        let AcornValue::Lambda(params, body) = value else {
            return None;
        };
        // A kernel round trip can split the two argument slots into
        // nested lambdas. Only shorten references to these exact slots.
        let pair;
        let (params, body) = match (params.as_slice(), body.as_ref()) {
            ([left], AcornValue::Lambda(rest, inner))
                if self.explicit_members && rest.len() == 1 =>
            {
                pair = [left.clone(), rest[0].clone()];
                (pair.as_slice(), inner.as_ref())
            }
            (args, body) => (args, body),
        };
        let var = |expr: &AcornValue, offset: usize| matches!(expr,AcornValue::Variable(i,t) if usize::from(*i) == self.var_names.len()+offset && params.get(offset)==Some(t));
        let token = match body {
            AcornValue::Not(x) if params == &[AcornType::Bool] && var(x, 0) => TokenType::Not,
            AcornValue::Binary(op @ (BinaryOp::And | BinaryOp::Or | BinaryOp::Equals), x, y)
                if params.len() == 2
                    && params[0] == params[1]
                    && var(x, 0)
                    && var(y, 1)
                    && (*op == BinaryOp::Equals || params[0] == AcornType::Bool) =>
            {
                op.token_type()
            }
            _ => return None,
        };
        Some(Expression::generate_grouping(vec![Expression::Singleton(
            token.generate(),
        )]))
    }

    /// Convert an AcornValue to an Expression.
    fn value_to_expr(&mut self, value: &AcornValue) -> Result<Expression, Error> {
        match value {
            AcornValue::Variable(i, _) => {
                let name = self.var_names.get(*i as usize).ok_or_else(|| {
                    Error::internal(format!("unbound variable {i} in generated expression"))
                })?;
                Ok(Expression::generate_identifier(name))
            }
            AcornValue::Application(fa) => {
                // Field predicates and bound methods apply the receiver first.
                // Print membership with the element first, retaining argument grouping.
                if let AcornValue::Application(bound) = fa.function.as_ref() {
                    if let ([receiver], [element], AcornValue::Constant(c)) = (
                        bound.args.as_slice(),
                        fa.args.as_slice(),
                        bound.function.as_ref(),
                    ) {
                        if let AcornType::Data(data, actuals) = receiver.get_type() {
                            if c.params == actuals && value.is_bool_type() {
                                let op = match self.bindings.data_member(&data, c.global_name()) {
                                    Some("contains") => Some(TokenType::ElemOf),
                                    Some("not_contains") => Some(TokenType::NotElemOf),
                                    _ => None,
                                };
                                if let Some(op) = op {
                                    let set = self.value_to_expr(receiver)?;
                                    let item = self.value_to_expr(element)?;
                                    return Ok(Expression::generate_binary(item, op, set));
                                }
                            }
                        }
                    }
                }
                let mut args = vec![];
                for arg in &fa.args {
                    if matches!(fa.function.as_ref(), AcornValue::Lambda(..)) {
                        if let Some(op) = self.operator_argument(arg) {
                            args.push(op);
                            continue;
                        }
                    }
                    args.push(self.value_to_expr(arg)?);
                }

                let receiver = fa.args[0].get_type();
                let member = match fa.function.as_ref() {
                    AcornValue::Constant(c) if c.params.is_empty() => {
                        let data = match &receiver {
                            AcornType::Data(data, _) => Some(data),
                            _ => None,
                        };
                        data.and_then(|datatype| {
                            self.bindings.data_member(datatype, c.global_name())
                        })
                    }
                    AcornValue::Constant(c)
                        if c.params.as_slice() == std::slice::from_ref(&receiver) =>
                    {
                        receiver
                            .as_typeclass_representative()
                            .and_then(|bound| self.bindings.bound_member(bound, c.global_name()))
                            .or_else(|| self.bindings.concrete_member(&receiver, c.global_name()))
                    }
                    _ => None,
                };
                let member = member.or_else(|| {
                    let project = self.citation_project?;
                    let AcornValue::Constant(c) = fa.function.as_ref() else {
                        return None;
                    };
                    if !c.params.is_empty()
                        && c.params.as_slice() != std::slice::from_ref(&receiver)
                    {
                        return None;
                    }
                    self.bindings
                        .citation_member(project, &receiver, c.global_name())
                });
                if let Some(name) = member {
                    // Keep partial or function-valued methods in member notation so
                    // subsequent application cannot change the prefix grouping.
                    if args.len() == 1 && !matches!(value.get_type(), AcornType::Function(_)) {
                        if let Some(op) = TokenType::from_magic_method_name(name)
                            .filter(|op| op.to_prefix_magic_method_name() == Some(name))
                        {
                            return Ok(Expression::generate_unary(op, args.pop().unwrap()));
                        }
                    }
                    if args.len() == 2 {
                        // Infix operators
                        if let Some(op) = TokenType::from_magic_method_name(name)
                            .filter(|op| op.to_infix_magic_method_name() == Some(name))
                        {
                            let right = args.pop().unwrap();
                            let left = args.pop().unwrap();
                            return Ok(Expression::generate_binary(left, op, right));
                        }

                        // Long numeric literals
                        if name == "read" && args[0].is_number() {
                            if let Some(digit) = args[1].to_digit() {
                                let left = args.remove(0);
                                return Ok(Expression::generate_number(left, digit));
                            }
                        }
                    }

                    // General member functions
                    let instance = args.remove(0);
                    let bound = Expression::generate_binary(
                        instance,
                        TokenType::Dot,
                        Expression::generate_identifier(name),
                    );
                    if args.len() == 0 {
                        // Like foo.bar
                        return Ok(bound);
                    } else {
                        // Like foo.bar(baz, qux)
                        let applied = Expression::Apply(
                            Box::new(bound),
                            Box::new(Expression::generate_grouping(args)),
                        );
                        return Ok(applied);
                    }
                }

                let f = match fa.function.as_ref() {
                    AcornValue::Constant(c) => self.constant_to_expr(c, fa.args.len())?,
                    _ => self.value_to_expr(&fa.function)?,
                };
                let grouped_args = Expression::generate_grouping(args);
                Ok(Expression::Apply(Box::new(f), Box::new(grouped_args)))
            }
            AcornValue::Binary(op, left, right) => {
                let left = self.value_to_expr(left)?;
                let right = self.value_to_expr(right)?;
                Ok(Expression::generate_binary(left, op.token_type(), right))
            }
            AcornValue::Try(x, _) => Ok(Expression::generate_unary(
                TokenType::QuestionMark,
                self.value_to_expr(x)?,
            )),
            AcornValue::Not(x) => {
                let x = self.value_to_expr(x)?;
                Ok(Expression::generate_unary(TokenType::Not, x))
            }
            AcornValue::ForAll(quants, value) => {
                self.generate_quantifier_expr(TokenType::ForAll, quants, value, true)
            }
            AcornValue::Exists(quants, value) => {
                self.generate_quantifier_expr(TokenType::Exists, quants, value, false)
            }
            AcornValue::Lambda(quants, value) => {
                self.generate_quantifier_expr(TokenType::Function, quants, value, true)
            }
            AcornValue::Bool(b) => {
                let token = if *b {
                    TokenType::True.generate()
                } else {
                    TokenType::False.generate()
                };
                Ok(Expression::Singleton(token))
            }
            AcornValue::Constant(c) => self.constant_to_expr(c, 0),
            AcornValue::IfThenElse(condition, if_value, else_value) => {
                let condition = self.value_to_expr(condition)?;
                let if_value = self.value_to_expr(if_value)?;
                let else_value = self.value_to_expr(else_value)?;
                Ok(Expression::IfThenElse(
                    TokenType::If.generate(),
                    Box::new(condition),
                    Box::new(if_value),
                    Some(Box::new(else_value)),
                    TokenType::RightBrace.generate(),
                ))
            }
            AcornValue::Match(..) => Err(Error::UnhandledValue(
                "match expression code generation is not supported yet".to_string(),
            )),
        }
    }
}

use std::fmt;

use crate::module::ModuleId;

#[derive(Debug)]
pub enum Error {
    // Trouble expressing a skolem function created during normalization.
    Synthetic(String),

    // Trouble referencing a module that has not been directly imported.
    UnimportedModule(ModuleId, String),

    // Trouble using a type that we can't find the name for.
    UnnamedType(String),

    // Some sort of value we could handle, but we don't yet, because it's rare.
    UnhandledValue(String),

    // The code contains the explicit goal, which we can't generate code for.
    ExplicitGoal,

    // When you try to generate code but there is no proof
    NoProof,

    // Something went wrong, it's our fault, and we can't figure out what it is
    InternalError(String),
}

impl Error {
    pub fn internal(message: impl Into<String>) -> Self {
        Self::InternalError(message.into())
    }

    pub fn synthetic(s: &str) -> Error {
        Error::Synthetic(s.to_string())
    }

    pub fn unnamed_type(acorn_type: &AcornType) -> Error {
        Error::UnnamedType(format!("{:?}", acorn_type))
    }

    pub fn unhandled_value(s: &str) -> Error {
        Error::UnhandledValue(s.to_string())
    }

    pub fn error_type(&self) -> &'static str {
        match self {
            Error::Synthetic(_) => "Skolem",
            Error::UnimportedModule(..) => "UnimportedModule",
            Error::UnnamedType(_) => "UnnamedType",
            Error::UnhandledValue(_) => "UnhandledValue",
            Error::ExplicitGoal => "ExplicitGoal",
            Error::NoProof => "NoProof",
            Error::InternalError(_) => "InternalError",
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Error::Synthetic(s) => {
                write!(f, "could not find a name for the skolem constant: {}", s)
            }
            Error::UnimportedModule(_, name) => {
                write!(
                    f,
                    "could not generate code using '{}' because it is not imported",
                    name
                )
            }
            Error::UnnamedType(s) => {
                write!(f, "could not figure out a name for the type: {}", s)
            }
            Error::UnhandledValue(s) => {
                write!(f, "codegen for '{}' values is not yet implemented", s)
            }
            Error::ExplicitGoal => {
                write!(f, "could not isolate the goal at the end of the proof")
            }
            Error::NoProof => write!(f, "no proof"),
            Error::InternalError(s) => {
                write!(f, "internal error: {}", s)
            }
        }
    }
}

#[cfg(test)]
mod tests;

#[test]
fn shared_rendering_drops_binders_after_a_nested_error() {
    let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
    let mut generator = CodeGenerator::new(&bindings);
    let x = AcornValue::Variable(0, AcornType::Bool);
    let invalid = AcornValue::forall(
        vec![AcornType::Bool],
        AcornValue::Variable(1, AcornType::Bool),
    );
    assert!(generator.render_value(&invalid).is_err());
    assert!(generator.render_value(&x).is_err());
    let valid = AcornValue::forall(vec![AcornType::Bool], x);
    let first = generator.render_value(&valid).unwrap();
    assert_eq!(generator.render_value(&valid).unwrap(), first);
}

#[test]
fn witness_names_skip_user_declarations_and_preserve_their_types() {
    let mut env = crate::environment::Environment::new_test();
    env.add("let s0: Bool = axiom");
    let mut generator = CodeGenerator::new(&env.bindings);
    assert_eq!(
        generator.reserve_witness(32, &AcornType::Bool).unwrap(),
        "s1"
    );
    assert_eq!(
        generator.reserve_witness(32, &AcornType::Bool).unwrap(),
        "s1"
    );
    assert_eq!(
        generator.reserve_witness(1, &AcornType::Bool).unwrap(),
        "s2"
    );
    let function = AcornType::functional(vec![AcornType::Bool], AcornType::Bool);
    assert!(generator.reserve_witness(1, &function).is_err());
    let witness = AcornValue::constant_named(GlobalName::synthetic(32), vec![], AcornType::Bool);
    assert_eq!(generator.render_value(&witness).unwrap(), "s1");
    assert!(CodeGenerator::new(&env.bindings)
        .value_to_code(&witness)
        .is_err());
    let forged = AcornValue::constant_named(GlobalName::synthetic(32), vec![], function);
    assert!(generator.render_value(&forged).is_err());
}

#[test]
fn a_witness_condition_preserves_functions_declared_in_its_group() {
    let project = crate::project::Project::new_mock();
    let mut env = crate::environment::Environment::new_test();
    env.add("type Elem: axiom\nlet f: Elem -> Elem = axiom\nlet a: Elem = axiom\nlet p: (Elem, Elem -> Elem) -> Bool = axiom");
    let mut n = crate::kernel::kernel_context::KernelContext::new();
    let value = crate::checker::Checker::evaluate_source(
        "exists(x: Elem) { p(x, f) } and p(a, function(i: Elem) { f(f(i)) })",
        &project,
        &env.bindings,
    )
    .unwrap();
    n.normalize_value(&value, true).unwrap();
    assert_eq!(n.get_synthetic_info(0).unwrap().ids(), &[0, 1]);
    assert!(n.closed_lambda(1).is_some());
    let mut generator = CodeGenerator::new(&env.bindings);
    let mut lines = Vec::new();
    generator.define_witnesses(&[0], &n, &mut lines).unwrap();
    assert_eq!(lines.len(), 1);
    generator
        .define_witnesses(&[1, 0, 1], &n, &mut lines)
        .unwrap();
    assert_eq!(lines.len(), 1);
    let declaration = &lines[0];
    assert!(declaration.contains("s1(x0)"), "{declaration}");
    assert!(declaration.contains("p(a, s1)"), "{declaration}");
}

#[cfg(test)]
fn rendered_choice(
    env: &crate::environment::Environment,
    source: &str,
) -> (String, crate::kernel::kernel_context::KernelContext) {
    let project = crate::project::Project::new_mock();
    let mut n = crate::kernel::kernel_context::KernelContext::with_scope(
        env.bindings.proof_scope().clone(),
    );
    let value = crate::checker::Checker::evaluate_source(source, &project, &env.bindings).unwrap();
    n.normalize_value(&value, true).unwrap();
    let mut generator = CodeGenerator::new(&env.bindings);
    let mut lines = Vec::new();
    generator.define_witnesses(&[0], &n, &mut lines).unwrap();
    assert_eq!(lines.len(), 1);
    let code = lines.pop().unwrap();
    let mut checker = crate::checker::Checker::new();
    let mut bindings = std::borrow::Cow::Borrowed(&env.bindings);
    checker
        .check_code(&code, &project, &mut bindings, &n, &mut n.clone())
        .unwrap();
    (code, n)
}

#[test]
fn generated_witness_uses_the_rigid_type_in_scope() {
    let mut env = crate::environment::Environment::new_test();
    env.add("let foo[T]: T -> Bool = axiom");
    env.bindings.add_arbitrary_type("Element");
    let (code, _) = rendered_choice(&env, "exists(x: Element) { foo(x) }");
    assert!(code.starts_with("let s0: Element satisfy"), "{code}");
    assert!(code.contains("foo(s0)"), "{code}");
    assert!(!code.contains("s0["), "{code}");
}

#[test]
fn replay_a_choice_with_a_binary_predicate_argument() {
    let mut env = crate::environment::Environment::new_test();
    env.add("let s0: Bool = axiom");
    env.bindings.add_arbitrary_type("Element");
    let (code, n) = rendered_choice(
        &env,
        "exists(f: (Element, Element) -> Bool) { forall(x: Element) { f(x, x) } }",
    );
    assert!(code.contains("s1: (Element, Element) -> Bool"), "{code}");
    assert!(code.contains("s1(x0, x0)"), "{code}");
    assert_eq!(n.witness_counts(), (1, 1));
}

#[test]
fn generated_choices_preserve_distinct_rigid_names() {
    let mut env = crate::environment::Environment::new_test();
    env.add("let p[T]: T -> Bool = axiom");
    env.bindings.add_arbitrary_type("From");
    env.bindings.add_arbitrary_type("Into");
    let (code, _) = rendered_choice(&env, "exists(f: From -> Into, x: From) { p(f(x)) }");
    assert!(code.contains("s0: From -> Into"), "{code}");
    assert!(code.contains("s1: From"), "{code}");
}

#[test]
fn a_choice_in_a_bounded_scope_keeps_its_class() {
    let mut env = crate::environment::Environment::new_test();
    env.add("typeclass M: Magma {\n    mul: (M, M) -> M\n}\nlet foo[T: Magma]: T -> Bool = axiom");
    let class = env
        .bindings
        .get_typeclass_for_name("Magma")
        .unwrap()
        .clone();
    let ty = env
        .bindings
        .add_arbitrary_type_with_class("Element", Some(&class));
    let (code, n) = rendered_choice(&env, "exists(x: Element) { foo(x) }");
    assert_eq!(n.get_synthetic_type(0), Some(&ty));
    assert!(code.contains("s0: Element"), "{code}");
}

#[test]
fn a_type_occurring_only_in_the_witness_condition_is_rendered() {
    let mut env = crate::environment::Environment::new_test();
    // A direct equation with a closed value no longer needs a witness.
    env.add("let flag[T]: Bool -> Bool = axiom");
    env.bindings.add_arbitrary_type("Hidden");
    let (code, _) = rendered_choice(&env, "exists(x: Bool) { flag[Hidden](x) }");
    assert!(code.contains("flag[Hidden]"), "{code}");
}

#[test]
fn application_binders_do_not_shadow_numbered_source_names() {
    let mut env = crate::environment::Environment::new_test();
    env.add("let x0: Bool = axiom\nlet x1: Bool = axiom");
    let mut generator = CodeGenerator::new(&env.bindings);
    let lambda = AcornValue::lambda(
        vec![AcornType::Bool],
        AcornValue::Variable(0, AcornType::Bool),
    );
    let value = AcornValue::apply(lambda, vec![AcornValue::Bool(true)]);
    let line = generator.render_value(&value).unwrap();
    assert_eq!(line, "function(x2: Bool) { x2 }(true)");
}

#[test]
fn checked_witness_alias_requires_matching_identity_and_type() {
    let mut bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
    let name = GlobalName::synthetic(32);
    let witness = AcornValue::constant_named(name.clone(), vec![], AcornType::Bool);
    bindings.add_alias_named(
        &LocalName::unqualified("chosen"),
        name.clone(),
        crate::binding_map::PotentialValue::Resolved(witness.clone()),
    );
    assert_eq!(
        CodeGenerator::new(&bindings)
            .value_to_code(&witness)
            .unwrap(),
        "chosen"
    );
    let forged = AcornValue::constant_named(
        name,
        vec![],
        AcornType::functional(vec![AcornType::Bool], AcornType::Bool),
    );
    assert!(CodeGenerator::new(&bindings)
        .value_to_code(&forged)
        .is_err());
}

#[test]
fn parenthesize_conditional_operands_and_read_them_back() {
    let mut env = crate::environment::Environment::new_test();
    env.add("let a: Bool = axiom\nlet b: Bool = axiom");
    let project = crate::project::Project::new_mock();
    let read =
        |s: &str| crate::checker::Checker::evaluate_source(s, &project, &env.bindings).unwrap();
    for text in [
        "(if a { b } else { b }) != b",
        "b != (if a { b } else { a })",
    ] {
        let value = read(text);
        let code = env.bindings.value_to_code(&value).unwrap();
        assert!(code.contains("(if "), "{code}");
        assert_eq!(read(&code), value);
    }
}

#[test]
fn function_examples_use_only_their_inputs_or_closed_results() {
    let mut env = crate::environment::Environment::new_test();
    let t = env.bindings.add_arbitrary_type("T");
    let u = env.bindings.add_arbitrary_type("U");
    let project = crate::project::Project::new_mock();
    let mut kernel = crate::kernel::kernel_context::KernelContext::new();
    for ty in [
        AcornType::functional(vec![t.clone()], AcornType::Bool),
        AcornType::functional(vec![u.clone(), t.clone()], t.clone()),
    ] {
        let v = env.bindings.find_inhabitant(&ty).unwrap();
        let term = kernel.proof_example(v.clone()).unwrap();
        assert_eq!(term, kernel.proof_example(v.clone()).unwrap());
        let code = env.bindings.value_to_code(&v).unwrap();
        let expr = crate::expression::Expression::parse_value_string(&code).unwrap();
        assert_eq!(
            env.bindings
                .evaluate_value(&expr, Some(&ty), &project)
                .unwrap(),
            v
        );
    }
    assert_eq!(kernel.witness_counts(), (0, 0));
    assert!(env
        .bindings
        .find_inhabitant(&AcornType::functional(vec![t], u))
        .is_none());
}

#[test]
fn a_later_class_instance_cannot_supply_a_method_at_an_earlier_goal() {
    let mut env = crate::environment::Environment::new_test();
    env.add("typeclass P: Pointed {\n    point: P\n}\ntype Item: axiom");
    let class = env
        .bindings
        .get_typeclass_for_name("Pointed")
        .unwrap()
        .clone();
    let ty = AcornType::Data(
        Datatype::new(env.bindings.module_id(), "Item".into()),
        vec![],
    );
    let v = AcornValue::constant_named(
        GlobalName::typeclass_attribute(&class, "point"),
        vec![ty.clone()],
        ty,
    );
    assert!(env.bindings.value_to_code(&v).is_err());
}

#[test]
fn proof_lines_disambiguate_claims_from_statement_blocks() {
    use crate::statement::{Statement, StatementInfo};
    let mut emitted = EmittedClaims::default();
    let mut lines = vec![];
    for text in [
        "forall(x: Bool) { x = x }",
        "if true { true } else { false }",
        "true",
    ] {
        emitted.append(&mut lines, text.into());
        emitted.append(&mut lines, text.into());
        assert!(matches!(
            Statement::parse_str_with_options(lines.last().unwrap(), true)
                .unwrap()
                .statement,
            StatementInfo::Claim(_)
        ));
    }
    assert_eq!(lines.len(), 3);
    assert_eq!(lines[2], "true");
}

#[test]
fn witness_dependencies_must_be_known_before_emission_starts() {
    let env = crate::environment::Environment::new_test();
    let mut generator = CodeGenerator::new(&env.bindings);
    let mut n = crate::kernel::kernel_context::KernelContext::new();
    n.normalize_value(
        &AcornValue::exists(
            vec![AcornType::Bool],
            AcornValue::Variable(0, AcornType::Bool),
        ),
        true,
    )
    .unwrap();
    let mut lines = Vec::new();
    assert!(generator.define_witnesses(&[0, 1], &n, &mut lines).is_err());
    assert!(lines.is_empty());
    generator.define_witnesses(&[0], &n, &mut lines).unwrap();
    assert_eq!(lines.len(), 1);
    assert!(lines[0].starts_with("let s0: Bool satisfy"), "{}", lines[0]);
}

#[test]
fn a_named_function_declaration_needs_no_invented_justification() {
    let mut env = crate::environment::Environment::new_test();
    env.add("let p: (Bool -> Bool) -> Bool = axiom");
    let (line, _) = rendered_choice(&env, "exists(f: Bool -> Bool) { p(f) }");
    assert!(
        line.starts_with("let s0:") && line.contains("p(s0)"),
        "{line}"
    );
}

#[test]
fn forwarding_an_existing_function_does_not_add_a_witness() {
    let project = crate::project::Project::new_mock();
    let mut env = crate::environment::Environment::new_test();
    env.add("type Elem: axiom\nlet f: Elem -> Elem = axiom\nlet a: Elem = axiom\nlet p: (Elem, Elem -> Elem) -> Bool = axiom");
    let mut kernel = crate::kernel::kernel_context::KernelContext::new();
    let value = crate::checker::Checker::evaluate_source(
        "exists(x: Elem) { p(x, f) } and p(a, function(i: Elem) { f(i) })",
        &project,
        &env.bindings,
    )
    .unwrap();
    kernel.normalize_value(&value, true).unwrap();
    assert_eq!(kernel.get_synthetic_info(0).unwrap().ids(), &[0]);
    assert!(kernel.closed_lambda(1).is_none());
}

#[test]
fn function_witness_declaration_is_checked_before_its_application() {
    let mut env = crate::environment::Environment::new_test();
    env.add("let p: (Bool -> Bool) -> Bool = axiom");
    let (line, mut kernel) = rendered_choice(&env, "exists(f: Bool -> Bool) { p(f) }");
    let project = crate::project::Project::new_mock();
    let mut scope = std::borrow::Cow::Borrowed(&env.bindings);
    let mut checker = crate::checker::Checker::new();
    for c in kernel.get_synthetic_info(0).unwrap().clauses() {
        checker.insert_clause(c);
    }
    let premises = kernel.clone();
    let mut check = |code: &str| {
        checker
            .check_code(code, &project, &mut scope, &premises, &mut kernel)
            .map(|_| ())
    };
    assert!(check("p(s0)").is_err());
    check(&line).unwrap();
    check("p(s0)").unwrap();
    assert!(check("not p(s0)").is_err());
}

#[test]
fn replay_function_witness_with_the_exact_open_condition() {
    let mut env = crate::environment::Environment::new_test();
    env.add("let p: Bool -> Bool = axiom");
    let (line, kernel) = rendered_choice(
        &env,
        "exists(f: Bool -> Bool) { forall(x: Bool) { f(x) = p(x) } }",
    );
    assert!(line.contains("forall") && line.contains("s0("), "{line}");
    let info = kernel.get_synthetic_info(0).unwrap();
    assert_eq!(info.clauses().len(), 1);
    assert!(info.clauses()[0].has_any_variable());
    let project = crate::project::Project::new_mock();
    let stronger = crate::checker::Checker::evaluate_source(
        "exists(f: Bool -> Bool) { forall(x: Bool) { not f(x) = p(x) } }",
        &project,
        &env.bindings,
    )
    .unwrap();
    assert!(kernel
        .find_exact_synthetic_info(&stronger)
        .unwrap()
        .is_none());
}

#[test]
fn sparse_witness_ids_follow_first_use_even_across_user_names() {
    let mut env = crate::environment::Environment::test();
    env.add("let s1: Bool = axiom");
    let mut generator = CodeGenerator::new(&env.bindings);
    for (id, expected) in [(34, "s0"), (2, "s2"), (34, "s0"), (99, "s3")] {
        assert_eq!(
            generator.reserve_witness(id, &AcornType::Bool).unwrap(),
            expected
        );
    }
}
