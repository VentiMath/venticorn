//! Evaluation and admission of constant and function declarations.
use super::*;
impl Environment {
    fn prepare_local_goals(
        &self,
        goals: crate::elaborator::stack::LocalGoals,
        receiver_params: &[TypeParam],
        name: &crate::token::Token,
    ) -> elaboration::Result<Vec<Proposition>> {
        let mut obligations = Vec::new();
        for (range, value) in goals.take() {
            let value = value.genericize(receiver_params);
            // The function is deliberately absent from this environment.
            self.bindings
                .validate_references_in(&value, None)
                .map_err(|e| name.error(&e))?;
            let claim = Proposition::monomorphic(
                value.to_arbitrary(),
                Source::anonymous(self.module_id, range, self.depth),
            )
            .map_err(|e| name.error(&e))?;
            obligations.push(claim);
        }
        Ok(obligations)
    }

    /// Adds a "let" statement to the environment, that may be within a class block.
    pub(super) fn add_let_statement(
        &mut self,
        project: &Project,
        defined_name: DefinedName,
        receiver_params: &[TypeParam],
        ls: &LetStatement,
        range: Range,
    ) -> elaboration::Result<()> {
        let constant_name = self
            .declaration_identity(defined_name)
            .map_err(|message| ls.name_token.error(message))?;
        self.bindings
            .definition_targets
            .insert(constant_name.clone(), ls.name_token.range());
        if !receiver_params.is_empty() && ls.name_token.token_type == TokenType::Numeral {
            return Err(ls
                .name_token
                .error("numeric literals cannot have type parameters"));
        }
        if !constant_name.is_qualified() && ls.name_token.token_type == TokenType::Numeral {
            return Err(ls
                .name_token
                .error("numeric literals may not be defined outside an attributes block"));
        }
        ls.name_token.check_not_reserved()?;
        if ls.name_token.text() == "read" {
            return Err(ls
                .name_token
                .error("'read' is a reserved word. use a different name"));
        }
        let name = constant_name.to_string();
        if self.bindings.constant_name_in_use(&constant_name) {
            return Err(ls.name_token.error(&format!(
                "constant name '{}' already defined in this scope",
                name
            )));
        }
        if ls.type_expr.is_none() && ls.value.is_axiom() {
            return Err(ls.value.error("axiom constants require an explicit type"));
        }
        if matches!(&ls.value,crate::expression::Expression::Unary(op,_) if op.token_type==TokenType::Transport)
            && (ls.type_expr.is_none() || !ls.type_params.is_empty())
        {
            return Err(ls
                .value
                .error("transport requires an explicit type annotation on a monomorphic let"));
        }
        if !ls.type_params.is_empty() {
            if self.depth > 0 || constant_name.is_qualified() {
                return Err(ls
                    .name_token
                    .error("parameterized constants may only be defined at the top level"));
            }
            if ls
                .type_params
                .iter()
                .any(|param| param.name.text() == ls.name_token.text())
            {
                return Err(ls
                    .name_token
                    .error("constant name conflicts with a type parameter"));
            }
            // A constant cannot refer to itself. Evaluate without a recursive function binding.
            let (params, value, ty) = if let Some(annotation) = &ls.type_expr {
                let (params, _, inputs, value, ty) = self.bindings.evaluate_scoped_with_tokens(
                    &[],
                    &ls.type_params,
                    &[],
                    Some(annotation),
                    &ls.value,
                    None,
                    None,
                    project,
                    Some(&mut self.token_map),
                )?;
                let value = value.map(|v| AcornValue::lambda(inputs.clone(), v));
                (params, value, AcornType::declaration(inputs, ty))
            } else {
                let (params, value) = self.bindings.infer_constant(
                    &ls.type_params,
                    &ls.value,
                    project,
                    &mut self.token_map,
                )?;
                let ty = value.get_type();
                (params, Some(value), ty)
            };
            // Even a simple alias may have parameters that appear only in the declaration.
            self.define_constant(project, constant_name, params, ty, value, range)
                .map_err(|message| ls.name_token.error(&message))?;
            return Ok(());
        }
        let goals: crate::elaborator::stack::LocalGoals = Default::default();
        let eval = |env: &mut Environment,
                    expected: Option<&AcornType>|
         -> elaboration::Result<AcornValue> {
            let mut stack = Stack::new();
            stack.collect_goals(goals.clone());
            let value = env
                .evaluator(project)
                .evaluate_value_with_stack(&mut stack, &ls.value, expected)?;
            value.check_type(expected, &ls.value)?;
            value.validate().map_err(|e| ls.value.error(&e))?;
            Ok(value)
        };
        let (acorn_type, value) = if let Some(annotation) = &ls.type_expr {
            let ty = self.evaluator(project).evaluate_type(annotation)?;
            let value = if let crate::expression::Expression::Unary(op, operand) = &ls.value {
                if op.token_type == TokenType::Transport {
                    if constant_name.is_qualified() {
                        return Err(op.error("transport requires an ordinary let binding"));
                    }
                    let evaluator = self.evaluator(project);
                    let input = evaluator.evaluate_value(operand, None)?;
                    let mut requirements = Vec::new();
                    let value = evaluator.transport(input, &ty, op, 0, &mut requirements, 0)?;
                    value.validate().map_err(|e| op.error(&e))?;
                    if let Some(check) = requirements.into_iter().reduce(AcornValue::and) {
                        let claim = Proposition::monomorphic(
                            check,
                            Source::anonymous(self.module_id, range, self.depth),
                        )
                        .map_err(|e| op.error(&e))?;
                        self.push_node(Node::claim(project, self, claim));
                    }
                    Some(value)
                } else {
                    Some(eval(self, Some(&ty))?)
                }
            } else if ls.value.is_axiom() {
                None
            } else {
                Some(eval(self, Some(&ty))?)
            };
            (ty, value)
        } else {
            let value = eval(self, None)?;
            (value.get_type(), Some(value))
        };
        let type_source = ls.type_expr.as_ref().unwrap_or(&ls.value);
        if constant_name.is_qualified()
            && TokenType::from_magic_method_name(ls.name_token.text()).is_some()
            && !matches!(&acorn_type, AcornType::Function(_))
        {
            return Err(type_source.error("operator members must have a function type"));
        }
        if ls.name_token.token_type == TokenType::Numeral {
            // An instance member belongs to its concrete target. Its declared
            // signature is independently checked against the interface.
            let class_name = match &constant_name {
                LocalName::Attribute(owner, _) | LocalName::Instance(_, _, owner) => owner,
                LocalName::Specialized(..)
                | LocalName::Synthetic(_)
                | LocalName::Unqualified(_) => {
                    return Err(ls
                        .name_token
                        .error("numeric literals must be datatype members"));
                }
            };
            if self.bindings.get_type_for_name(class_name) != Some(&acorn_type) {
                return Err(type_source.error("numeric class variables must be the class type"));
            }
        }
        for claim in self.prepare_local_goals(goals, receiver_params, &ls.name_token)? {
            self.push_node(Node::claim(project, self, claim));
        }
        // A direct alias of a closed constant needs no class arguments. Keep
        // all formals on real definitions, including phantom parameters.
        let closed_alias = value
            .as_ref()
            .is_some_and(|v| v.simple_constant_name().is_some() && !v.has_arbitrary());
        if !receiver_params.is_empty() && !closed_alias {
            let constant_type = acorn_type.genericize(receiver_params);
            let definition = value.map(|v| v.genericize(receiver_params));
            if constant_type.has_arbitrary()
                || definition.as_ref().is_some_and(AcornValue::has_arbitrary)
            {
                return Err(ls
                    .name_token
                    .error("generic member cannot capture arbitrary types"));
            }
            self.define_constant(
                project,
                constant_name,
                receiver_params.to_vec(),
                constant_type,
                definition,
                range,
            )
            .map_err(|message| ls.name_token.error(&message))?;
            return Ok(());
        }
        if let Some(value) = &value {
            if let Some(canonical_name) = value.simple_constant_name() {
                // 'let x = y' creates an alias for y, not a new constant.
                if matches!(&constant_name, LocalName::Instance(..)) {
                    self.bindings.add_checked_instance_alias(
                        &constant_name,
                        canonical_name.clone(),
                        PotentialValue::Resolved(value.clone()),
                    );
                } else {
                    self.bindings.add_alias_named(
                        &constant_name,
                        canonical_name.clone(),
                        PotentialValue::Resolved(value.clone()),
                    );
                }
                self.bindings
                    .definition_ranges
                    .insert(constant_name.clone(), range);
                return Ok(());
            }
        }

        self.define_constant(project, constant_name, vec![], acorn_type, value, range)
            .map_err(|message| ls.name_token.error(&message))?;
        Ok(())
    }

    /// Adds a "define" statement to the environment, that may be within a class block.
    pub(super) fn add_define_statement(
        &mut self,
        project: &Project,
        defined_name: DefinedName,
        self_type: Option<&AcornType>,
        receiver_params: &[TypeParam],
        ds: &DefineStatement,
        range: Range,
    ) -> elaboration::Result<()> {
        let constant_name = self
            .declaration_identity(defined_name)
            .map_err(|message| ds.name_token.error(message))?;
        self.bindings
            .definition_targets
            .insert(constant_name.clone(), ds.name_token.range());
        ds.name_token.check_not_reserved()?;
        match self_type {
            Some(AcornType::Data(..)) if constant_name.is_qualified() => {}
            Some(AcornType::Arbitrary(param))
                if receiver_params == std::slice::from_ref(param)
                && param.typeclass.as_ref().is_some_and(|class| {
                    matches!(&constant_name, LocalName::Attribute(owner, _) if owner == &class.name)
                }) => {}
            None if !constant_name.is_qualified() => {}
            _ => return Err(ds.name_token.error("expected a datatype or its bounded representative as receiver")),
        }
        let name = constant_name.to_string();
        if self.bindings.constant_name_in_use(&constant_name) {
            return Err(ds.name_token.error(&format!(
                "function name '{}' already defined in this scope",
                name
            )));
        }

        if self_type.is_some() && ds.args.is_empty() {
            return Err(ds
                .name_token
                .error("a member function must have a 'self' argument"));
        }

        // Calculate the function value
        let goals: super::super::super::stack::LocalGoals = Default::default();
        let (param_names, _, arg_types, unbound_value, value_type) =
            self.bindings.clone().evaluate_scoped_value_in_scope(
                receiver_params,
                &ds.type_params,
                &ds.args,
                Some(&ds.return_type),
                &ds.return_value,
                self_type,
                Some(GlobalName::new(self.module_id, constant_name.clone())),
                false,
                project,
                Some(&mut self.token_map),
                Some(goals.clone()),
            )?;

        if let Some(receiver_type) = self_type {
            if &arg_types[0] != receiver_type {
                return Err(ds.args[0].token().error("self must be the class type"));
            }

            if ds.name_token.text() == "read" {
                if arg_types.len() != 2
                    || &arg_types[1] != receiver_type
                    || &value_type != receiver_type
                {
                    return Err(ds.name_token.error(&format!(
                        "{}.read should be type ({}, {}) -> {}",
                        receiver_type, receiver_type, receiver_type, receiver_type
                    )));
                }
            }
        }

        let (mut constant_type, mut definition) = match unbound_value {
            Some(value) => {
                let definition = AcornValue::lambda(arg_types, value);
                (definition.get_type(), Some(definition))
            }
            None => (AcornType::declaration(arg_types, value_type), None),
        };
        let param_names = if receiver_params.is_empty() {
            param_names
        } else {
            // Only the class's declared fixed types become generic. Outer proof types
            // must remain fixed and are rejected if this declaration would capture them.
            constant_type = constant_type.genericize(receiver_params);
            definition = definition.map(|value| value.genericize(receiver_params));
            if constant_type.has_arbitrary()
                || definition.as_ref().is_some_and(AcornValue::has_arbitrary)
            {
                return Err(ds
                    .name_token
                    .error("generic member cannot capture arbitrary types"));
            }
            let mut all = receiver_params.to_vec();
            all.extend(param_names);
            all
        };
        let obligations = self.prepare_local_goals(goals, receiver_params, &ds.name_token)?;
        if let Some(body) = &definition {
            self.bindings
                .validate_references_in(body, Some((&constant_name, &param_names, &constant_type)))
                .map_err(|message| ds.name_token.error(&message))?;
        }
        for claim in obligations {
            self.push_node(Node::claim(project, self, claim));
        }
        self.define_constant(
            project,
            constant_name.clone(),
            param_names,
            constant_type,
            definition,
            range,
        )
        .map_err(|message| ds.name_token.error(&message))?;
        Ok(())
    }
}
