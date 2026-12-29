//! Elaborate definitions confined to an expression block.
use super::*;
use crate::statement::{Statement, StatementInfo};

// A candidate is only a way to instantiate the condition. Always check
// the full condition, including conjuncts unrelated to the chosen value.
fn witness_expression<'a>(expr: &'a Expression, name: &str) -> Option<&'a Expression> {
    let named = |v: &Expression| matches!(v,Expression::Singleton(t) if t.text()==name);
    match expr {
        Expression::Binary(a, op, b) if op.token_type == TokenType::Equals && named(a) => Some(b),
        Expression::Binary(a, op, b) if op.token_type == TokenType::Equals && named(b) => Some(a),
        Expression::Binary(a, op, b) if op.token_type == TokenType::And => {
            witness_expression(a, name).or_else(|| witness_expression(b, name))
        }
        Expression::Grouping(_, e, _) => witness_expression(e, name),
        _ => None,
    }
}

impl Evaluator<'_> {
    fn local_satisfy(
        &self,
        stack: &mut Stack,
        statement: &Statement,
        spec: &crate::statement::VariableSatisfyStatement,
    ) -> elaboration::Result<()> {
        let [Declaration::Typed(name, domain)] = spec.declarations.as_slice() else {
            return Err(statement.error("expected one typed local witness"));
        };
        if !spec.type_params.is_empty() {
            return Err(statement.error("local witnesses cannot have type parameters"));
        }
        self.check_local_name(stack, name)?;
        let ty = self.type_in_stack(stack, domain)?;
        let candidate = if let Some(expression) = witness_expression(&spec.condition, name.text()) {
            self.evaluate_value_with_stack(stack, expression, Some(&ty))?
        } else {
            if let Some(candidate) = self.bindings.find_inhabitant(&ty) {
                candidate
            } else if stack.in_dead_branch() {
                // Type-check the unreachable result under a binder, never a
                // constant. The caller erases this entire alternative.
                self.local_proof(stack, &spec.proof)?;
                stack.insert(name.to_string(), ty);
                let condition =
                    self.evaluate_value_with_stack(stack, &spec.condition, Some(&AcornType::Bool))?;
                return stack.require(statement, condition);
            } else {
                return Err(name.error("no concrete witness for this local condition"));
            }
        };
        candidate.check_type(Some(&ty), name)?;
        self.local_proof(stack, &spec.proof)?;
        stack.bind_local(name.to_string(), candidate);
        let condition =
            self.evaluate_value_with_stack(stack, &spec.condition, Some(&AcornType::Bool))?;
        // Outside a definition there is no place to export a new
        // obligation. A checked inhabitant with the literal condition
        // true needs no assumptions, even in a theorem or scrutinee.
        if !stack.accepts_proofs() && condition == AcornValue::Bool(true) && spec.proof.is_none() {
            return Ok(());
        }
        stack.require(statement, condition)
    }

    fn check_local_name(&self, stack: &Stack, token: &Token) -> elaboration::Result<()> {
        token.check_not_reserved()?;
        self.bindings
            .check_unqualified_name_available(token.text(), token)?;
        if stack.contains(token.text()) {
            return Err(token.error("local name is already bound"));
        }
        Ok(())
    }

    fn local_proof(
        &self,
        stack: &mut Stack,
        body: &Option<crate::statement::Body>,
    ) -> elaboration::Result<()> {
        if let Some(body) = body {
            for line in &body.statements {
                let StatementInfo::Claim(claim) = &line.statement else {
                    return Err(line.error("expected a proof claim"));
                };
                let value =
                    self.evaluate_value_with_stack(stack, &claim.claim, Some(&AcornType::Bool))?;
                let value = if self.bindings.is_citation(&value, self.project) {
                    self.bindings
                        .expand_citation(
                            &value,
                            self.project,
                            stack
                                .depth()
                                .ok_or_else(|| line.error("too many arguments"))?,
                        )
                        .ok_or_else(|| line.error("cannot instantiate local citation"))?
                } else {
                    value
                };
                stack.require(line, value)?;
            }
        }
        Ok(())
    }

    fn local_pattern(
        &self,
        stack: &mut Stack,
        statement: &Statement,
        ds: &crate::statement::DestructuringStatement,
    ) -> elaboration::Result<()> {
        if ds.body.is_some() {
            return Err(statement.error("unexpected proof on a local pattern"));
        }
        let value = self.evaluate_value_with_stack(stack, &ds.value, None)?;
        let head = match self.evaluate_potential_value(stack, &ds.function, None)? {
            PotentialValue::Resolved(f) => f,
            PotentialValue::Unresolved(d) => super::super::inference::InferenceEngine::new(
                self.bindings,
            )
            .resolve_pattern(d, &value.get_type(), &ds.function, &ds.value)?,
        };
        let concrete = stack.matched_value(&value).unwrap_or(value);
        let AcornValue::Application(app) = concrete else {
            return Err(ds.value.error("expected a constructed value"));
        };
        if *app.function != head || app.args.len() != ds.args.len() {
            return Err(statement.error("the value does not match the local pattern"));
        }
        for (arg, value) in ds.args.iter().zip(app.args) {
            self.check_local_name(stack, arg)?;
            stack.bind_local(arg.to_string(), value);
        }
        Ok(())
    }

    pub(super) fn evaluate_local(
        &self,
        stack: &mut Stack,
        statement: &Statement,
    ) -> elaboration::Result<()> {
        if let StatementInfo::VariableSatisfy(spec) = &statement.statement {
            return self.local_satisfy(stack, statement, spec);
        }
        if let StatementInfo::Destructure(ds) = &statement.statement {
            return self.local_pattern(stack, statement, ds);
        }
        let StatementInfo::Let(binding) = &statement.statement else {
            return Err(statement.error("unsupported local declaration"));
        };
        if !binding.type_params.is_empty() {
            return Err(statement.error("local definitions must be monomorphic"));
        }
        self.check_local_name(stack, &binding.name_token)?;
        let ty = binding
            .type_expr
            .as_ref()
            .map(|expr| self.type_in_stack(stack, expr))
            .transpose()?;
        let value = match &binding.value {
            Expression::Unary(op, operand) if op.token_type == TokenType::Transport => {
                let target = ty
                    .as_ref()
                    .ok_or_else(|| op.error("transport requires an explicit type"))?;
                let input = self.evaluate_value_with_stack(stack, operand, None)?;
                let mut goals = vec![];
                let level = stack
                    .depth()
                    .ok_or_else(|| op.error("too many transport arguments"))?;
                let value = self.transport(input, target, op, level, &mut goals, 0)?;
                self.local_proof(stack, &binding.proof)?;
                for goal in goals {
                    stack.require(statement, goal)?;
                }
                value
            }
            _ if binding.proof.is_some() => {
                return Err(statement.error("a plain local binding needs no proof"))
            }
            _ => self.evaluate_value_with_stack(stack, &binding.value, ty.as_ref())?,
        };
        stack.bind_local(binding.name_token.to_string(), value);
        Ok(())
    }
}
