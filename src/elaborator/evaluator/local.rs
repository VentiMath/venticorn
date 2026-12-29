//! Elaborate definitions confined to an expression block.
use super::*;
use crate::statement::{Statement, StatementInfo};

impl Evaluator<'_> {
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

    pub(super) fn evaluate_local(
        &self,
        stack: &mut Stack,
        statement: &Statement,
    ) -> elaboration::Result<()> {
        if let StatementInfo::Destructure(ds) = &statement.statement {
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
            let AcornValue::Application(app) = value else {
                return Err(ds.value.error("expected a constructed value"));
            };
            if *app.function != head || app.args.len() != ds.args.len() {
                return Err(statement.error("the value does not match the local pattern"));
            }
            for (arg, value) in ds.args.iter().zip(app.args) {
                self.check_local_name(stack, arg)?;
                stack.bind_local(arg.to_string(), value);
            }
            return Ok(());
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
