//! Elaborate definitions confined to an expression block.
use super::*;
use crate::statement::{Statement, StatementInfo};

impl Evaluator<'_> {
    fn check_local_name(&self, stack: &Stack, token: &Token) -> elaboration::Result<()> {
        self.bindings
            .check_unqualified_name_available(token.text(), token)?;
        if stack.contains(token.text()) {
            return Err(token.error("local name is already bound"));
        }
        Ok(())
    }

    pub(super) fn evaluate_local(
        &self,
        stack: &mut Stack,
        statement: &Statement,
    ) -> elaboration::Result<()> {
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
        let value = self.evaluate_value_with_stack(stack, &binding.value, ty.as_ref())?;
        stack.bind_local(binding.name_token.to_string(), value);
        Ok(())
    }
}
