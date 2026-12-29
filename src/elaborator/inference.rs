//! Type inference is local to a single call. Never reuse a substitution
//! across operands or transfer an inferred type to another proof scope.
use crate::acorn_type::AcornType;
use crate::acorn_value::AcornValue;
use crate::binding_map::{BindingMap, PotentialValue, UnresolvedConstant};
use crate::elaboration::{self, ErrorSource};
use crate::expression::Expression;
use crate::type_unifier::TypeUnifier;

pub(crate) struct InferenceEngine<'a> {
    bindings: &'a BindingMap,
}

impl<'a> InferenceEngine<'a> {
    pub(crate) fn new(bindings: &'a BindingMap) -> Self {
        Self { bindings }
    }
    pub(crate) fn resolve_pattern(
        &self,
        decl: UnresolvedConstant,
        result: &AcornType,
        pattern: &dyn ErrorSource,
        rhs: &dyn ErrorSource,
    ) -> elaboration::Result<AcornValue> {
        let AcornType::Function(signature) = decl.remaining_type() else {
            return Err(pattern.error("a destructuring pattern needs a function"));
        };
        let mut inference = TypeUnifier::new(self.bindings.proof_scope());
        inference.match_result(&signature.return_type, result, rhs)?;
        inference.resolve_with_inference(decl, vec![], &[], None, pattern)
    }

    pub(crate) fn bind_receiver(
        &self,
        method: UnresolvedConstant,
        receiver: AcornValue,
        source: &dyn ErrorSource,
    ) -> elaboration::Result<PotentialValue> {
        TypeUnifier::new(self.bindings.proof_scope()).bind_receiver(method, receiver, source)
    }

    pub(crate) fn resolve_call(
        &self,
        head: UnresolvedConstant,
        args: Vec<AcornValue>,
        sites: &[&Expression],
        expected: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> elaboration::Result<AcornValue> {
        TypeUnifier::new(self.bindings.proof_scope())
            .resolve_with_inference(head, args, sites, expected, source)
    }

    pub(crate) fn complete_value(
        &self,
        potential: PotentialValue,
        depth: usize,
        expected: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> elaboration::Result<AcornValue> {
        let value = TypeUnifier::new(self.bindings.proof_scope())
            .maybe_resolve_value(potential, expected, source)?
            .value(source)?;
        if depth > 0 && matches!(value, AcornValue::Lambda(..)) {
            if expected.is_some() {
                value.type_at_depth(depth).check_eq(expected, source)?;
            }
        } else {
            value.check_type(expected, source)?;
        }
        Ok(value)
    }
}
