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
        expected: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> elaboration::Result<AcornValue> {
        let value = TypeUnifier::new(self.bindings.proof_scope())
            .maybe_resolve_value(potential, expected, source)?
            .value(source)?;
        value.check_type(expected, source)?;
        Ok(value)
    }
}
