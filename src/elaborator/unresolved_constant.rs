use crate::acorn_type::{AcornType, TypeParam};
use crate::acorn_value::AcornValue;
use crate::elaboration::{self, ErrorSource};
use crate::names::GlobalName;
use crate::type_unifier::TypeclassRegistry;

/// A declaration awaiting a complete set of type arguments.
#[derive(Clone, Debug, PartialEq)]
pub struct UnresolvedConstant {
    name: GlobalName,
    /// Complete formal parameters remain in declaration order, including phantom bounds.
    pub(crate) params: Vec<TypeParam>,
    pub(crate) generic_type: AcornType,
    /// Leading value parameters written in brackets in the declaration.
    pub(crate) value_params: usize,
    // Defer the receiver value with the complete declaration. Later arguments
    // and the expected result may supply types absent from the receiver.
    pub(crate) receiver: Option<Box<AcornValue>>,
}

impl UnresolvedConstant {
    pub(crate) fn new(name: GlobalName, params: Vec<TypeParam>, generic_type: AcornType) -> Self {
        Self {
            name,
            params,
            generic_type,
            receiver: None,
            value_params: 0,
        }
    }

    pub(crate) fn remaining_type(&self) -> AcornType {
        if let (Some(receiver), AcornType::Function(ft)) = (&self.receiver, &self.generic_type) {
            return ft.result_for(std::slice::from_ref(receiver.as_ref()));
        }
        self.generic_type.clone()
    }

    /// Borrow the same canonical identity before and after specialization.
    pub(crate) fn global_name(&self) -> &GlobalName {
        &self.name
    }

    /// Keep every declared formal as a variable, including bounds and phantom parameters.
    pub fn to_generic_value(self) -> AcornValue {
        let params = self.params.into_iter().map(AcornType::Variable).collect();
        let head = AcornValue::constant_named(self.name, params, self.generic_type);
        match self.receiver {
            Some(receiver) => AcornValue::apply(head, vec![*receiver]),
            None => head,
        }
    }

    /// Keep the declaration available as the source of parameter order and
    /// effective type, including arguments absent from the result.
    pub fn instantiate_type(&self, actuals: &[AcornType]) -> Option<AcornType> {
        if actuals.len() != self.params.len() {
            return None;
        }
        let substitutions = self
            .params
            .iter()
            .zip(actuals)
            .map(|(p, a)| (p.name.clone(), a.clone()))
            .collect::<Vec<_>>();
        Some(self.generic_type.instantiate(&substitutions))
    }
    pub fn describes(&self, c: &crate::acorn_value::ConstantInstance) -> bool {
        self.global_name() == c.global_name()
            && self.instantiate_type(&c.params).as_ref() == Some(&c.instance_type)
    }
    /// Check arity and the captured proof scope before substituting any argument.
    pub(crate) fn resolve(
        &self,
        source: &dyn ErrorSource,
        actuals: Vec<AcornType>,
        registry: &dyn TypeclassRegistry,
    ) -> elaboration::Result<AcornValue> {
        if actuals.len() != self.params.len() {
            return Err(source.error(&format!(
                "expected {} type parameters, but got {}",
                self.params.len(),
                actuals.len()
            )));
        }
        for (formal, actual) in self.params.iter().zip(&actuals) {
            if !formal.accepts_using(actual, registry) {
                return Err(source.error(&format!(
                    "type argument {} does not satisfy the class bound on {}",
                    actual, formal.name
                )));
            }
        }
        let instance_type = self
            .instantiate_type(&actuals)
            .ok_or_else(|| source.error("incorrect number of type arguments"))?;
        let head = AcornValue::constant_named(self.global_name().clone(), actuals, instance_type);
        match &self.receiver {
            Some(receiver) => head.check_apply(vec![*receiver.clone()], None, source),
            None => Ok(head),
        }
    }
}

impl std::fmt::Display for UnresolvedConstant {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.name)?;
        if !self.params.is_empty() {
            write!(f, "[")?;
            for (i, param) in self.params.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{}", param.name)?;
            }
            write!(f, "]")?;
        }
        if let Some(receiver) = &self.receiver {
            write!(f, "({receiver})")?;
        }
        Ok(())
    }
}

#[test]
fn declaration_recovers_a_result_even_with_a_phantom_first_parameter() {
    use crate::{acorn_value::ConstantInstance, module::ModuleId, names::LocalName};
    let first = TypeParam::unconstrained("T");
    let second = TypeParam::unconstrained("U");
    let name = GlobalName::new(ModuleId(4), LocalName::unqualified("f"));
    let decl = UnresolvedConstant::new(
        name.clone(),
        vec![first, second.clone()],
        AcornType::Variable(second),
    );
    let mut c = ConstantInstance {
        name,
        params: vec![AcornType::Empty, AcornType::Bool],
        instance_type: AcornType::Bool,
    };
    assert!(decl.describes(&c));
    c.params.swap(0, 1);
    assert!(!decl.describes(&c));
    c.params.pop();
    assert!(!decl.describes(&c));
}
