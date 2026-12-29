//! Built-ins belong to the higher-order expression layer. They never
//! occupy a user symbol slot or change the ordering of resolution atoms.
use crate::acorn_type::AcornType;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Logic {
    Not,
    And,
    Or,
    Eq,
    Ite,
}
impl Logic {
    /// Only polymorphic operators take a type argument.
    pub fn signature(self, parameter: Option<AcornType>) -> Option<AcornType> {
        use AcornType::Bool;
        let (inputs, result) = match (self, parameter) {
            (Self::Not, None) => (vec![Bool], Bool),
            (Self::And | Self::Or, None) => (vec![Bool, Bool], Bool),
            (Self::Eq, Some(t)) => (vec![t.clone(), t], Bool),
            (Self::Ite, Some(t)) => (vec![Bool, t.clone(), t.clone()], t),
            _ => return None,
        };
        Some(AcornType::functional(inputs, result))
    }
}

#[test]
fn equality_is_homogeneous_and_connectives_are_monomorphic() {
    use AcornType::Bool;
    let ty = Logic::Not.signature(None).unwrap();
    assert_eq!(
        Logic::Eq.signature(Some(ty.clone())),
        Some(AcornType::functional(vec![ty.clone(), ty], Bool))
    );
    assert_eq!(Logic::And.signature(None), Logic::Or.signature(None));
    assert!(Logic::Eq.signature(None).is_none());
    assert!(Logic::Not.signature(Some(Bool)).is_none());
}

#[test]
fn conditionals_preserve_the_branch_type() {
    use AcornType::Bool;
    let ty = Logic::Not.signature(None).unwrap();
    assert_eq!(
        Logic::Ite.signature(Some(ty.clone())),
        Some(AcornType::functional(
            vec![Bool, ty.clone(), ty.clone()],
            ty
        ))
    );
    assert!(Logic::Ite.signature(None).is_none());
}
