//! Kernel type expressions use the same binary applications as term views.
//! Keep the compact ID in monomorphic terms and expand only at a structural boundary.
use super::{
    closed_type::{ClosedType, ClosedTypeKind, GroundTypeId},
    expression::{Expression, View},
    type_store::TypeStore,
};
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum TypeAtom {
    Ground(GroundTypeId),
}
pub type TypeExpression = Expression<TypeAtom>;
pub type TypeView<'a> = View<'a, TypeAtom>;

impl TypeStore {
    pub fn type_expression(&self, ty: ClosedType) -> Result<TypeExpression, &'static str> {
        fn build(
            store: &TypeStore,
            ty: ClosedType,
            depth: usize,
        ) -> Result<TypeExpression, &'static str> {
            if depth > 256 {
                return Err("type nesting limit");
            }
            match store.closed_type(ty).ok_or("unknown type")? {
                ClosedTypeKind::Ground(id) => Ok(Expression::atom(TypeAtom::Ground(*id))),
                ClosedTypeKind::Pi { input, output } => {
                    build(store, *input, depth + 1)?.pi(build(store, *output, depth + 1)?)
                }
                ClosedTypeKind::Application {
                    constructor,
                    arguments,
                } => {
                    let mut out = Expression::atom(TypeAtom::Ground(*constructor));
                    for arg in arguments {
                        out = out.apply(build(store, *arg, depth + 1)?)?;
                    }
                    Ok(out)
                }
            }
        }
        build(self, ty, 0)
    }
}
#[test]
fn closed_handles_expand_through_the_declaring_store() {
    use crate::{acorn_type::AcornType, term::BOOL};
    let mut k = TypeStore::new();
    let f = k.add_type(&AcornType::functional(
        vec![AcornType::Bool],
        AcornType::Bool,
    ));
    let e = k.type_expression(f).unwrap();
    let b = k.type_expression(BOOL).unwrap();
    assert_eq!(e.view().split_pi(), Some((b.view(), b.view())));
    assert!(k.type_expression(ClosedType::MAX).is_err());
}
