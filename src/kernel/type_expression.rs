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
    assert_eq!(k.resolve_expression(e.view()), Ok(f));
    assert_eq!(e.view().split_pi(), Some((b.view(), b.view())));
    assert!(k.type_expression(ClosedType::MAX).is_err());
}

impl<'a> TypeView<'a> {
    /// Distinguish a parameterized type from its bare constructor.
    pub fn as_application(self) -> Option<(GroundTypeId, Vec<Self>)> {
        self.split_application()?;
        let (head, args) = self.spine();
        match head.atom()? {
            TypeAtom::Ground(id) => Some((id, args)),
        }
    }
}
#[test]
fn constructor_arguments_include_arrows_and_nested_types() {
    use crate::{
        acorn_type::{AcornType, Datatype},
        module::ModuleId,
        term::BOOL,
    };
    let mut k = TypeStore::new();
    let pair = Datatype::new(ModuleId(8), "Pair".into());
    let f = AcornType::functional(vec![AcornType::Bool], AcornType::Bool);
    let inner = AcornType::Data(pair.clone(), vec![AcornType::Bool, f]);
    let ty = k.add_type(&AcornType::Data(pair.clone(), vec![inner, AcornType::Bool]));
    let e = k.type_expression(ty).unwrap();
    assert_eq!(k.resolve_expression(e.view()), Ok(ty));
    let (head, args) = e.view().as_application().unwrap();
    assert_eq!(Some(head), k.datatype_to_ground_id(&pair));
    assert_eq!(args[1], k.type_expression(BOOL).unwrap().view());
    let (nested, children) = args[0].as_application().unwrap();
    assert_eq!(head, nested);
    assert!(children[1].split_pi().is_some());
}

impl TypeStore {
    /// Resolve a checked expression without registering a missing declaration.
    pub fn resolve_expression(&self, view: TypeView<'_>) -> Result<ClosedType, &'static str> {
        fn resolve(
            store: &TypeStore,
            v: TypeView<'_>,
            depth: usize,
        ) -> Result<ClosedType, &'static str> {
            use crate::acorn_type::AcornType;
            if depth > 256 {
                return Err("type nesting limit");
            }
            if let Some(TypeAtom::Ground(g)) = v.atom() {
                return store
                    .get_ground_type_id(g.to_closed_type())
                    .filter(|id| *id == g)
                    .map(GroundTypeId::to_closed_type)
                    .ok_or("unknown ground type");
            }
            let child = |c| resolve(store, c, depth + 1).map(|t| store.get_type(t).clone());
            let ty = if let Some((input, output)) = v.split_pi() {
                AcornType::functional(vec![child(input)?], child(output)?)
            } else {
                let (head, args) = v.as_application().ok_or("invalid type constructor")?;
                let Some(AcornType::Data(data, empty)) = store.try_get_type(head.to_closed_type())
                else {
                    return Err("unknown type constructor");
                };
                if !empty.is_empty() {
                    return Err("expected bare constructor");
                }
                AcornType::Data(
                    data.clone(),
                    args.into_iter().map(child).collect::<Result<_, _>>()?,
                )
            };
            store
                .get_closed_type(&ty)
                .map_err(|_| "unregistered type expression")
        }
        resolve(self, view, 0)
    }
}

impl TypeExpression {
    pub fn boolean() -> Self {
        Self::atom(TypeAtom::Ground(super::closed_type::GROUND_BOOL))
    }
    pub fn empty() -> Self {
        Self::atom(TypeAtom::Ground(super::closed_type::GROUND_EMPTY))
    }
}
#[test]
fn builtin_expressions_use_standard_declarations() {
    let store = TypeStore::new();
    assert_eq!(
        store.resolve_expression(TypeExpression::boolean().view()),
        Ok(ClosedType::bool())
    );
    assert_eq!(
        store.resolve_expression(TypeExpression::empty().view()),
        Ok(ClosedType::empty())
    );
}
