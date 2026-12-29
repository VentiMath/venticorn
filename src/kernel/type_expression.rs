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
    Universe,
    /// A class restriction on a type binder.
    Class(super::type_store::TypeclassId),
    /// Relative index, counting outwards from the innermost Pi.
    Bound(u16),
    /// A value argument in a family such as Fin[n]. The domain is checked
    /// against the family declaration before a match can bind the argument.
    IndexVariable(u16, ClosedType),
    Index(super::symbol::Symbol, ClosedType),
    Variable(u16),
    /// A free type parameter with a required instance in the captured proof scope.
    Constrained(u16, super::type_store::TypeclassId),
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
            _ => None,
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

impl TypeExpression {
    pub fn universe() -> Self {
        Self::atom(TypeAtom::Universe)
    }
}
impl TypeStore {
    pub fn constructor_kind(&self, id: GroundTypeId) -> Result<TypeExpression, &'static str> {
        let arity = self.constructor_arity(id).ok_or("unknown constructor")?;
        if arity > u8::MAX as usize {
            return Err("constructor arity too large");
        }
        let mut result = TypeExpression::universe();
        for _ in 0..arity {
            result = TypeExpression::universe().pi(result)?;
        }
        Ok(result)
    }
    /// Require a fully applied type in a term annotation.
    pub fn check_type_expression(&self, v: TypeView<'_>) -> Result<(), &'static str> {
        let mut parameters = std::collections::HashMap::new();
        let mut work = vec![(v, 0u16)];
        let mut binders = Vec::new();
        let mut indices = std::collections::HashMap::new();
        while let Some((t, depth)) = work.pop() {
            binders.truncate(usize::from(depth));
            if let Some((input, output)) = t.split_pi() {
                let is_type = match input.atom() {
                    Some(TypeAtom::Universe) => true,
                    Some(TypeAtom::Class(c)) => {
                        self.get_typeclass(c).ok_or("unknown class binder")?;
                        true
                    }
                    _ => false,
                };
                binders.push(is_type);
                // Check the output before popping its binder to check the input.
                if !is_type {
                    work.push((input, depth));
                }
                work.push((output, depth.checked_add(1).ok_or("too many binders")?));
                continue;
            }
            if let Some(TypeAtom::Bound(i)) = t.atom() {
                if !binders.iter().rev().nth(i.into()).copied().unwrap_or(false) {
                    return Err("unbound or non-type reference");
                }
                continue;
            }
            if matches!(t.atom(), Some(TypeAtom::IndexVariable(..))) {
                return Err("value index used as type");
            }
            if let Some(i) = t.atom().and_then(TypeAtom::parameter) {
                let bound = t.constraint();
                if bound.is_some_and(|c| self.get_typeclass(c).is_none()) {
                    return Err("unknown typeclass");
                }
                if parameters.insert(i, bound).is_some_and(|p| p != bound) {
                    return Err("inconsistent parameter constraint");
                }
                continue;
            }
            let (head, args) = t.spine();
            let Some(TypeAtom::Ground(g)) = head.atom() else {
                return Err("expected type constructor");
            };
            if self.constructor_arity(g) != Some(args.len()) {
                return Err("unknown type or incorrect arity");
            }
            if let Some(domain) = self.index_domain(g) {
                match args[0].atom() {
                    Some(TypeAtom::IndexVariable(id, ty)) if ty == domain => {
                        if indices
                            .insert(id, domain)
                            .is_some_and(|prev| prev != domain)
                        {
                            return Err("inconsistent value index domain");
                        }
                    }
                    Some(TypeAtom::Index(symbol, ty)) if ty == domain => {
                        if matches!(
                            symbol,
                            super::symbol::Symbol::True | super::symbol::Symbol::False
                        ) && ty != ClosedType::bool()
                        {
                            return Err("truth value requires Bool index");
                        }
                    }
                    _ => return Err("expected a value of the declared index type"),
                }
            } else {
                work.extend(args.into_iter().map(|arg| (arg, depth)));
            }
        }
        Ok(())
    }
}
#[test]
fn check_kinds_before_and_after_saturation() {
    use crate::{acorn_type::Datatype, module::ModuleId};
    let mut k = TypeStore::new();
    let pair = Datatype::new(ModuleId(12), "Pair".into());
    let id = k.declare_constructor(pair.clone(), 2).unwrap();
    assert!(k.declare_constructor(pair, 1).is_err());
    let t = TypeExpression::universe;
    assert_eq!(k.constructor_kind(id), t().pi(t().pi(t()).unwrap()));
    let first = TypeExpression::atom(TypeAtom::Ground(id))
        .apply(TypeExpression::boolean())
        .unwrap();
    assert!(k.check_type_expression(first.view()).is_err());
    let pair = first.apply(TypeExpression::empty()).unwrap();
    assert!(k.check_type_expression(pair.view()).is_ok());
    assert!(k
        .check_type_expression(pair.apply(t()).unwrap().view())
        .is_err());
}

impl TypeExpression {
    /// Type variables range over types, not constructors.
    pub fn variable(index: u16) -> Self {
        Self::atom(TypeAtom::Variable(index))
    }
}
#[test]
fn open_arguments_are_types_but_not_closed_handles() {
    use crate::{acorn_type::Datatype, module::ModuleId};
    let mut kernel = super::kernel_context::KernelContext::new();
    let list = kernel
        .declare_constructor(Datatype::new(ModuleId(2), "List".into()), 1)
        .unwrap();
    let x = TypeExpression::variable(0);
    let open = TypeExpression::atom(TypeAtom::Ground(list))
        .apply(x.clone())
        .unwrap();
    let k = kernel.type_store();
    assert!(k.check_type_expression(open.view()).is_ok());
    assert!(k.resolve_expression(open.view()).is_err());
    assert!(k
        .check_type_expression(x.apply(TypeExpression::empty()).unwrap().view())
        .is_err());
}

impl TypeAtom {
    pub fn parameter(self) -> Option<u16> {
        match self {
            Self::Variable(i) | Self::Constrained(i, _) | Self::IndexVariable(i, _) => Some(i),
            _ => None,
        }
    }
}
impl TypeView<'_> {
    pub fn constraint(self) -> Option<super::type_store::TypeclassId> {
        match self.atom()? {
            TypeAtom::Constrained(_, c) => Some(c),
            _ => None,
        }
    }
}

impl TypeView<'_> {
    pub fn is_boolean(self) -> bool {
        self.atom() == Some(TypeAtom::Ground(super::closed_type::GROUND_BOOL))
    }
    pub fn is_empty_type(self) -> bool {
        self.atom() == Some(TypeAtom::Ground(super::closed_type::GROUND_EMPTY))
    }
    /// Type binders range over types, including class-constrained ones.
    /// They cannot supply the domain of a value quantifier.
    pub(crate) fn is_parameter_kind(self) -> bool {
        self.is_universe() || self.class_symbol().is_some()
    }
    /// A class symbol is a binder domain. A parameter constrained by
    /// the same class is a distinct expression with its own slot.
    pub(crate) fn class_symbol(self) -> Option<super::type_store::TypeclassId> {
        match self.atom()? {
            TypeAtom::Class(id) => Some(id),
            _ => None,
        }
    }
    pub fn is_universe(self) -> bool {
        self.atom() == Some(TypeAtom::Universe)
    }
}
#[test]
fn distinguish_truth_values_proposition_types_and_kinds() {
    let b = TypeExpression::boolean();
    let sort = TypeExpression::universe();
    assert!(b.view().is_boolean());
    assert!(!b.view().is_universe());
    assert!(sort.view().is_universe());
    assert!(sort.view().is_parameter_kind());
    assert!(!TypeExpression::variable(0).view().is_parameter_kind());
    assert!(!b.view().is_parameter_kind());
    assert!(TypeExpression::empty().view().is_empty_type());
    assert!(!b.clone().pi(b).unwrap().view().is_boolean());
    assert!(TypeStore::new().resolve_expression(sort.view()).is_err());
}

impl TypeExpression {
    pub fn bound(i: u16) -> Self {
        Self::atom(TypeAtom::Bound(i))
    }
}
impl TypeView<'_> {
    /// Does the expression depend on a binder outside its own subtree?
    pub fn has_external_binder(self) -> bool {
        let mut pending = vec![(self, 0usize)];
        while let Some((t, depth)) = pending.pop() {
            if let Some(TypeAtom::Bound(i)) = t.atom() {
                if usize::from(i) >= depth {
                    return true;
                }
            } else if let Some((a, b)) = t.split_pi() {
                pending.extend([(a, depth), (b, depth + 1)]);
            } else if let Some((a, b)) = t.split_application() {
                pending.extend([(a, depth), (b, depth)]);
            }
        }
        false
    }
}
#[test]
fn a_dependent_identity_binds_only_its_own_type_variable() {
    let store = TypeStore::new();
    let b = TypeExpression::bound;
    let body = b(0).pi(b(1)).unwrap();
    assert!(body.view().has_external_binder());
    let id = TypeExpression::universe().pi(body).unwrap();
    assert!(!id.view().has_external_binder());
    assert!(store.check_type_expression(id.view()).is_ok());
    for bad in [
        b(0),
        TypeExpression::boolean().pi(b(0)).unwrap(),
        TypeExpression::universe().pi(b(1)).unwrap(),
        TypeExpression::atom(TypeAtom::IndexVariable(0, ClosedType::bool())),
    ] {
        assert!(store.check_type_expression(bad.view()).is_err());
    }
}

impl TypeStore {
    /// Bind in declaration order. A later declaration may use earlier parameters.
    pub fn signature(
        &self,
        inputs: Vec<TypeExpression>,
        mut output: TypeExpression,
    ) -> Result<TypeExpression, &'static str> {
        for input in inputs.into_iter().rev() {
            output = input.pi(output)?;
        }
        self.check_type_expression(output.view())?;
        Ok(output)
    }
}
#[test]
fn declare_multiple_binders_with_class_bounds() {
    let mut s = TypeStore::new();
    let class = s.add_typeclass(&crate::acorn_type::Typeclass {
        module_id: crate::module::ModuleId(4),
        name: "Ordered".into(),
    });
    let input = TypeExpression::atom(TypeAtom::Class(class));
    assert!(input.view().is_parameter_kind());
    assert!(!input.view().is_universe());
    let instance = TypeExpression::atom(TypeAtom::Constrained(0, class));
    assert_eq!(input.view().class_symbol(), Some(class));
    assert_eq!(instance.view().class_symbol(), None);
    assert_eq!(instance.view().constraint(), Some(class));
    assert!(!instance.view().is_parameter_kind());
    let b = TypeExpression::bound;
    let sig = s
        .signature(vec![input.clone(), TypeExpression::universe(), b(1)], b(1))
        .unwrap();
    assert_eq!(sig.view().split_pi().unwrap().0, input.view());
    assert!(s.signature(vec![input, b(1)], b(1)).is_err());
}

impl TypeStore {
    /// Build the type of a generic head. Value arguments between the result
    /// and a type parameter count toward its relative binder index.
    pub fn polymorphic_signature(
        &mut self,
        params: &[crate::acorn_type::TypeParam],
        ty: &crate::acorn_type::AcornType,
    ) -> Result<TypeExpression, &'static str> {
        self.lower_signature(params, ty, false)
    }
    fn lower_signature(
        &mut self,
        params: &[crate::acorn_type::TypeParam],
        ty: &crate::acorn_type::AcornType,
        open: bool,
    ) -> Result<TypeExpression, &'static str> {
        use crate::acorn_type::{AcornType as A, TypeParam};
        fn lower(
            k: &mut TypeStore,
            params: &[TypeParam],
            ty: &A,
            depth: usize,
            open: bool,
        ) -> Result<TypeExpression, &'static str> {
            if depth > 256 {
                return Err("signature nesting limit");
            }
            match ty {
                A::Variable(p) if open => k.open_parameter(params, p),
                A::Variable(p) => {
                    let offset = params
                        .iter()
                        .rev()
                        .position(|q| {
                            q.name == p.name
                                && (p.typeclass.is_none() || p.typeclass == q.typeclass)
                        })
                        .ok_or("undeclared type parameter")?;
                    Ok(TypeExpression::bound(
                        u16::try_from(offset + depth).map_err(|_| "too many binders")?,
                    ))
                }
                A::Function(f) => {
                    if f.arg_types.is_empty() {
                        return Err("missing function input");
                    }
                    let mut result =
                        lower(k, params, &f.return_type, depth + f.arg_types.len(), open)?;
                    for (i, t) in f.arg_types.iter().enumerate().rev() {
                        result = lower(k, params, t, depth + i, open)?.pi(result)?;
                    }
                    Ok(result)
                }
                A::Data(data, args) => {
                    let g = k.declare_constructor(data.clone(), args.len())?;
                    let mut result = TypeExpression::atom(TypeAtom::Ground(g));
                    for t in args {
                        result = result.apply(lower(k, params, t, depth, open)?)?;
                    }
                    Ok(result)
                }
                _ => {
                    let id = k.add_type(ty);
                    k.type_expression(id)
                }
            }
        }
        let mut seen = std::collections::HashSet::new();
        let mut inputs = Vec::with_capacity(params.len());
        for p in params {
            if !seen.insert(&p.name) {
                return Err("duplicate parameter");
            }
            if open {
                continue;
            }
            inputs.push(match &p.typeclass {
                None => TypeExpression::universe(),
                Some(c) => TypeExpression::atom(TypeAtom::Class(self.add_typeclass(c))),
            });
        }
        let output = lower(self, params, ty, 0, open)?;
        if open {
            return Ok(output);
        }
        self.signature(inputs, output)
    }

    /// Eliminate one outer type binder without capturing intervening binders.
    pub fn specialize_signature(
        &self,
        signature: TypeView<'_>,
        arg: TypeView<'_>,
    ) -> Result<TypeExpression, &'static str> {
        self.check_type_expression(signature)?;
        self.check_type_expression(arg)?;
        let (kind, body) = signature.split_pi().ok_or("expected type binder")?;
        match kind.atom() {
            Some(TypeAtom::Universe) => (),
            Some(TypeAtom::Class(c)) => match arg.atom() {
                Some(TypeAtom::Ground(id)) if self.is_instance_of(id, c) => (),
                Some(TypeAtom::Constrained(_, d)) if c == d || self.typeclass_extends(d, c) => (),
                _ => return Err("missing class evidence"),
            },
            _ => return Err("expected a type-level argument"),
        }
        fn substitute(
            t: TypeView<'_>,
            arg: TypeView<'_>,
            depth: u16,
            nesting: usize,
        ) -> Result<TypeExpression, &'static str> {
            if nesting > 256 {
                return Err("signature nesting limit");
            }
            if let Some((x, y)) = t.split_pi() {
                return substitute(x, arg, depth, nesting + 1)?.pi(substitute(
                    y,
                    arg,
                    depth + 1,
                    nesting + 1,
                )?);
            }
            if let Some((f, x)) = t.split_application() {
                return substitute(f, arg, depth, nesting + 1)?.apply(substitute(
                    x,
                    arg,
                    depth,
                    nesting + 1,
                )?);
            }
            let atom = t.atom().ok_or("expected atom")?;
            if let TypeAtom::Bound(i) = atom {
                if i == depth {
                    return TypeExpression::from_components(arg.components().to_vec());
                }
                if i > depth {
                    return Ok(TypeExpression::bound(i - 1));
                }
            }
            Ok(TypeExpression::atom(atom))
        }
        let result = substitute(body, arg, 0, 0)?;
        self.check_type_expression(result.view())?;
        Ok(result)
    }
}
#[test]
fn polymorphic_identity_specializes_to_a_closed_arrow() {
    use crate::acorn_type::{AcornType as A, TypeParam};
    let mut k = TypeStore::new();
    let p = TypeParam::unconstrained("T");
    let t = A::Variable(p.clone());
    let f = A::functional(vec![t.clone()], t);
    let s = k.polymorphic_signature(&[p], &f).unwrap();
    let b = TypeExpression::boolean();
    assert_eq!(k.specialize_signature(s.view(), b.view()), b.clone().pi(b));
    assert!(k.polymorphic_signature(&[], &f).is_err());
}

#[test]
fn a_phantom_type_argument_does_not_become_a_value_parameter() {
    use crate::acorn_type::{AcornType, TypeParam};
    let mut k = TypeStore::new();
    let f = k
        .polymorphic_signature(&[TypeParam::unconstrained("T")], &AcornType::Bool)
        .unwrap();
    let b = TypeExpression::boolean();
    let result = k.specialize_signature(f.view(), b.view()).unwrap();
    assert_eq!(k.resolve_expression(result.view()), Ok(ClosedType::bool()));
    assert!(k.specialize_signature(result.view(), b.view()).is_err());
}

#[test]
fn specialization_counts_nested_value_and_type_binders() {
    use crate::acorn_type::{AcornType as A, TypeParam};
    let mut store = TypeStore::new();
    let (x, y) = (TypeParam::unconstrained("T"), TypeParam::unconstrained("U"));
    let t = A::Variable(x.clone());
    let u = A::Variable(y.clone());
    let swap = A::functional(vec![u, t.clone()], t);
    let sig = store.polymorphic_signature(&[x, y], &swap).unwrap();
    let b = TypeExpression::boolean();
    let pred = b.clone().pi(b.clone()).unwrap();
    let once = store.specialize_signature(sig.view(), pred.view()).unwrap();
    let twice = store.specialize_signature(once.view(), b.view()).unwrap();
    assert_eq!(twice, b.pi(pred.clone().pi(pred).unwrap()).unwrap());
}

impl TypeStore {
    /// Open a generic signature for matching. Free slots follow declaration
    /// order even when a parameter is phantom or first occurs under an arrow.
    pub fn open_type(
        &mut self,
        params: &[crate::acorn_type::TypeParam],
        ty: &crate::acorn_type::AcornType,
    ) -> Result<TypeExpression, &'static str> {
        let result = self.lower_signature(params, ty, true)?;
        Ok(result)
    }
}
#[test]
fn opening_a_signature_keeps_declaration_slots_and_nested_occurrences() {
    use crate::acorn_type::{AcornType as A, TypeParam};
    let params = [
        TypeParam::unconstrained("x1"),
        TypeParam::unconstrained("T0"),
    ];
    let x = A::Variable(params[1].clone());
    let ty = A::functional(vec![x.clone()], x);
    let mut k = TypeStore::new();
    let expected = TypeExpression::variable(1)
        .pi(TypeExpression::variable(1))
        .unwrap();
    assert_eq!(k.open_type(&params, &ty), Ok(expected));
    assert!(k.open_type(&params[..1], &ty).is_err());
}

impl TypeView<'_> {
    /// Change free slots while leaving relative Pi indices untouched.
    pub fn remap_slots(
        self,
        mut slot: impl FnMut(u16) -> Option<u16>,
    ) -> Result<TypeExpression, &'static str> {
        use super::expression::Component;
        let mut data = self.components().to_vec();
        for part in &mut data {
            if let Component::Atom(
                TypeAtom::Variable(i) | TypeAtom::Constrained(i, _) | TypeAtom::IndexVariable(i, _),
            ) = part
            {
                *i = slot(*i).ok_or("missing slot in type projection")?;
            }
        }
        TypeExpression::from_components(data)
    }
}

#[test]
fn specialize_with_an_arrow_nested_in_a_constructor() {
    use crate::{acorn_type::Datatype, module::ModuleId};
    let mut k = TypeStore::new();
    let g = k
        .declare_constructor(Datatype::new(ModuleId(7), "Box".into()), 1)
        .unwrap();
    let wrap = |arg| {
        TypeExpression::atom(TypeAtom::Ground(g))
            .apply(arg)
            .unwrap()
    };
    let arrow = TypeExpression::boolean()
        .pi(TypeExpression::boolean())
        .unwrap();
    let sig = k
        .signature(
            vec![TypeExpression::universe()],
            wrap(TypeExpression::bound(0)),
        )
        .unwrap();
    assert_eq!(
        k.specialize_signature(sig.view(), arrow.view()),
        Ok(wrap(arrow.clone()))
    );
    let nested = wrap(arrow.clone());
    assert!(k.check_type_expression(nested.view()).is_ok());
    assert!(k
        .check_type_expression(arrow.apply(nested).unwrap().view())
        .is_err());
}

#[cfg(test)]
impl TypeStore {
    /// Read a named binder list and a right-associated arrow for fixtures.
    /// Use the real signature builder to count intervening value binders.
    pub(super) fn test_pi(
        &mut self,
        binders: &str,
        body: &str,
    ) -> Result<TypeExpression, &'static str> {
        use crate::{
            acorn_type::{AcornType as A, TypeParam, Typeclass},
            module::ModuleId,
        };
        let mut params = vec![];
        for item in binders.split(',').filter(|_| !binders.trim().is_empty()) {
            let (name, kind) = item.split_once(':').ok_or("expected name and kind")?;
            if name.trim().is_empty() || kind.trim().is_empty() {
                return Err("empty binder");
            }
            let typeclass = match kind.trim() {
                "Type" => None,
                name => Some(Typeclass {
                    module_id: ModuleId(8),
                    name: name.to_owned(),
                }),
            };
            params.push(TypeParam {
                name: name.trim().to_owned(),
                typeclass,
            });
        }
        let mut types = body
            .split("->")
            .map(|s| match s.trim() {
                "Bool" => Ok(A::Bool),
                name => params
                    .iter()
                    .find(|p| p.name == name)
                    .cloned()
                    .map(A::Variable)
                    .ok_or("unknown type"),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let ret = types.pop().ok_or("missing result")?;
        let ty = if types.is_empty() {
            ret
        } else {
            A::functional(types, ret)
        };
        self.polymorphic_signature(&params, &ty)
    }
}
#[test]
fn named_binders_count_the_intervening_value_arguments() {
    let mut k = TypeStore::new();
    let t = k.test_pi("X: Type, R: Ring", "R -> X -> R").unwrap();
    let (_, t) = t.view().split_pi().unwrap();
    let (class, t) = t.split_pi().unwrap();
    assert!(matches!(class.atom(), Some(TypeAtom::Class(_))));
    let (r, t) = t.split_pi().unwrap();
    let (x, out) = t.split_pi().unwrap();
    assert_eq!(r.atom(), Some(TypeAtom::Bound(0)));
    assert_eq!(x.atom(), Some(TypeAtom::Bound(2)));
    assert_eq!(out.atom(), Some(TypeAtom::Bound(2)));
    assert!(k.test_pi("R: Ring", "X -> R").is_err());
    assert!(k.test_pi("T: Type,T: Type", "T").is_err());
}

impl TypeView<'_> {
    /// Clause variables use free declarations. A function type in a
    /// declaration may bind a type, but an exported clause may not carry
    /// a reference to that binder, even beneath a constructor.
    pub fn contains_bound_reference(self) -> bool {
        self.components()
            .iter()
            .any(|c| matches!(c, super::expression::Component::Atom(TypeAtom::Bound(_))))
    }
}
#[test]
fn distinguish_a_valid_binder_from_a_closed_clause_type() {
    let mut k = TypeStore::new();
    let id = k.test_pi("T: Type", "T -> T").unwrap();
    assert!(id.view().contains_bound_reference());
    assert!(!id.view().has_external_binder());
    let at_bool = k
        .specialize_signature(id.view(), TypeExpression::boolean().view())
        .unwrap();
    assert!(!at_bool.view().contains_bound_reference());
    assert!(!TypeExpression::variable(0)
        .view()
        .contains_bound_reference());
}

impl TypeStore {
    /// Use the declaration to recover omitted bounds. An occurrence can
    /// repeat its declared restriction but cannot introduce a different one.
    pub fn open_parameter(
        &mut self,
        params: &[crate::acorn_type::TypeParam],
        occurrence: &crate::acorn_type::TypeParam,
    ) -> Result<TypeExpression, &'static str> {
        let mut matching = params
            .iter()
            .enumerate()
            .filter(|(_, p)| p.name == occurrence.name);
        let (i, declared) = matching.next().ok_or("undeclared type parameter")?;
        if matching.next().is_some() {
            return Err("duplicate parameter");
        }
        if occurrence.typeclass.is_some() && occurrence.typeclass != declared.typeclass {
            return Err("conflicting class restriction");
        }
        let slot = u16::try_from(i).map_err(|_| "too many parameters")?;
        Ok(match &declared.typeclass {
            Some(c) => TypeExpression::atom(TypeAtom::Constrained(slot, self.add_typeclass(c))),
            None => TypeExpression::variable(slot),
        })
    }
}

#[test]
fn occurrence_bounds_cannot_overwrite_the_declaring_class() {
    use crate::acorn_type::{AcornType, TypeParam, Typeclass};
    let bounded = |m| TypeParam {
        name: "T".into(),
        typeclass: Some(Typeclass {
            module_id: crate::module::ModuleId(m),
            name: "Ordered".into(),
        }),
    };
    let params = [bounded(2)];
    let mut k = TypeStore::new();
    let open = k
        .open_type(&params, &AcornType::Variable(TypeParam::unconstrained("T")))
        .unwrap();
    assert_eq!(
        open.view().constraint(),
        k.get_typeclass_id(params[0].typeclass.as_ref().unwrap())
    );
    assert!(open.view().constraint().is_some());
    assert!(k
        .open_type(&params, &AcornType::Variable(bounded(3)))
        .is_err());
}

#[test]
fn specialization_replaces_bound_slots_but_leaves_free_slots_alone() {
    let store = TypeStore::new();
    let b = TypeExpression::boolean();
    let slot = TypeExpression::variable(0);
    let bound = TypeExpression::universe()
        .pi(TypeExpression::bound(0))
        .unwrap();
    let free = TypeExpression::universe().pi(slot.clone()).unwrap();
    assert_eq!(
        store.specialize_signature(bound.view(), b.view()),
        Ok(b.clone())
    );
    assert_eq!(store.specialize_signature(free.view(), b.view()), Ok(slot));
}

#[test]
fn substituting_a_type_under_a_second_binder_preserves_the_inner_slot() {
    let k = TypeStore::new();
    let outer = TypeExpression::bound(1);
    let inner = TypeExpression::bound(1);
    let sig = TypeExpression::universe()
        .pi(TypeExpression::universe()
            .pi(outer.pi(inner).unwrap())
            .unwrap())
        .unwrap();
    let b = TypeExpression::boolean();
    let f = b.clone().pi(b.clone()).unwrap();
    let one = k.specialize_signature(sig.view(), f.view()).unwrap();
    let two = k.specialize_signature(one.view(), b.view()).unwrap();
    assert_eq!(two, f.pi(b).unwrap());
}

#[test]
fn opening_a_binary_predicate_preserves_every_argument_type() {
    use crate::acorn_type::{AcornType as A, TypeParam};
    let mut k = TypeStore::new();
    let p = TypeParam::unconstrained("T");
    let x = A::Variable(p.clone());
    let binary = A::functional(vec![x.clone(), x.clone()], A::Bool);
    let accepts = A::functional(vec![binary], x);
    let opened = k.open_type(&[p], &accepts).unwrap();
    let v = TypeExpression::variable(0);
    let pred = v
        .clone()
        .pi(v.clone().pi(TypeExpression::boolean()).unwrap())
        .unwrap();
    assert_eq!(opened, pred.pi(v).unwrap());
}

#[test]
fn later_function_arguments_count_every_preceding_binder() {
    use crate::acorn_type::{AcornType as A, TypeParam};
    let mut k = TypeStore::new();
    let params = [TypeParam::unconstrained("T"), TypeParam::unconstrained("U")];
    let t = A::Variable(params[0].clone());
    let u = A::Variable(params[1].clone());
    let binary = A::functional(vec![t.clone(), u.clone()], t.clone());
    let f = A::functional(vec![u, binary, t], A::Bool);
    let signature = k.polymorphic_signature(&params, &f).unwrap();
    let b = TypeExpression::boolean();
    let pred = b.clone().pi(b.clone()).unwrap();
    let first = k
        .specialize_signature(signature.view(), pred.view())
        .unwrap();
    let result = k.specialize_signature(first.view(), b.view()).unwrap();
    let binary = pred
        .clone()
        .pi(b.clone().pi(pred.clone()).unwrap())
        .unwrap();
    let expected = b
        .clone()
        .pi(binary.pi(pred.pi(b).unwrap()).unwrap())
        .unwrap();
    assert_eq!(result, expected);
    assert!(!result.view().contains_bound_reference());
}

#[test]
fn open_type_preserves_order_and_rejects_unused_duplicate_names() {
    use crate::acorn_type::{AcornType as A, TypeParam};
    let x = TypeParam::unconstrained("X");
    let y = TypeParam::unconstrained("Y");
    let mut k = TypeStore::new();
    let ty = A::functional(vec![A::Variable(y.clone())], A::Variable(x.clone()));
    assert_eq!(
        k.open_type(&[x.clone(), y], &ty),
        TypeExpression::variable(1).pi(TypeExpression::variable(0))
    );
    assert!(k.open_type(&[x.clone(), x], &A::Bool).is_err());
}
