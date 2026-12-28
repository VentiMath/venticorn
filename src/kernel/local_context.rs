// Modified for Venticorn.
use serde::{Deserialize, Serialize};

use crate::term::ClosedType;

/// A context stores type information for variables.
/// This is used with thin terms/literals/clauses to track variable types
/// without embedding them in the term structure itself.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub struct LocalContext {
    /// The types of variables, indexed by variable id.
    /// var_types[i] is the type of variable x_i.
    var_types: Vec<ClosedType>,
}

impl LocalContext {
    pub fn new(var_types: Vec<ClosedType>) -> LocalContext {
        LocalContext { var_types }
    }

    /// A homogeneous scope of propositional variables.
    pub fn booleans(count: usize) -> Self {
        Self::new(vec![ClosedType::bool(); count])
    }
    pub fn empty() -> LocalContext {
        LocalContext { var_types: vec![] }
    }

    /// Get the type of a variable by its id.
    pub fn get_var_type(&self, var_id: usize) -> Option<ClosedType> {
        self.var_types.get(var_id).copied()
    }
}

impl LocalContext {
    /// Reconstruct a dense variable scope without guessing types for holes.
    pub fn from_variables(
        vars: impl IntoIterator<Item = (crate::atom::AtomId, ClosedType)>,
    ) -> Result<Self, &'static str> {
        let mut slots = Vec::new();
        for (id, ty) in vars {
            let i = usize::from(id);
            if slots.len() <= i {
                slots.resize(i + 1, None);
            }
            if let Some(prev) = slots[i].replace(ty) {
                if prev != ty {
                    return Err("conflicting variable types");
                }
            }
        }
        slots
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .map(Self::new)
            .ok_or("missing variable type")
    }
}
#[test]
fn infer_scope_in_id_order() {
    use crate::term::{BOOL, EMPTY};
    let scope = LocalContext::from_variables([(1, BOOL), (0, EMPTY), (1, BOOL)]).unwrap();
    assert_eq!(scope.var_types, vec![EMPTY, BOOL]);
    assert!(LocalContext::from_variables([(1, BOOL)]).is_err());
    assert!(LocalContext::from_variables([(0, BOOL), (0, EMPTY)]).is_err());
}

impl LocalContext {
    /// Include heads of applied variables as well as their arguments.
    pub fn from_terms<'a>(
        terms: impl IntoIterator<Item = &'a crate::term::Term>,
    ) -> Result<Self, &'static str> {
        Self::from_variables(terms.into_iter().flat_map(|t| t.iter_vars()))
    }
    pub fn from_literals(literals: &[crate::literal::Literal]) -> Result<Self, &'static str> {
        Self::from_terms(literals.iter().flat_map(|l| [&l.left, &l.right]))
    }
    /// A trace can drop variables and leave holes. These references must
    /// resolve in the original scope, without compacting their indices.
    pub fn check_literals(&self, literals: &[crate::literal::Literal]) -> Result<(), &'static str> {
        for lit in literals {
            for (id, ty) in lit.left.iter_vars().chain(lit.right.iter_vars()) {
                if self.get_var_type(id.into()) != Some(ty) {
                    return Err("inconsistent input variable type");
                }
            }
        }
        Ok(())
    }
}
#[test]
fn a_trace_can_retain_only_its_second_binder() {
    use crate::{
        atom::Atom,
        literal::Literal,
        term::{Term, BOOL},
    };
    let slots = LocalContext::new(vec![BOOL, BOOL]);
    let literals = [Literal::positive(Term::atom(BOOL, Atom::Variable(1)))];
    slots.check_literals(&literals).unwrap();
    assert!(LocalContext::from_literals(&literals).is_err());
    assert!(LocalContext::empty().check_literals(&literals).is_err());
}

impl LocalContext {
    /// Project old slots in first-use order. The projection must be injective.
    pub fn project(&self, ids: &[crate::atom::AtomId]) -> Result<Self, &'static str> {
        let mut used = std::collections::HashSet::with_capacity(ids.len());
        let mut types = Vec::with_capacity(ids.len());
        for &id in ids {
            if !used.insert(id) {
                return Err("duplicate variable in projection");
            }
            types.push(
                self.get_var_type(id.into())
                    .ok_or("missing projected variable")?,
            );
        }
        Ok(Self::new(types))
    }
}

impl LocalContext {
    /// Borrow declarations in binder order, including unused slots.
    pub fn types(&self) -> &[ClosedType] {
        &self.var_types
    }
    pub fn len(&self) -> usize {
        self.var_types.len()
    }
    pub fn is_empty(&self) -> bool {
        self.var_types.is_empty()
    }
    pub fn push_var_type(&mut self, ty: ClosedType) -> Result<crate::atom::AtomId, &'static str> {
        let id =
            crate::atom::AtomId::try_from(self.len()).map_err(|_| "too many bound variables")?;
        self.var_types.push(ty);
        Ok(id)
    }
    pub fn set_var_type(&mut self, id: usize, ty: ClosedType) -> Result<(), &'static str> {
        *self.var_types.get_mut(id).ok_or("missing variable slot")? = ty;
        Ok(())
    }
}

#[test]
fn project_mixed_scopes_in_encounter_order() {
    use crate::term::{ClosedType, BOOL, EMPTY};
    let ctx = LocalContext::new(vec![EMPTY, BOOL, ClosedType::new(2)]);
    assert_eq!(
        ctx.project(&[2, 0]).unwrap().var_types,
        [ClosedType::new(2), EMPTY]
    );
    assert!(ctx.project(&[1, 1]).is_err());
    assert!(ctx.project(&[3]).is_err());
    assert!(ctx.project(&[]).unwrap().is_empty());
}

impl LocalContext {
    /// Borrow the canonical declaration, including the full residual arrow.
    /// A scope stores a single ID per variable, so projections cannot leave
    /// a stale copy of a declaration behind.
    pub fn closed_type<'a>(
        &self,
        slot: usize,
        store: &'a super::type_store::TypeStore,
    ) -> Option<&'a super::closed_type::ClosedTypeKind> {
        store.closed_type(self.get_var_type(slot)?)
    }
    pub(crate) fn validate_in(
        &self,
        store: &super::type_store::TypeStore,
    ) -> Result<(), &'static str> {
        for slot in 0..self.len() {
            self.closed_type(slot, store)
                .ok_or("invalid variable declaration")?;
        }
        Ok(())
    }
}
#[test]
fn a_projected_function_keeps_its_signature() {
    use crate::{acorn_type::AcornType, term::BOOL};
    let mut store = super::type_store::TypeStore::new();
    let f = store.add_type(&AcornType::functional(
        vec![AcornType::Bool],
        AcornType::Bool,
    ));
    let ctx = LocalContext::new(vec![BOOL, f]).project(&[1]).unwrap();
    assert_eq!(
        ctx.closed_type(0, &store).unwrap().as_pi(),
        Some((BOOL, BOOL))
    );
    assert_eq!(ctx.closed_type(1, &store), None);
    assert!(ctx
        .validate_in(&super::type_store::TypeStore::new())
        .is_err());
}

impl LocalContext {
    /// Assign a dense slot to each observed variable in first-use order.
    /// Check every reference before any term is rewritten.
    pub(super) fn variable_projection<'a>(
        &self,
        atoms: impl Iterator<Item = &'a crate::atom::Atom>,
    ) -> Result<(Vec<crate::atom::AtomId>, Self), &'static str> {
        use crate::atom::{Atom, AtomId};
        let mut slots = vec![None; self.len()];
        let mut types = vec![];
        for a in atoms {
            if let Atom::Variable(id) = *a {
                let index = usize::from(id);
                let slot = slots.get_mut(index).ok_or("unbound variable")?;
                if slot.is_none() {
                    *slot = Some(AtomId::try_from(types.len()).map_err(|_| "variable overflow")?);
                    types.push(self.var_types[index]);
                }
            }
        }
        Ok((
            slots.into_iter().map(Option::unwrap_or_default).collect(),
            Self::new(types),
        ))
    }
}

use super::expression::Component;
use super::type_expression::{TypeAtom, TypeExpression, TypeView};

/// Open declarations are indexed in dependency order. A free type variable
/// names an earlier declaration, even when nested under an application.
#[derive(Clone, Debug, Default)]
pub struct SignatureContext(Vec<TypeExpression>);
impl SignatureContext {
    pub fn push(&mut self, ty: TypeExpression) -> Result<u16, &'static str> {
        if ty.view().has_external_binder() {
            return Err("unbound reference in declaration");
        }
        let next = u16::try_from(self.0.len()).map_err(|_| "too many declarations")?;
        for c in ty.view().components() {
            if let Component::Atom(
                TypeAtom::Variable(i) | TypeAtom::Constrained(i, _) | TypeAtom::IndexVariable(i, _),
            ) = c
            {
                if *i >= next {
                    return Err("unbound or forward variable in declaration");
                }
            }
        }
        self.0.push(ty);
        Ok(next)
    }
    pub fn get(&self, id: u16) -> Option<TypeView<'_>> {
        self.0.get(usize::from(id)).map(TypeExpression::view)
    }
}
#[test]
fn declaration_dependencies_must_point_backwards() {
    let mut ctx = SignatureContext::default();
    assert!(ctx.push(TypeExpression::variable(0)).is_err());
    assert_eq!(ctx.push(TypeExpression::universe()), Ok(0));
    let f = |i| {
        TypeExpression::boolean()
            .pi(TypeExpression::variable(i))
            .unwrap()
    };
    assert!(ctx.push(f(2)).is_err());
    assert!(ctx.push(f(1)).is_err());
    assert_eq!(ctx.push(f(0)), Ok(1));
    assert_eq!(ctx.get(1), Some(f(0).view()));
}

impl SignatureContext {
    /// Clause slots cannot refer to a signature's relative type binders.
    pub fn validate_clause(
        &self,
        store: &super::type_store::TypeStore,
    ) -> Result<(), &'static str> {
        self.validate(store)?;
        if self.0.iter().any(|ty| ty.view().contains_bound_reference()) {
            return Err("bound reference in clause context");
        }
        Ok(())
    }
    /// Check the kind of each dependency as well as its position. A free
    /// variable cannot gain or discard a class restriction by changing uses.
    pub fn validate(&self, store: &super::type_store::TypeStore) -> Result<(), &'static str> {
        for (pos, ty) in self.0.iter().enumerate() {
            let v = ty.view();
            match v.atom() {
                Some(TypeAtom::Universe) => continue,
                Some(TypeAtom::Class(c)) => {
                    store.get_typeclass(c).ok_or("unknown class declaration")?;
                    continue;
                }
                _ => store.check_type_expression(v)?,
            }
            for c in v.components() {
                let Component::Atom(a) = *c else {
                    continue;
                };
                let Some(id) = a.parameter() else {
                    continue;
                };
                if usize::from(id) >= pos {
                    return Err("non-earlier declaration");
                }
                let declared = self.get(id).ok_or("missing declaration")?;
                let valid = match a {
                    TypeAtom::Variable(_) => declared.is_universe(),
                    TypeAtom::Constrained(_, class) => declared.class_symbol() == Some(class),
                    TypeAtom::IndexVariable(_, domain) => {
                        store.resolve_expression(declared) == Ok(domain)
                    }
                    _ => false,
                };
                if !valid {
                    return Err("variable kind disagrees with declaration");
                }
            }
        }
        Ok(())
    }
}
#[test]
fn variable_dependencies_require_a_compatible_earlier_declaration() {
    let mut k = super::type_store::TypeStore::new();
    let c = k.add_typeclass(&crate::acorn_type::Typeclass {
        module_id: crate::module::ModuleId(4),
        name: "Ring".into(),
    });
    let mut ctx = SignatureContext::default();
    ctx.push(TypeExpression::atom(TypeAtom::Class(c))).unwrap();
    ctx.push(TypeExpression::atom(TypeAtom::Constrained(0, c)))
        .unwrap();
    assert_eq!(ctx.validate(&k), Ok(()));
    for i in [0, 1] {
        let mut wrong = ctx.clone();
        wrong.push(TypeExpression::variable(i)).unwrap();
        assert!(wrong.validate(&k).is_err());
    }
}

impl SignatureContext {
    /// Retain the transitive dependency closure, numbering each declaration
    /// after its prerequisites. Return the projected slot for every request.
    pub fn project(&self, ids: &[u16]) -> Result<(Self, Vec<u16>), &'static str> {
        let mut dest = Self::default();
        let mut slots = vec![None; self.0.len()];
        let mut output = Vec::with_capacity(ids.len());
        for &id in ids {
            let mut pending = vec![(id, false)];
            while let Some((slot, ready)) = pending.pop() {
                let ty = self.get(slot).ok_or("unknown declaration")?;
                if slots[usize::from(slot)].is_some() {
                    continue;
                }
                if ready {
                    let mapped = ty.remap_slots(|i| slots[usize::from(i)])?;
                    slots[usize::from(slot)] = Some(dest.push(mapped)?);
                } else {
                    pending.push((slot, true));
                    for c in ty.components().iter().rev() {
                        if let Component::Atom(a) = c {
                            if let Some(dep) = a.parameter() {
                                pending.push((dep, false));
                            }
                        }
                    }
                }
            }
            output.push(slots[usize::from(id)].ok_or("missing projected slot")?);
        }
        Ok((dest, output))
    }
}
#[test]
fn projection_keeps_shared_type_dependencies_before_their_uses() {
    let mut ctx = SignatureContext::default();
    ctx.push(TypeExpression::boolean()).unwrap();
    ctx.push(TypeExpression::universe()).unwrap();
    ctx.push(TypeExpression::variable(1)).unwrap();
    let pi = |i| {
        TypeExpression::variable(i)
            .pi(TypeExpression::variable(i))
            .unwrap()
    };
    ctx.push(pi(1)).unwrap();
    let (out, slots) = ctx.project(&[3, 2, 3, 1]).unwrap();
    assert_eq!(slots, [1, 2, 1, 0]);
    assert_eq!(out.get(1), Some(pi(0).view()));
    assert_eq!(out.get(2), Some(TypeExpression::variable(0).view()));
    out.validate(&super::type_store::TypeStore::new()).unwrap();
    assert!(ctx.project(&[4]).is_err());
}

#[test]
fn rejecting_unbound_type_fragments_does_not_allocate_a_slot() {
    let mut ctx = SignatureContext::default();
    assert!(ctx
        .push(
            TypeExpression::boolean()
                .pi(TypeExpression::bound(1))
                .unwrap()
        )
        .is_err());
    assert_eq!(
        ctx.push(
            TypeExpression::universe()
                .pi(TypeExpression::bound(0))
                .unwrap()
        ),
        Ok(0)
    );
}

#[test]
fn a_clause_requires_an_opened_signature() {
    let mut k = super::type_store::TypeStore::new();
    let mut ctx = SignatureContext::default();
    ctx.push(k.test_pi("T: Type", "T -> T").unwrap()).unwrap();
    ctx.validate(&k).unwrap();
    assert!(ctx.validate_clause(&k).is_err());
}

impl SignatureContext {
    /// Number pattern variables in structural order, independent of the
    /// order required by the typing context. Retain the map into that context.
    pub fn pattern_slots(
        &self,
        store: &super::type_store::TypeStore,
        order: &[u16],
    ) -> Result<(Self, Vec<u16>), &'static str> {
        self.validate_clause(store)?;
        let mut seen = std::collections::HashSet::new();
        let first: Vec<_> = order
            .iter()
            .copied()
            .filter(|id| seen.insert(*id))
            .collect();
        self.project(&first)
    }
}
#[test]
fn structural_variables_are_independent_from_declaration_numbers() {
    let k = super::type_store::TypeStore::new();
    let mut ctx = SignatureContext::default();
    ctx.push(TypeExpression::universe()).unwrap();
    ctx.push(TypeExpression::variable(0)).unwrap();
    ctx.push(TypeExpression::boolean()).unwrap();
    let (out, map) = ctx.pattern_slots(&k, &[1, 2, 1]).unwrap();
    assert_eq!(map, [1, 2]);
    out.validate_clause(&k).unwrap();
    let (out, map) = ctx.pattern_slots(&k, &[2, 1, 2]).unwrap();
    assert_eq!(map, [0, 2]);
    assert_eq!(out.get(2), Some(TypeExpression::variable(1).view()));
}

#[test]
fn structural_type_arguments_and_hidden_dependencies_keep_distinct_positions() {
    let mut k = super::type_store::TypeStore::new();
    let c = k.add_typeclass(&crate::acorn_type::Typeclass {
        module_id: crate::module::ModuleId(8),
        name: "Group".into(),
    });
    let mut ctx = SignatureContext::default();
    ctx.push(TypeExpression::universe()).unwrap();
    ctx.push(TypeExpression::atom(TypeAtom::Class(c))).unwrap();
    ctx.push(TypeExpression::variable(0)).unwrap();
    ctx.push(TypeExpression::atom(TypeAtom::Constrained(1, c)))
        .unwrap();
    let (out, map) = ctx.pattern_slots(&k, &[1, 2, 3, 1, 3]).unwrap();
    assert_eq!(map, [0, 2, 3]);
    assert_eq!(out.get(2), Some(TypeExpression::variable(1).view()));
    assert_eq!(out.get(3).unwrap().constraint(), Some(c));
    out.validate_clause(&k).unwrap();
}

#[test]
fn a_rewrite_keeps_the_type_seen_only_in_a_result() {
    let store = super::type_store::TypeStore::new();
    let mut ctx = SignatureContext::default();
    ctx.push(TypeExpression::boolean()).unwrap();
    ctx.push(TypeExpression::universe()).unwrap();
    ctx.push(
        TypeExpression::boolean()
            .pi(TypeExpression::variable(1))
            .unwrap(),
    )
    .unwrap();
    for (order, expected, result) in [([2, 0], [1, 2], 0), ([0, 2], [0, 2], 1)] {
        let (view, map) = ctx.pattern_slots(&store, &order).unwrap();
        assert_eq!(map, expected);
        let f = TypeExpression::boolean()
            .pi(TypeExpression::variable(result))
            .unwrap();
        assert_eq!(
            view.get(map[if order[0] == 2 { 0 } else { 1 }]),
            Some(f.view())
        );
        view.validate_clause(&store).unwrap();
    }
}
