//! Scoped substitutions for checked, first-order type expressions.
//! The inputs are borrowed. No kernel IDs or term variables are allocated.
use super::{
    type_expression::{TypeAtom, TypeView},
    type_store::TypeStore,
    unifier::Scope,
};
use std::collections::{HashMap, HashSet};
type Scoped<'a> = (Scope, TypeView<'a>);
type Key = (Scope, u16, bool);

#[derive(Clone)]
pub struct TypeMatch<'k, 'a> {
    store: &'k TypeStore,
    bindings: HashMap<Key, Scoped<'a>>,
}
fn variable((scope, v): Scoped<'_>) -> Option<Key> {
    Some((
        scope,
        v.atom()?.parameter()?,
        matches!(v.atom(), Some(TypeAtom::IndexVariable(..))),
    ))
}
impl<'k, 'a> TypeMatch<'k, 'a> {
    pub fn new(store: &'k TypeStore) -> Self {
        Self {
            store,
            bindings: HashMap::new(),
        }
    }
    fn root(&self, mut t: Scoped<'a>) -> Scoped<'a> {
        while let Some(next) = variable(t).and_then(|key| self.bindings.get(&key)) {
            t = *next;
        }
        t
    }
    fn occurs(&self, key: Key, value: Scoped<'a>) -> bool {
        let mut work = vec![value];
        let mut seen = HashSet::new();
        while let Some((scope, v)) = work.pop() {
            if let Some(k) = variable((scope, v)) {
                if k == key {
                    return true;
                }
                if seen.insert(k) {
                    if let Some(t) = self.bindings.get(&k) {
                        work.push(*t);
                    }
                }
            } else if let Some((l, r)) = v.split_application().or_else(|| v.split_pi()) {
                work.extend([(scope, l), (scope, r)]);
            }
        }
        false
    }
    /// Keep earlier assignments intact if any part of this pair disagrees.
    pub fn unify(&mut self, x: Scoped<'a>, y: Scoped<'a>) -> Result<bool, &'static str> {
        self.store.check_type_expression(x.1)?;
        self.store.check_type_expression(y.1)?;
        let mut trial = self.clone();
        if !trial.solve(x, y, false) {
            return Ok(false);
        }
        self.bindings = trial.bindings;
        Ok(true)
    }
    /// Only variables of the pattern can be assigned in a directional match.
    pub(crate) fn specializes(&mut self, pattern: TypeView<'a>, target: TypeView<'a>) -> bool {
        self.solve((Scope::LEFT, pattern), (Scope::RIGHT, target), true)
    }
    fn permits(&self, src: TypeView<'_>, dst: TypeView<'_>) -> bool {
        if dst.has_external_binder() {
            return false;
        }
        if let Some(TypeAtom::IndexVariable(_, ty)) = src.atom() {
            return matches!(dst.atom(),Some(TypeAtom::Index(_,t)|TypeAtom::IndexVariable(_,t)) if t==ty);
        }
        if matches!(
            dst.atom(),
            Some(TypeAtom::Index(..) | TypeAtom::IndexVariable(..))
        ) {
            return false;
        }
        let Some(bound) = src.constraint() else {
            return true;
        };
        match dst.atom() {
            Some(TypeAtom::Ground(id)) => self.store.is_instance_of(id, bound),
            Some(TypeAtom::Constrained(_, other)) => {
                other == bound || self.store.typeclass_extends(other, bound)
            }
            _ => false,
        }
    }
    fn solve(&mut self, x: Scoped<'a>, y: Scoped<'a>, directional: bool) -> bool {
        let mut pending = vec![(x, y)];
        let mut visited = HashSet::new();
        while let Some((x, y)) = pending.pop() {
            let x = self.root(x);
            let y = self.root(y);
            if x == y || !visited.insert((x, y)) {
                continue;
            }
            let flexible =
                |t| variable(t).filter(|(scope, ..)| !directional || *scope == Scope::LEFT);
            if let Some((k, t)) = flexible(x)
                .filter(|_| self.permits(x.1, y.1))
                .map(|k| (k, y))
                .or_else(|| {
                    flexible(y)
                        .filter(|_| self.permits(y.1, x.1))
                        .map(|k| (k, x))
                })
            {
                if self.occurs(k, t) {
                    return false;
                }
                self.bindings.insert(k, t);
                continue;
            }
            let (a, l) = x;
            let (b, r) = y;
            if let (Some(left), Some(right)) = (l.atom(), r.atom()) {
                if left != right || left.parameter().is_some() {
                    return false;
                }
                continue;
            }
            let Some(((f, u), (g, v))) = l
                .split_application()
                .zip(r.split_application())
                .or_else(|| l.split_pi().zip(r.split_pi()))
            else {
                return false;
            };
            pending.push(((a, u), (b, v)));
            pending.push(((a, f), (b, g)));
        }
        true
    }
}

#[test]
fn match_parameterized_arrows_and_reject_indirect_cycles() {
    use super::type_expression::TypeExpression as T;
    use crate::{acorn_type::Datatype, module::ModuleId};
    let mut k = TypeStore::new();
    let id = k
        .declare_constructor(Datatype::new(ModuleId(2), "List".into()), 1)
        .unwrap();
    let list = |t| T::atom(TypeAtom::Ground(id)).apply(t).unwrap();
    let x = T::variable(0);
    let y = T::variable(1);
    let pattern = x.clone().pi(list(x.clone())).unwrap();
    let goal = T::boolean().pi(list(T::boolean())).unwrap();
    let cycle = list(x.clone());
    let mut m = TypeMatch::new(&k);
    let (a, b) = (Scope::LEFT, Scope::RIGHT);
    let mut direct = TypeMatch::new(&k);
    assert_eq!(direct.unify((a, x.view()), (a, cycle.view())), Ok(false));
    assert_eq!(direct.unify((a, x.view()), (b, cycle.view())), Ok(true));
    assert_eq!(m.unify((a, pattern.view()), (b, goal.view())), Ok(true));
    assert_eq!(m.unify((b, x.view()), (a, y.view())), Ok(true));
    assert_eq!(m.unify((a, y.view()), (b, cycle.view())), Ok(false));
}

#[test]
fn identical_syntax_cannot_hide_incompatible_scoped_bindings() {
    use super::type_expression::TypeExpression as T;
    use crate::{acorn_type::Datatype, module::ModuleId};
    let mut k = TypeStore::new();
    let id = k
        .declare_constructor(Datatype::new(ModuleId(2), "List".into()), 1)
        .unwrap();
    let x = T::variable(0);
    let list = T::atom(TypeAtom::Ground(id)).apply(x.clone()).unwrap();
    let (a, b) = (Scope::LEFT, Scope::RIGHT);
    let boolean = T::boolean();
    let empty = T::empty();
    let mut m = TypeMatch::new(&k);
    assert_eq!(m.unify((a, x.view()), (b, boolean.view())), Ok(true));
    assert_eq!(m.unify((b, x.view()), (a, empty.view())), Ok(true));
    assert_eq!(m.unify((a, list.view()), (b, list.view())), Ok(false));
}

#[test]
fn a_mismatch_rolls_back_only_the_current_match() {
    use super::type_expression::TypeExpression as T;
    let k = TypeStore::new();
    let mut m = TypeMatch::new(&k);
    let (a, b) = (Scope::LEFT, Scope::RIGHT);
    let x = T::variable(0);
    let y = T::variable(1);
    let boolean = T::boolean();
    let empty = T::empty();
    let pattern = x.clone().pi(y.clone()).unwrap();
    let other = boolean.clone().pi(empty.clone()).unwrap();
    assert_eq!(m.unify((a, y.view()), (b, boolean.view())), Ok(true));
    assert_eq!(m.unify((a, pattern.view()), (b, other.view())), Ok(false));
    assert_eq!(m.unify((a, x.view()), (b, empty.view())), Ok(true));
    assert_eq!(m.unify((a, y.view()), (b, empty.view())), Ok(false));
}

#[test]
fn dependent_results_are_rigid_and_cannot_escape_a_binder() {
    use super::type_expression::TypeExpression as T;
    let k = TypeStore::new();
    let (a, b) = (Scope::LEFT, Scope::RIGHT);
    let sig = |out| {
        k.signature(vec![T::universe(), T::universe()], out)
            .unwrap()
    };
    let first = sig(T::bound(1));
    let same = sig(T::bound(1));
    let second = sig(T::bound(0));
    let open = sig(T::variable(0));
    let closed = sig(T::boolean());
    let mut m = TypeMatch::new(&k);
    assert_eq!(m.unify((a, first.view()), (b, same.view())), Ok(true));
    assert_eq!(m.unify((a, first.view()), (b, second.view())), Ok(false));
    assert_eq!(m.unify((a, open.view()), (b, second.view())), Ok(false));
    assert_eq!(m.unify((a, open.view()), (b, closed.view())), Ok(true));
}
