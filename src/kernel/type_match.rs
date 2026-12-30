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
    constraints: HashMap<Key, Option<super::type_store::TypeclassId>>,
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
            constraints: HashMap::new(),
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
        if !trial.record_constraints(x) || !trial.record_constraints(y) || !trial.solve(x, y, false)
        {
            return Ok(false);
        }
        *self = trial;
        Ok(true)
    }
    // Successive calls can expose the same input slot in different
    // expressions. Do not let dereferencing its old binding erase a bound.
    fn record_constraints(&mut self, (scope, t): Scoped<'a>) -> bool {
        use super::expression::Component;
        for c in t.components() {
            let Component::Atom(a) = *c else {
                continue;
            };
            let (i, bound) = match a {
                TypeAtom::Constrained(i, class) => (i, Some(class)),
                TypeAtom::Variable(i) => (i, None),
                _ => continue,
            };
            if self
                .constraints
                .insert((scope, i, false), bound)
                .is_some_and(|b| b != bound)
            {
                return false;
            }
        }
        true
    }
    /// Only variables of the pattern can be assigned in a directional match.
    pub(crate) fn specializes(&mut self, pattern: TypeView<'a>, target: TypeView<'a>) -> bool {
        self.solve((Scope::LEFT, pattern), (Scope::RIGHT, target), true)
    }
    fn permits(&self, src: TypeView<'_>, dst: TypeView<'_>) -> bool {
        // Kinds introduce binders. They are never valid substitutions for
        // a free variable, even when encountered inside a valid Pi.
        if dst.is_parameter_kind() || dst.has_external_binder() {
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

impl<'k, 'a> TypeMatch<'k, 'a> {
    /// Translate an input type through the scoped substitution. The caller
    /// allocates output slots for any still-free parameters in its own scope.
    pub fn translate(
        &self,
        scope: Scope,
        ty: TypeView<'a>,
        mut output: impl FnMut(Scope, u16, bool) -> Option<u16>,
    ) -> Result<super::type_expression::TypeExpression, &'static str> {
        use super::type_expression::TypeExpression as T;
        fn build<'a>(
            m: &TypeMatch<'_, 'a>,
            x: Scoped<'a>,
            output: &mut impl FnMut(Scope, u16, bool) -> Option<u16>,
            depth: usize,
        ) -> Result<T, &'static str> {
            if depth > 256 {
                return Err("substitution depth limit");
            }
            let (s, t) = m.root(x);
            if let Some((_, i, index)) = variable((s, t)) {
                return t.remap_slots(|_| output(s, i, index));
            }
            if let Some(atom) = t.atom() {
                return Ok(T::atom(atom));
            }
            let (l, r) = t
                .split_application()
                .or_else(|| t.split_pi())
                .ok_or("invalid signature")?;
            let l = build(m, (s, l), output, depth + 1)?;
            let r = build(m, (s, r), output, depth + 1)?;
            if t.split_pi().is_some() {
                l.pi(r)
            } else {
                l.apply(r)
            }
        }
        self.store.check_type_expression(ty)?;
        let translated = build(self, (scope, ty), &mut output, 0)?;
        self.store.check_type_expression(translated.view())?;
        Ok(translated)
    }
}
#[test]
fn translation_resolves_input_slots_in_their_own_scope() {
    use super::type_expression::TypeExpression as T;
    let k = TypeStore::new();
    let mut m = TypeMatch::new(&k);
    let x = T::variable(0);
    let f = T::variable(0).pi(T::variable(1)).unwrap();
    let b = T::boolean();
    assert_eq!(
        m.unify((Scope::LEFT, x.view()), (Scope::RIGHT, b.view())),
        Ok(true)
    );
    let map = |s, i, _| (s == Scope::LEFT && i == 1).then_some(0);
    assert_eq!(
        m.translate(Scope::LEFT, f.view(), map),
        b.clone().pi(x.clone())
    );
    assert!(m.translate(Scope::RIGHT, f.view(), map).is_err());
}

#[test]
fn a_variable_cannot_turn_a_value_argument_into_a_type_binder() {
    use super::type_expression::TypeExpression as T;
    let k = TypeStore::new();
    let x = T::variable(0);
    let value = x.clone().pi(T::boolean()).unwrap();
    let kind = T::universe().pi(T::boolean()).unwrap();
    let b = T::boolean();
    let mut m = TypeMatch::new(&k);
    for (a, b) in [(&value, &kind), (&kind, &value)] {
        assert_eq!(
            m.unify((Scope::LEFT, a.view()), (Scope::RIGHT, b.view())),
            Ok(false)
        );
    }
    assert_eq!(
        m.unify((Scope::LEFT, x.view()), (Scope::RIGHT, b.view())),
        Ok(true)
    );
}

#[test]
fn a_second_equation_cannot_change_a_bound_after_a_slot_is_assigned() {
    use super::type_expression::TypeExpression as T;
    let mut k = TypeStore::new();
    let c = k.add_typeclass(&crate::acorn_type::Typeclass {
        module_id: crate::module::ModuleId(4),
        name: "Ring".into(),
    });
    let x = T::variable(0);
    let b = T::boolean();
    let r = T::atom(TypeAtom::Constrained(0, c));
    let mut m = TypeMatch::new(&k);
    let pair = |t| (Scope::LEFT, t);
    assert_eq!(m.unify(pair(x.view()), (Scope::RIGHT, b.view())), Ok(true));
    assert_eq!(m.unify(pair(r.view()), (Scope::RIGHT, b.view())), Ok(false));
    assert_eq!(m.unify(pair(x.view()), (Scope::RIGHT, b.view())), Ok(true));
}

#[test]
fn neither_plain_nor_bounded_parameters_accept_a_kind() {
    use super::type_expression::TypeExpression as T;
    let mut k = TypeStore::new();
    let c = k.add_typeclass(&crate::acorn_type::Typeclass {
        module_id: crate::module::ModuleId(5),
        name: "Ordered".into(),
    });
    let class = T::atom(TypeAtom::Class(c));
    let universe = T::universe();
    for x in [T::variable(0), T::atom(TypeAtom::Constrained(0, c))] {
        for kind in [&class, &universe] {
            let mut m = TypeMatch::new(&k);
            assert!(m
                .unify((Scope::LEFT, x.view()), (Scope::RIGHT, kind.view()))
                .is_err());
            let input = x.clone().pi(T::boolean()).unwrap();
            let binder = kind.clone().pi(T::boolean()).unwrap();
            assert_eq!(
                m.unify((Scope::LEFT, input.view()), (Scope::RIGHT, binder.view())),
                Ok(false)
            );
            assert!(!m.specializes(input.view(), binder.view()));
        }
    }
}

#[test]
fn a_boolean_value_parameter_cannot_match_a_class_binder() {
    use super::type_expression::TypeExpression as T;
    let mut k = TypeStore::new();
    let class = k.add_typeclass(&crate::acorn_type::Typeclass {
        module_id: crate::module::ModuleId(3),
        name: "Predicate".into(),
    });
    let bound = T::atom(TypeAtom::Class(class)).pi(T::boolean()).unwrap();
    let value = T::boolean().pi(T::boolean()).unwrap();
    for (a, b) in [(&bound, &value), (&value, &bound)] {
        let mut m = TypeMatch::new(&k);
        assert_eq!(
            m.unify((Scope::LEFT, a.view()), (Scope::RIGHT, b.view())),
            Ok(false)
        );
        assert!(!m.specializes(a.view(), b.view()));
    }
}

#[test]
fn two_function_arguments_must_agree_on_the_intermediate_type() {
    use super::type_expression::TypeExpression as T;
    let k = TypeStore::new();
    let x = T::variable(0);
    let b = T::boolean();
    let outer = x.clone().pi(b.clone()).unwrap();
    let inner = b.clone().pi(x.clone()).unwrap();
    let compatible = b.clone().pi(b.clone()).unwrap();
    let wrong = b.clone().pi(compatible.clone()).unwrap();
    let mut m = TypeMatch::new(&k);
    assert!(m.specializes(outer.view(), compatible.view()));
    assert!(!m.specializes(inner.view(), wrong.view()));
    assert!(m.specializes(inner.view(), compatible.view()));
}

#[test]
fn a_type_substitution_reaches_the_element_of_a_mapped_container() {
    use super::type_expression::TypeExpression as T;
    use crate::{acorn_type::Datatype, module::ModuleId};
    let mut k = TypeStore::new();
    let list = k
        .declare_constructor(Datatype::new(ModuleId(2), "List".into()), 1)
        .unwrap();
    let apply = |t| T::atom(TypeAtom::Ground(list)).apply(t).unwrap();
    let source = apply(T::variable(0));
    let target = apply(T::boolean());
    let mut m = TypeMatch::new(&k);
    assert!(m
        .unify((Scope::LEFT, source.view()), (Scope::RIGHT, target.view()))
        .unwrap());
    assert_eq!(
        m.translate(Scope::LEFT, source.view(), |_, _, _| None),
        Ok(target.clone())
    );
}

#[test]
fn remapping_an_alias_into_its_own_function_domain_fails() {
    use super::type_expression::TypeExpression as T;
    let store = TypeStore::new();
    let (x, y) = (T::variable(0), T::variable(1));
    let arrow = x.clone().pi(T::boolean()).unwrap();
    let boolean = T::boolean();
    let mut m = TypeMatch::new(&store);
    let (a, b) = (Scope::LEFT, Scope::RIGHT);
    assert_eq!(m.unify((a, x.view()), (b, y.view())), Ok(true));
    assert_eq!(m.unify((b, y.view()), (a, arrow.view())), Ok(false));
    assert_eq!(m.unify((b, y.view()), (a, boolean.view())), Ok(true));
}

#[test]
fn a_function_is_not_an_instance_of_a_parameter_bound() {
    use super::type_expression::TypeExpression as T;
    let mut k = TypeStore::new();
    let class = k.add_typeclass(&crate::acorn_type::Typeclass {
        module_id: crate::module::ModuleId(6),
        name: "Ordered".into(),
    });
    let x = T::atom(TypeAtom::Constrained(0, class));
    let arrow = T::boolean().pi(T::boolean()).unwrap();
    for (l, r) in [(&x, &arrow), (&arrow, &x)] {
        let mut m = TypeMatch::new(&k);
        assert_eq!(
            m.unify((Scope::LEFT, l.view()), (Scope::RIGHT, r.view())),
            Ok(false)
        );
    }
}

#[test]
fn prior_assignments_cannot_capture_a_new_binder() {
    use super::type_expression::TypeExpression as T;
    let k = TypeStore::new();
    let x = T::variable(0);
    let b = T::boolean();
    let open = T::universe().pi(x.clone()).unwrap();
    let dependent = T::universe().pi(T::bound(0)).unwrap();
    let closed = T::universe().pi(b.clone()).unwrap();
    let mut m = TypeMatch::new(&k);
    assert_eq!(
        m.unify((Scope::LEFT, x.view()), (Scope::RIGHT, b.view())),
        Ok(true)
    );
    assert_eq!(
        m.unify((Scope::LEFT, open.view()), (Scope::RIGHT, dependent.view())),
        Ok(false)
    );
    assert_eq!(
        m.unify((Scope::LEFT, open.view()), (Scope::RIGHT, closed.view())),
        Ok(true)
    );
}

#[test]
fn a_nested_result_may_use_its_own_binder_but_cannot_capture_an_outer_one() {
    use super::type_expression::TypeExpression as T;
    let k = TypeStore::new();
    let sig = |t| T::universe().pi(t).unwrap();
    let pattern = sig(T::variable(0));
    let closed = sig(T::bound(0));
    let target = sig(closed.clone());
    let capture = sig(sig(T::bound(1)));
    let mut m = TypeMatch::new(&k);
    assert_eq!(
        m.unify(
            (Scope::LEFT, pattern.view()),
            (Scope::RIGHT, capture.view())
        ),
        Ok(false)
    );
    assert_eq!(
        m.unify((Scope::LEFT, pattern.view()), (Scope::RIGHT, target.view())),
        Ok(true)
    );
    assert_eq!(
        m.translate(Scope::LEFT, pattern.view(), |_, _, _| None),
        Ok(target.clone())
    );
}

#[test]
fn matching_a_parameterized_input_requires_evidence_for_its_element() {
    use super::type_expression::TypeExpression as T;
    use crate::{
        acorn_type::{Datatype, Typeclass},
        module::ModuleId,
        proof_scope::ProofScope,
    };
    let mut k = TypeStore::new();
    let m = ModuleId(9);
    let class = Typeclass {
        module_id: m,
        name: "Group".into(),
    };
    let c = k.add_typeclass(&class);
    let mut scope = ProofScope::default();
    scope.record_instance(m, "Member", &class);
    k.capture_scope(&scope);
    let wrap = k
        .declare_constructor(Datatype::new(m, "Wrap".into()), 1)
        .unwrap();
    let make = |t| T::atom(TypeAtom::Ground(wrap)).apply(t).unwrap();
    let pattern = make(T::atom(TypeAtom::Constrained(0, c)));
    for (name, accepted) in [("Member", true), ("Unknown", false)] {
        let id = k
            .declare_constructor(Datatype::new(m, name.into()), 0)
            .unwrap();
        let target = make(T::atom(TypeAtom::Ground(id)));
        assert_eq!(
            TypeMatch::new(&k).specializes(pattern.view(), target.view()),
            accepted
        );
    }
}

#[test]
fn unification_keeps_the_stronger_class_in_either_order() {
    use super::type_expression::TypeExpression as T;
    use crate::{acorn_type::Typeclass, module::ModuleId, proof_scope::ProofScope};
    let mut k = TypeStore::new();
    let class = |name: &str| Typeclass {
        module_id: ModuleId(4),
        name: name.into(),
    };
    let (base, child, other) = (class("Base"), class("Child"), class("Other"));
    let mut scope = ProofScope::default();
    scope.record_bases(&child, &[base.clone()].into_iter().collect());
    k.capture_scope(&scope);
    let mut param = |c| T::atom(TypeAtom::Constrained(0, k.add_typeclass(c)));
    let weak = param(&base);
    let strong = param(&child);
    let unrelated = param(&other);
    for (l, r) in [(&weak, &strong), (&strong, &weak)] {
        let mut m = TypeMatch::new(&k);
        assert_eq!(
            m.unify((Scope::LEFT, l.view()), (Scope::RIGHT, r.view())),
            Ok(true)
        );
        assert_eq!(
            m.translate(Scope::LEFT, l.view(), |_, _, _| Some(0)),
            Ok(strong.clone())
        );
        assert_eq!(
            m.translate(Scope::RIGHT, r.view(), |_, _, _| Some(0)),
            Ok(strong.clone())
        );
    }
    assert_eq!(
        TypeMatch::new(&k).unify(
            (Scope::LEFT, strong.view()),
            (Scope::RIGHT, unrelated.view())
        ),
        Ok(false)
    );
    assert!(!TypeMatch::new(&k).specializes(strong.view(), weak.view()));
}

#[test]
fn matching_cannot_specialize_a_query_variable() {
    use super::type_expression::TypeExpression as T;
    let store = TypeStore::new();
    let boolean = T::boolean();
    let x = T::variable(0);
    let y = T::variable(1);
    let matches = |p: &T, q: &T| TypeMatch::new(&store).specializes(p.view(), q.view());
    assert!(!matches(&boolean, &x));
    assert!(matches(&x, &boolean));
    let repeated = x.clone().pi(x.clone()).unwrap();
    assert!(!matches(&repeated, &x.clone().pi(y).unwrap()));
    assert!(matches(&repeated, &repeated));
    assert!(!matches(&boolean, &T::empty()));
}
