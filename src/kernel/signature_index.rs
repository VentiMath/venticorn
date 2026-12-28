//! Discriminate open signatures by structure, then check every candidate
//! against the complete signature in its original kernel.
use super::{
    type_expression::{TypeAtom, TypeExpression, TypeView},
    type_match::TypeMatch,
    type_store::TypeStore,
    unifier::Scope,
};
use fxhash::FxHashMap;

#[derive(Clone, Copy, Hash, Eq, PartialEq)]
enum Edge {
    Apply,
    Pi,
    Fixed(TypeAtom),
    Slot,
}
fn edge(t: TypeView<'_>) -> Edge {
    match t.atom() {
        Some(a) if a.parameter().is_some() => Edge::Slot,
        Some(a) => Edge::Fixed(a),
        None if t.split_pi().is_some() => Edge::Pi,
        None => Edge::Apply,
    }
}
#[derive(Default)]
struct Node {
    next: FxHashMap<Edge, usize>,
    values: Vec<usize>,
}

/// Patterns own their expressions. A lookup borrows the query only for
/// the duration of the match, without allocating new kernel IDs.
pub struct SignatureIndex<'k, T> {
    store: &'k TypeStore,
    nodes: Vec<Node>,
    entries: Vec<(TypeExpression, T)>,
}
impl<'k, T> SignatureIndex<'k, T> {
    pub fn new(store: &'k TypeStore) -> Self {
        Self {
            store,
            nodes: vec![Node::default()],
            entries: vec![],
        }
    }
    pub fn insert(&mut self, ty: TypeExpression, item: T) -> Result<(), &'static str> {
        self.store.check_type_expression(ty.view())?;
        let mut node = 0;
        let mut pending = vec![ty.view()];
        while let Some(t) = pending.pop() {
            let key = edge(t);
            node = match self.nodes[node].next.get(&key) {
                Some(&child) => child,
                None => {
                    let child = self.nodes.len();
                    self.nodes.push(Node::default());
                    self.nodes[node].next.insert(key, child);
                    child
                }
            };
            if let Some((l, r)) = t.split_application().or_else(|| t.split_pi()) {
                pending.extend([r, l]);
            }
        }
        self.nodes[node].values.push(self.entries.len());
        self.entries.push((ty, item));
        Ok(())
    }
    fn candidates(&self, ty: TypeView<'_>) -> Vec<usize> {
        // A wildcard consumes a complete subtree. Prefix offsets allow
        // alternatives to share the same immutable query and continuation.
        let mut input = Vec::with_capacity(ty.components().len());
        let mut terms = vec![ty];
        while let Some(t) = terms.pop() {
            input.push((edge(t), t.components().len()));
            if let Some((l, r)) = t.split_application().or_else(|| t.split_pi()) {
                terms.extend([r, l]);
            }
        }
        let mut pending = vec![(0usize, 0usize)];
        let mut hits = vec![];
        while let Some((id, pos)) = pending.pop() {
            let node = &self.nodes[id];
            let Some(&(key, width)) = input.get(pos) else {
                hits.extend_from_slice(&node.values);
                continue;
            };
            if let Some(&next) = node.next.get(&Edge::Slot) {
                pending.push((next, pos + width));
            }
            if key != Edge::Slot {
                if let Some(&next) = node.next.get(&key) {
                    pending.push((next, pos + 1));
                }
            }
        }
        hits.sort_unstable();
        hits
    }
    pub fn find_generalizations(&self, ty: TypeView<'_>) -> Result<Vec<&T>, &'static str> {
        self.store.check_type_expression(ty)?;
        Ok(self
            .candidates(ty)
            .into_iter()
            .filter_map(|i| {
                let (p, v) = &self.entries[i];
                TypeMatch::new(self.store)
                    .specializes(p.view(), ty)
                    .then_some(v)
            })
            .collect())
    }
    pub fn find_unifying(&self, ty: TypeView<'_>) -> Result<Vec<&T>, &'static str> {
        use super::expression::Component;
        self.store.check_type_expression(ty)?;
        // An open query can bind to a whole pattern subtree. Keep both
        // directions complete even when that variable is deeply nested.
        let open = ty
            .components()
            .iter()
            .any(|c| matches!(c,Component::Atom(a) if a.parameter().is_some()));
        let candidates = if open {
            (0..self.entries.len()).collect()
        } else {
            self.candidates(ty)
        };
        let mut out = vec![];
        for i in candidates {
            let (p, v) = &self.entries[i];
            if TypeMatch::new(self.store).unify((Scope::LEFT, p.view()), (Scope::RIGHT, ty))? {
                out.push(v);
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
use super::type_expression::TypeExpression as T;
#[test]
fn structural_matches_recheck_repeated_slots_and_preserve_order() {
    let k = TypeStore::new();
    let mut index = SignatureIndex::new(&k);
    let x = T::variable(0);
    let b = T::boolean();
    for (i, p) in [
        x.clone(),
        x.clone().pi(x.clone()).unwrap(),
        b.clone().pi(b.clone()).unwrap(),
        x,
    ]
    .into_iter()
    .enumerate()
    {
        index.insert(p, i).unwrap();
    }
    assert_eq!(
        index
            .find_generalizations(b.clone().pi(b.clone()).unwrap().view())
            .unwrap(),
        [&0, &1, &2, &3]
    );
    assert_eq!(
        index
            .find_generalizations(b.pi(T::empty()).unwrap().view())
            .unwrap(),
        [&0, &3]
    );
    assert!(index.insert(T::bound(0), 4).is_err());
}

#[test]
fn a_nested_family_argument_must_match_its_second_occurrence() {
    use crate::{acorn_type::Datatype, module::ModuleId};
    let mut k = TypeStore::new();
    let g = k
        .declare_constructor(Datatype::new(ModuleId(6), "List".into()), 1)
        .unwrap();
    let list = |t| T::atom(TypeAtom::Ground(g)).apply(t).unwrap();
    let mut index = SignatureIndex::new(&k);
    let x = T::variable(1);
    index.insert(list(x.clone()).pi(x).unwrap(), 1).unwrap();
    for (out, expected) in [(list(T::boolean()), vec![&1]), (T::boolean(), vec![])] {
        let query = list(list(T::boolean())).pi(out).unwrap();
        assert_eq!(index.find_generalizations(query.view()).unwrap(), expected);
    }
}

#[test]
fn nested_candidates_agree_with_a_full_scan_in_both_directions() {
    let mut k = TypeStore::new();
    let g = k
        .declare_constructor(
            crate::acorn_type::Datatype::new(crate::module::ModuleId(9), "Box".into()),
            1,
        )
        .unwrap();
    let mut terms = vec![
        T::variable(0),
        T::variable(1),
        T::boolean(),
        T::empty(),
        k.test_pi("X: Type", "X -> X").unwrap(),
    ];
    for a in terms.clone() {
        let mut next = vec![T::atom(TypeAtom::Ground(g)).apply(a.clone()).unwrap()];
        for b in &terms[..5] {
            next.push(a.clone().pi(b.clone()).unwrap());
        }
        terms.extend(next);
    }
    let mut index = SignatureIndex::new(&k);
    for (i, t) in terms.iter().enumerate() {
        index.insert(t.clone(), i).unwrap();
    }
    for q in &terms {
        let directional = index.find_generalizations(q.view()).unwrap();
        let both = index.find_unifying(q.view()).unwrap();
        for (i, p) in terms.iter().enumerate() {
            assert_eq!(
                directional.contains(&&i),
                TypeMatch::new(&k).specializes(p.view(), q.view())
            );
            assert_eq!(
                both.contains(&&i),
                TypeMatch::new(&k)
                    .unify((Scope::LEFT, p.view()), (Scope::RIGHT, q.view()))
                    .unwrap()
            );
        }
    }
}

#[test]
fn target_variables_are_rigid_during_directional_lookup() {
    let k = TypeStore::new();
    let mut index = SignatureIndex::new(&k);
    let x = T::variable(0);
    let y = T::variable(1);
    index.insert(x.clone().pi(x.clone()).unwrap(), 1).unwrap();
    index
        .insert(T::boolean().pi(T::boolean()).unwrap(), 2)
        .unwrap();
    let repeated = y.clone().pi(y.clone()).unwrap();
    let independent = x.pi(y).unwrap();
    assert_eq!(index.find_generalizations(repeated.view()).unwrap(), [&1]);
    assert!(index
        .find_generalizations(independent.view())
        .unwrap()
        .is_empty());
    assert_eq!(index.find_unifying(independent.view()).unwrap(), [&1, &2]);
}

#[test]
fn a_type_slot_can_consume_an_entire_dependent_function() {
    let mut k = TypeStore::new();
    let id = k.test_pi("A: Type", "A -> A").unwrap();
    let mut index = SignatureIndex::new(&k);
    let x = T::variable(0);
    index.insert(x.clone().pi(x.clone()).unwrap(), 1).unwrap();
    index.insert(x, 2).unwrap();
    assert_eq!(index.find_generalizations(id.view()).unwrap(), [&2]);
    let pair = id.clone().pi(id).unwrap();
    assert_eq!(index.find_generalizations(pair.view()).unwrap(), [&1, &2]);
    assert!(index.find_generalizations(T::bound(0).view()).is_err());
}

#[test]
fn type_parameters_cannot_capture_kinds_or_value_indices() {
    let k = TypeStore::new();
    let mut index = SignatureIndex::new(&k);
    index.insert(T::variable(0), 1).unwrap();
    let index_value = T::atom(TypeAtom::Index(
        super::symbol::Symbol::True,
        crate::term::BOOL,
    ));
    for bad in [T::universe(), index_value, T::bound(0)] {
        assert!(index.find_generalizations(bad.view()).is_err());
        assert!(index.find_unifying(bad.view()).is_err());
    }
    assert_eq!(
        index.find_generalizations(T::boolean().view()).unwrap(),
        [&1]
    );
}

#[test]
fn constrained_lookup_requires_the_canonical_class() {
    use crate::acorn_type::{AcornType, TypeParam, Typeclass};
    let mut k = TypeStore::new();
    let class = |i| Typeclass {
        module_id: crate::module::ModuleId(i),
        name: "Foo".into(),
    };
    let required = k.add_typeclass(&class(4));
    let mut rigid = |i| {
        let ty = k.add_type(&AcornType::Arbitrary(TypeParam {
            name: "G".into(),
            typeclass: Some(class(i)),
        }));
        k.type_expression(ty).unwrap()
    };
    let yes = rigid(4);
    let no = rigid(5);
    let mut index = SignatureIndex::new(&k);
    index
        .insert(T::atom(TypeAtom::Constrained(0, required)), 1)
        .unwrap();
    assert_eq!(index.find_generalizations(yes.view()).unwrap(), [&1]);
    assert!(index.find_generalizations(no.view()).unwrap().is_empty());
    assert!(index.find_unifying(T::boolean().view()).unwrap().is_empty());
}
