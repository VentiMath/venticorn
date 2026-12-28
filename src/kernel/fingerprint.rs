// Modified for Venticorn.
use fxhash::FxHashMap as HashMap;
use std::collections::BTreeMap;

use crate::atom::Atom;
use crate::literal::Literal;
use crate::term::{ClosedType, Term};

use crate::term::PathStep as Step;
use Step::{Argument as A, Function as F};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum FingerprintComponent {
    Below,
    Nothing,
    Something(ClosedType, Atom),
    // Prefixes have no separate stored result annotation. Only their
    // heads can be compared here. Unification checks the full signature.
    Prefix(Atom),
}
impl FingerprintComponent {
    fn new(term: &Term, path: &[Step]) -> Self {
        let mut view = term.application();
        for step in path {
            let Some(next) = view.step(*step) else {
                return if view.head().is_variable() {
                    Self::Below
                } else {
                    Self::Nothing
                };
            };
            view = next;
        }
        let head = if view.head().is_variable() {
            Atom::Variable(0)
        } else {
            view.head()
        };
        match view.whole() {
            Some(t) => Self::Something(t.get_term_type(), head),
            None => Self::Prefix(head),
        }
    }
    // Whether a unification could combine paths with these fingerprint components
    fn could_unify(&self, other: &FingerprintComponent) -> bool {
        match (self, other) {
            (FingerprintComponent::Below, _) => true,
            (Self::Prefix(a), Self::Prefix(b)) => a == b || a.is_variable() || b.is_variable(),
            (_, FingerprintComponent::Below) => true,
            (FingerprintComponent::Nothing, FingerprintComponent::Nothing) => true,
            (FingerprintComponent::Something(t1, a1), FingerprintComponent::Something(t2, a2)) => {
                if t1 != t2 {
                    return false;
                }
                if a1.is_variable() || a2.is_variable() {
                    return true;
                }
                a1 == a2
            }
            _ => false,
        }
    }

    // Whether a specialization could turn the 'self' component into the 'other' component
    fn could_specialize(&self, other: &FingerprintComponent) -> bool {
        match (self, other) {
            (FingerprintComponent::Below, _) => true,
            (Self::Prefix(a), Self::Prefix(b)) => a == b || a.is_variable(),
            (_, FingerprintComponent::Below) => false,
            (FingerprintComponent::Nothing, FingerprintComponent::Nothing) => true,
            (FingerprintComponent::Something(t1, a1), FingerprintComponent::Something(t2, a2)) => {
                if t1 != t2 {
                    return false;
                }
                if a1.is_variable() {
                    return true;
                }
                a1 == a2
            }
            _ => false,
        }
    }
}

const PATHS: &[&[Step]] = &[&[], &[F], &[A], &[F, F], &[F, A], &[A, F], &[A, A]];
// The fingerprints of a term, at a selection of paths.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct TermFingerprint {
    components: [FingerprintComponent; PATHS.len()],
}

impl TermFingerprint {
    /// All keys with a fixed root are contiguous. The first suffix
    /// component is Below at the lower bound, even for a leaf.
    fn first(ty: ClosedType, head: Atom) -> Self {
        let mut components = [FingerprintComponent::Below; PATHS.len()];
        components[0] = FingerprintComponent::Something(ty, head);
        Self { components }
    }

    fn new(term: &Term) -> TermFingerprint {
        let mut components = [FingerprintComponent::Nothing; PATHS.len()];
        for (i, path) in PATHS.iter().enumerate() {
            components[i] = FingerprintComponent::new(term, path);
        }
        TermFingerprint { components }
    }

    fn could_unify(&self, other: &TermFingerprint) -> bool {
        for i in 0..PATHS.len() {
            if !self.components[i].could_unify(&other.components[i]) {
                return false;
            }
        }
        true
    }

    fn could_specialize(&self, other: &TermFingerprint) -> bool {
        for i in 0..PATHS.len() {
            if !self.components[i].could_specialize(&other.components[i]) {
                return false;
            }
        }
        true
    }
}

// A data structure designed to quickly find which terms unify with a query term.
#[derive(Clone, Debug)]
pub struct FingerprintUnifier<T> {
    tree: BTreeMap<TermFingerprint, Vec<T>>,
}

impl<T> FingerprintUnifier<T> {
    pub fn new() -> FingerprintUnifier<T> {
        FingerprintUnifier {
            tree: BTreeMap::new(),
        }
    }

    pub fn insert(&mut self, term: &Term, value: T) {
        let fingerprint = TermFingerprint::new(term);
        self.tree.entry(fingerprint).or_default().push(value);
    }

    // Find all T with a fingerprint that this term could unify with.
    pub fn find_unifying(&self, term: &Term) -> Vec<&T> {
        let fingerprint = TermFingerprint::new(term);
        let mut result = vec![];

        // A variable can unify with any head. A fixed head can only
        // unify with itself or a variable of the same result type.
        let mut scan = |head| {
            let start = TermFingerprint::first(term.get_term_type(), head);
            for (f, values) in self.tree.range(start..) {
                if f.components[0] != FingerprintComponent::Something(term.get_term_type(), head) {
                    break;
                }
                if fingerprint.could_unify(f) {
                    result.extend(values.iter());
                }
            }
        };
        let variable = Atom::Variable(0);
        if term.head().is_variable() {
            for (f, values) in self
                .tree
                .range(TermFingerprint::first(term.get_term_type(), Atom::True)..)
            {
                if !matches!(f.components[0],FingerprintComponent::Something(ty,_) if ty==term.get_term_type())
                {
                    break;
                }
                if fingerprint.could_unify(f) {
                    result.extend(values.iter());
                }
            }
        } else {
            // Preserve full traversal order, even for synthetic heads.
            scan(variable.min(term.head()));
            scan(variable.max(term.head()));
        }
        result
    }
}

// The fingerprints of a literal, at a selection of paths.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct LiteralFingerprint {
    left: TermFingerprint,
    right: TermFingerprint,
}

impl LiteralFingerprint {
    fn new(left: &Term, right: &Term) -> LiteralFingerprint {
        LiteralFingerprint {
            left: TermFingerprint::new(left),
            right: TermFingerprint::new(right),
        }
    }

    fn could_specialize(&self, other: &LiteralFingerprint) -> bool {
        self.left.could_specialize(&other.left) && self.right.could_specialize(&other.right)
    }
}

// A data structure designed to quickly find which literals are a specialization of a query literal.
// Identifies literals by a usize id.
#[derive(Clone)]
pub struct FingerprintSpecializer<T> {
    trees: HashMap<ClosedType, BTreeMap<LiteralFingerprint, Vec<T>>>,
}

impl<T> FingerprintSpecializer<T> {
    pub fn new() -> FingerprintSpecializer<T> {
        FingerprintSpecializer {
            trees: HashMap::default(),
        }
    }

    pub fn insert(&mut self, literal: &Literal, value: T) {
        let fingerprint = LiteralFingerprint::new(&literal.left, &literal.right);
        let tree = self.trees.entry(literal.left.get_term_type()).or_default();
        tree.entry(fingerprint).or_default().push(value);
    }

    // Find all ids with a fingerprint that this literal could instantiate into.
    // Only does a single left->right direction of lookup.
    pub fn find_specializing(&self, left: &Term, right: &Term) -> Vec<&T> {
        let fingerprint = LiteralFingerprint::new(left, right);
        let mut result = vec![];

        let tree = match self.trees.get(&left.get_term_type()) {
            Some(tree) => tree,
            None => return result,
        };

        let variable = left.head().is_variable();
        let first = LiteralFingerprint {
            left: TermFingerprint::first(
                left.get_term_type(),
                if variable { Atom::True } else { left.head() },
            ),
            right: TermFingerprint::first(crate::term::EMPTY, Atom::True),
        };
        for (f, values) in tree.range(first..) {
            if !variable && f.left.components[0] != fingerprint.left.components[0] {
                break;
            }
            if fingerprint.could_specialize(f) {
                for v in values {
                    result.push(v);
                }
            }
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn indexed_candidates_match_a_full_scan_in_order() {
        let mut terms = vec![
            Term::parse("c2(x0, x1)"),
            Term::parse("c2(c1, x0)"),
            Term::parse("c2(x0, x1)"),
        ];
        for ty in [ClosedType::new(0), ClosedType::new(1), ClosedType::MAX] {
            for head in [
                Atom::True,
                Atom::Symbol(crate::atom::Symbol::GlobalConstant(0)),
                Atom::Symbol(crate::atom::Symbol::ScopedConstant(2)),
                Atom::Symbol(crate::atom::Symbol::TypeApplication(0)),
                Atom::Variable(4),
                Atom::Symbol(crate::atom::Symbol::Synthetic(u16::MAX)),
            ] {
                terms.push(Term::atom(ty, head));
            }
        }
        let mut all = FingerprintUnifier::new();
        let mut literals = FingerprintSpecializer::new();
        let mut inputs = vec![];
        for (i, t) in terms.iter().enumerate() {
            all.insert(t, i);
            let lit = Literal::new(i % 2 == 0, t.clone(), Term::new_true());
            literals.insert(&lit, i);
            inputs.push(lit);
        }
        for t in &terms {
            let key = TermFingerprint::new(t);
            let expected: Vec<_> = all
                .tree
                .iter()
                .filter(|(k, _)| key.could_unify(k))
                .flat_map(|(_, v)| v)
                .collect();
            assert_eq!(all.find_unifying(t), expected);
        }
        for lit in inputs {
            let key = LiteralFingerprint::new(&lit.left, &lit.right);
            let expected: Vec<_> = literals.trees[&lit.left.get_term_type()]
                .iter()
                .filter(|(k, _)| key.could_specialize(k))
                .flat_map(|(_, v)| v)
                .collect();
            assert_eq!(literals.find_specializing(&lit.left, &lit.right), expected);
        }
    }

    #[test]
    fn test_fingerprint() {
        let term = Term::parse("c0(x0, x1)");
        TermFingerprint::new(&term);
    }

    #[test]
    fn test_fingerprint_matching() {
        let term1 = Term::parse("c2(x0, x1, c0)");
        let term2 = Term::parse("c2(c1, c3(x0), c0)");
        assert!(TermFingerprint::new(&term1).could_unify(&TermFingerprint::new(&term2)));
    }

    #[test]
    fn test_fingerprint_tree() {
        let mut tree = FingerprintUnifier::new();
        let term1 = Term::parse("c2(x0, x1, c0)");
        let term2 = Term::parse("c2(c1, c3(x0), c0)");
        tree.insert(&term1, 1);
        assert!(tree.find_unifying(&term1).len() > 0);
        assert!(tree.find_unifying(&term2).len() > 0);
    }
}

impl<T> FingerprintUnifier<T> {
    pub fn insert_in(
        &mut self,
        t: &Term,
        value: T,
        local: &crate::kernel::local_context::LocalContext,
        kernel: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<(), &'static str> {
        t.get_term_type_with_context(local, kernel)?;
        self.insert(t, value);
        Ok(())
    }
    pub fn find_unifying_in(
        &self,
        t: &Term,
        local: &crate::kernel::local_context::LocalContext,
        kernel: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<Vec<&T>, &'static str> {
        t.get_term_type_with_context(local, kernel)?;
        Ok(self.find_unifying(t))
    }
}

#[test]
fn an_applied_variable_can_capture_a_function_prefix() {
    let shorter = Term::parse("x0(c2)");
    let longer = Term::parse("c1(c3,c2)");
    let other = Term::parse("c1(c3,c4)");
    let mut index = FingerprintUnifier::new();
    index.insert(&longer, 1);
    index.insert(&other, 2);
    assert_eq!(index.find_unifying(&shorter), vec![&1]);
    let mut rev = FingerprintUnifier::new();
    rev.insert(&shorter, 3);
    assert_eq!(rev.find_unifying(&longer), vec![&3]);
    assert!(rev.find_unifying(&other).is_empty());
}

#[cfg(test)]
use super::unifier::Unifier;
#[test]
fn all_real_unifiers_survive_binary_filtering() {
    let mut index = FingerprintUnifier::new();
    let terms = [
        "c1",
        "x0",
        "c1(x0)",
        "x0(c1)",
        "x1(c1,c2)",
        "c2(c3,c1)",
        "c4(c1,c2,c3)",
        "c1(c2(c3))",
        "x0(x1,x1)",
        "c2(x1,x1)",
        "c2(x0(c1))",
    ]
    .map(Term::parse);
    for (i, t) in terms.iter().enumerate() {
        index.insert(t, i)
    }
    for x in &terms {
        let found = index.find_unifying(x);
        for (i, y) in terms.iter().enumerate() {
            if Unifier::new().unify(Scope::LEFT, x, Scope::RIGHT, y) {
                assert!(found.contains(&&i), "{x:?} vs {y:?}");
            }
        }
    }
}

#[cfg(test)]
fn specializes(left: &Term, right: &Term, lit: &Literal) -> bool {
    let mut map = crate::variable_map::VariableMap::new();
    map.match_terms(left, &lit.left) && map.match_terms(right, &lit.right)
}
#[test]
fn both_sides_of_a_specialization_share_one_binding() {
    let l = Term::parse("c1(x0)");
    let r = Term::parse("x0");
    for (right, expected) in [("c2", true), ("c3", false)] {
        let lit = Literal {
            positive: true,
            left: Term::parse("c1(c2)"),
            right: Term::parse(right),
        };
        assert_eq!(specializes(&l, &r, &lit), expected);
    }
}

use super::{
    type_expression::{TypeAtom, TypeExpression, TypeView},
    type_match::TypeMatch,
    type_store::TypeStore,
    unifier::Scope,
};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum TypeCategory {
    Variable,
    Function,
    Constructor(super::closed_type::GroundTypeId),
}
impl TypeCategory {
    fn of(mut t: TypeView<'_>) -> Self {
        while let Some((f, _)) = t.split_application() {
            t = f;
        }
        match t.atom() {
            Some(TypeAtom::Variable(_) | TypeAtom::Constrained(..)) => Self::Variable,
            Some(TypeAtom::Ground(id)) => Self::Constructor(id),
            None => Self::Function,
            Some(
                TypeAtom::Index(..)
                | TypeAtom::IndexVariable(..)
                | TypeAtom::Universe
                | TypeAtom::Class(_)
                | TypeAtom::Bound(_),
            ) => {
                unreachable!("kind checked before indexing")
            }
        }
    }
}
/// A companion index for open signatures. Closed term fingerprints retain
/// their direct compact-ID range scans. Preserve insertion order across buckets.
pub struct TypeFingerprintIndex<'k, T> {
    store: &'k TypeStore,
    entries: Vec<(TypeExpression, T)>,
    buckets: HashMap<TypeCategory, Vec<usize>>,
}
impl<'k, T> TypeFingerprintIndex<'k, T> {
    pub fn new(store: &'k TypeStore) -> Self {
        Self {
            store,
            entries: vec![],
            buckets: HashMap::default(),
        }
    }
    pub fn insert(&mut self, ty: TypeExpression, item: T) -> Result<(), &'static str> {
        self.store.check_type_expression(ty.view())?;
        self.buckets
            .entry(TypeCategory::of(ty.view()))
            .or_default()
            .push(self.entries.len());
        self.entries.push((ty, item));
        Ok(())
    }
    pub fn find_unifying(&self, ty: TypeView<'_>) -> Result<Vec<&T>, &'static str> {
        self.find(ty, false)
    }
    /// Return stored signatures of which the query is a specialization.
    pub fn find_generalizations(&self, ty: TypeView<'_>) -> Result<Vec<&T>, &'static str> {
        self.find(ty, true)
    }
    fn find(&self, ty: TypeView<'_>, directional: bool) -> Result<Vec<&T>, &'static str> {
        self.store.check_type_expression(ty)?;
        let category = TypeCategory::of(ty);
        let mut matches = vec![];
        let mut visit = |i: usize| -> Result<(), &'static str> {
            let (p, value) = &self.entries[i];
            let mut m = TypeMatch::new(self.store);
            let found = if directional {
                m.specializes(p.view(), ty)
            } else {
                m.unify((Scope::LEFT, p.view()), (Scope::RIGHT, ty))?
            };
            if found {
                matches.push(value);
            }
            Ok(())
        };
        if category == TypeCategory::Variable {
            for i in 0..self.entries.len() {
                visit(i)?;
            }
        } else {
            let mut exact = self
                .buckets
                .get(&category)
                .into_iter()
                .flatten()
                .copied()
                .peekable();
            for &wild in self
                .buckets
                .get(&TypeCategory::Variable)
                .into_iter()
                .flatten()
            {
                while exact.peek().is_some_and(|&i| i < wild) {
                    visit(exact.next().unwrap())?;
                }
                visit(wild)?;
            }
            for i in exact {
                visit(i)?;
            }
        }
        Ok(matches)
    }
}
#[test]
fn open_signatures_survive_indexing_in_both_directions() {
    let k = TypeStore::new();
    let mut index = TypeFingerprintIndex::new(&k);
    let x = TypeExpression::variable(0);
    let b = TypeExpression::boolean();
    let f = x.clone().pi(x.clone()).unwrap();
    for (i, t) in [b.clone(), x.clone(), f, TypeExpression::empty(), b.clone()]
        .into_iter()
        .enumerate()
    {
        index.insert(t, i).unwrap();
    }
    assert_eq!(
        index.find_unifying(x.view()).unwrap(),
        vec![&0, &1, &2, &3, &4]
    );
    assert_eq!(index.find_generalizations(x.view()).unwrap(), vec![&1]);
    assert_eq!(index.find_unifying(b.view()).unwrap(), vec![&0, &1, &4]);
    let mismatch = b.pi(TypeExpression::empty()).unwrap();
    assert_eq!(
        index.find_generalizations(mismatch.view()).unwrap(),
        vec![&1]
    );
    let different = x.pi(TypeExpression::variable(1)).unwrap();
    assert_eq!(index.find_unifying(different.view()).unwrap(), vec![&1, &2]);
    assert_eq!(
        index.find_generalizations(different.view()).unwrap(),
        vec![&1]
    );
    assert!(index.insert(TypeExpression::universe(), 10).is_err());
}

#[test]
fn class_parameters_match_only_authorized_instances() {
    use crate::{
        acorn_type::{AcornType, TypeParam, Typeclass},
        module::ModuleId,
    };
    let mut store = TypeStore::new();
    let class = Typeclass {
        module_id: ModuleId(4),
        name: "Ordered".into(),
    };
    let cid = store.add_typeclass(&class);
    let concrete = store.add_type(&AcornType::Arbitrary(TypeParam {
        name: "S".into(),
        typeclass: Some(class),
    }));
    let concrete = store.type_expression(concrete).unwrap();
    let param = TypeExpression::atom(TypeAtom::Constrained(0, cid));
    let mut index = TypeFingerprintIndex::new(&store);
    index.insert(param.clone(), 1).unwrap();
    index.insert(concrete.clone(), 2).unwrap();
    assert_eq!(index.find_unifying(param.view()).unwrap(), [&1, &2]);
    assert_eq!(
        index.find_generalizations(concrete.view()).unwrap(),
        [&1, &2]
    );
    assert!(index
        .find_unifying(TypeExpression::boolean().view())
        .unwrap()
        .is_empty());
    assert!(index
        .insert(param.pi(TypeExpression::variable(0)).unwrap(), 3)
        .is_err());
}

#[test]
fn dependent_keys_retain_value_identity_and_domain() {
    use crate::{
        acorn_type::Datatype,
        atom::Symbol,
        module::ModuleId,
        term::{BOOL, EMPTY},
    };
    let mut k = TypeStore::new();
    let g = k
        .declare_indexed_family(Datatype::new(ModuleId(5), "At".into()), BOOL)
        .unwrap();
    let at = |a| {
        TypeExpression::atom(TypeAtom::Ground(g))
            .apply(TypeExpression::atom(a))
            .unwrap()
    };
    let x = at(TypeAtom::IndexVariable(0, BOOL));
    let yes = at(TypeAtom::Index(Symbol::True, BOOL));
    let no = at(TypeAtom::Index(Symbol::False, BOOL));
    let mut index = TypeFingerprintIndex::new(&k);
    index.insert(x, 0).unwrap();
    index.insert(yes, 1).unwrap();
    assert!(index
        .insert(at(TypeAtom::IndexVariable(1, EMPTY)), 2)
        .is_err());
    assert_eq!(index.find_generalizations(no.view()).unwrap(), [&0]);
    assert_eq!(
        index
            .find_unifying(at(TypeAtom::IndexVariable(2, BOOL)).view())
            .unwrap(),
        [&0, &1]
    );
}

#[test]
fn dependent_fingerprints_match_only_compatible_binders() {
    let k = TypeStore::new();
    let mut idx = TypeFingerprintIndex::new(&k);
    let id = k
        .signature(
            vec![TypeExpression::universe(), TypeExpression::bound(0)],
            TypeExpression::bound(1),
        )
        .unwrap();
    let ordinary = TypeExpression::boolean()
        .pi(TypeExpression::boolean())
        .unwrap();
    idx.insert(id.clone(), 1).unwrap();
    idx.insert(TypeExpression::variable(0), 2).unwrap();
    idx.insert(ordinary.clone(), 3).unwrap();
    assert_eq!(idx.find_generalizations(id.view()).unwrap(), [&1, &2]);
    assert_eq!(idx.find_unifying(ordinary.view()).unwrap(), [&2, &3]);
    assert!(idx.find_unifying(TypeExpression::bound(0).view()).is_err());
}

#[test]
fn specialize_a_curried_predicate_before_indexing_value_arguments() {
    use crate::acorn_type::{AcornType as A, TypeParam};
    let mut k = TypeStore::new();
    let p = TypeParam::unconstrained("T");
    let t = A::Variable(p.clone());
    let binary = A::functional(vec![t.clone(), t.clone()], A::Bool);
    let decl = A::functional(vec![binary, t.clone(), t], A::Bool);
    let sig = k.polymorphic_signature(&[p], &decl).unwrap();
    let b = TypeExpression::boolean();
    let concrete = k.specialize_signature(sig.view(), b.view()).unwrap();
    let (pred, rest) = concrete.view().split_pi().unwrap();
    assert_eq!(pred, rest);
    let mut index = TypeFingerprintIndex::new(&k);
    index.insert(concrete.clone(), 1).unwrap();
    index.insert(sig, 2).unwrap();
    assert_eq!(index.find_generalizations(concrete.view()).unwrap(), [&1]);
}
