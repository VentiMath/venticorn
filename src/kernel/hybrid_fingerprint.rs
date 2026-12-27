// Modified for Venticorn.
//! Differential checks use insertion positions so duplicate payloads remain distinct.
use super::unifier::{Scope, Unifier};
use super::{application_fingerprint as new, argument_fingerprint as old};
use crate::{literal::Literal, term::Term};

#[derive(Clone, Debug)]
pub struct FingerprintUnifier<T> {
    old: old::FingerprintUnifier<usize>,
    new: new::FingerprintUnifier<usize>,
    entries: Vec<(Term, T)>,
}
impl<T> FingerprintUnifier<T> {
    pub fn new() -> Self {
        Self {
            old: old::FingerprintUnifier::new(),
            new: new::FingerprintUnifier::new(),
            entries: vec![],
        }
    }
    pub fn insert(&mut self, term: &Term, value: T) {
        let key = self.entries.len();
        self.old.insert(term, key);
        self.new.insert(term, key);
        self.entries.push((term.clone(), value));
    }
    pub fn find_unifying(&self, term: &Term) -> Vec<&T> {
        let old = self.old.find_unifying(term);
        let new = self.new.find_unifying(term);
        let seen: fxhash::FxHashSet<_> = new.iter().copied().copied().collect();
        for &id in old {
            if !seen.contains(&id) {
                let other = &self.entries[id].0;
                assert!(
                    !Unifier::new().unify(Scope::LEFT, term, Scope::RIGHT, other),
                    "lost unifier match {term:?} against {other:?}"
                );
            }
        }
        new.into_iter().map(|i| &self.entries[*i].1).collect()
    }
}
#[derive(Clone)]
pub struct FingerprintSpecializer<T> {
    old: old::FingerprintSpecializer<usize>,
    new: new::FingerprintSpecializer<usize>,
    entries: Vec<(Literal, T)>,
}
impl<T> FingerprintSpecializer<T> {
    pub fn new() -> Self {
        Self {
            old: old::FingerprintSpecializer::new(),
            new: new::FingerprintSpecializer::new(),
            entries: vec![],
        }
    }
    pub fn insert(&mut self, lit: &Literal, value: T) {
        let key = self.entries.len();
        self.old.insert(lit, key);
        self.new.insert(lit, key);
        self.entries.push((lit.clone(), value));
    }
    pub fn find_specializing(&self, l: &Term, r: &Term) -> Vec<&T> {
        let old = self.old.find_specializing(l, r);
        let new = self.new.find_specializing(l, r);
        let seen: fxhash::FxHashSet<_> = new.iter().copied().copied().collect();
        for &id in old {
            if !seen.contains(&id) {
                let lit = &self.entries[id].0;
                assert!(
                    !specializes(l, r, lit),
                    "lost literal match {l:?} = {r:?} against {lit:?}"
                );
            }
        }
        new.into_iter().map(|i| &self.entries[*i].1).collect()
    }
}
#[test]
fn comparisons_preserve_duplicate_values() {
    let pattern = Term::parse("x0(c2)");
    let target = Term::parse("c1(c3,c2)");
    let mut index = FingerprintUnifier::new();
    for _ in 0..2 {
        index.insert(&target, 9);
    }
    assert_eq!(index.find_unifying(&pattern), vec![&9, &9]);
    let lit = Literal::parse("c1(c2) = c2");
    let mut pairs = FingerprintSpecializer::new();
    for _ in 0..2 {
        pairs.insert(&lit, 3);
    }
    assert_eq!(pairs.find_specializing(&lit.left, &lit.right), vec![&3, &3]);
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
