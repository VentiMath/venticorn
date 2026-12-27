// Modified for Venticorn.
//! Differential checks use insertion positions so duplicate payloads remain distinct.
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
        for id in old {
            if !new.contains(&id) {
                eprintln!(
                    "Candidate omitted by application filter: {:?}",
                    self.entries[*id].0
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
        for id in old {
            if !new.contains(&id) {
                eprintln!(
                    "Literal omitted by application filter: {:?}",
                    self.entries[*id].0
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
