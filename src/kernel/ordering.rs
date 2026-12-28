use crate::atom::{Atom, Symbol};
use std::cmp::Ordering;

/// Accumulate variable multiplicities only for the substitution-stable order.
/// The total order is used in every equality orientation, even in ground search.
#[derive(Default)]
pub(super) struct Weight {
    symbols: (u64, u64),
    variables: Vec<usize>,
}
impl Weight {
    #[inline]
    pub(super) fn add<const COUNT: bool>(&mut self, atom: Atom) {
        match atom {
            Atom::Variable(i) if COUNT => {
                let slot = usize::from(i);
                if self.variables.len() <= slot {
                    self.variables.resize(slot + 1, 0);
                }
                self.variables[slot] += 1;
            }
            Atom::Variable(_) => {}
            Atom::Symbol(s) => {
                let (id, tag) = match s {
                    Symbol::True => return,
                    Symbol::False => (0, 0),
                    Symbol::GlobalConstant(i) => (i, 0),
                    Symbol::ScopedConstant(i) => (i, 1),
                    Symbol::TypeApplication(i) => (i, 2),
                    Symbol::Synthetic(i) => (i, 3),
                };
                self.symbols.0 += 1;
                self.symbols.1 += 4 * u64::from(id) + tag;
            }
        }
    }
    fn dominates(&self, other: &Self) -> bool {
        self.variables.len() >= other.variables.len()
            && self
                .variables
                .iter()
                .zip(&other.variables)
                .all(|(l, r)| l >= r)
    }
    pub(super) fn compare<const COUNT: bool>(&self, other: &Self) -> Ordering {
        match self.symbols.cmp(&other.symbols) {
            Ordering::Less if COUNT && !other.dominates(self) => Ordering::Equal,
            Ordering::Greater if COUNT && !self.dominates(other) => Ordering::Equal,
            order => order,
        }
    }
}
