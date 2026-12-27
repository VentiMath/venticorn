// Modified for Venticorn.
use super::{
    atom::{Atom, AtomId},
    typed_clause::Clause,
    typed_literal::Literal,
};
/// The fate of one source literal under inference and normalization.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum LiteralTrace {
    Output { index: usize, flipped: bool },
    Eliminated { step: usize, flipped: bool },
    Impossible,
}

/// One entry for each input position, even when several inputs merge.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct ClauseTrace(Vec<LiteralTrace>);

impl ClauseTrace {
    pub fn new(entries: Vec<LiteralTrace>) -> Self {
        Self(entries)
    }
    pub fn identity(count: usize) -> Self {
        Self(
            (0..count)
                .map(|index| LiteralTrace::Output {
                    index,
                    flipped: false,
                })
                .collect(),
        )
    }
    pub fn as_slice(&self) -> &[LiteralTrace] {
        &self.0
    }
    pub fn into_inner(self) -> Vec<LiteralTrace> {
        self.0
    }
    /// Validate a normalization trace. Simplification traces may additionally
    /// remove literals using evidence and must be checked during replay.
    pub fn validate(&self, inputs: &[Literal], result: &Clause) {
        use crate::term::Term;
        use std::collections::HashMap;
        fn compare(
            a: &Term,
            b: &Term,
            vars: &mut HashMap<AtomId, AtomId>,
            reverse: &mut HashMap<AtomId, AtomId>,
        ) {
            assert_eq!(
                (a.get_term_type(), a.get_head_type(), a.args().len()),
                (b.get_term_type(), b.get_head_type(), b.args().len())
            );
            match (a.head(), b.head()) {
                (Atom::Variable(x), Atom::Variable(y)) => {
                    assert_eq!(*vars.entry(x).or_insert(y), y);
                    assert_eq!(*reverse.entry(y).or_insert(x), x);
                }
                _ => assert_eq!(a.head(), b.head()),
            }
            for (x, y) in a.args().iter().zip(b.args()) {
                compare(x, y, vars, reverse);
            }
        }
        assert_eq!(self.len(), inputs.len());
        let mut covered = vec![false; result.len()];
        let (mut vars, mut reverse) = (HashMap::new(), HashMap::new());
        for (entry, lit) in self.iter().zip(inputs) {
            match *entry {
                LiteralTrace::Output { index, flipped } => {
                    let target = &result.literals[index];
                    assert_eq!(lit.positive, target.positive);
                    let (left, right) = lit.oriented_terms(!flipped);
                    compare(left, &target.left, &mut vars, &mut reverse);
                    compare(right, &target.right, &mut vars, &mut reverse);
                    covered[index] = true;
                }
                LiteralTrace::Impossible => assert!(lit.is_impossible()),
                LiteralTrace::Eliminated { .. } => panic!("elimination requires proof evidence"),
            }
        }
        assert!(
            covered.into_iter().all(|b| b),
            "unaccounted output in {result}"
        );
    }

    pub(crate) fn advance(&mut self, changes: &[LiteralTrace]) {
        Self::compose_entries(&mut self.0, changes)
    }
    pub fn compose(&mut self, next: &Self) {
        self.advance(next.as_slice());
    }
}

impl std::ops::Deref for ClauseTrace {
    type Target = [LiteralTrace];
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl ClauseTrace {
    pub(crate) fn compose_entries(trace: &mut [LiteralTrace], next: &[LiteralTrace]) {
        for entry in trace {
            let LiteralTrace::Output { index, flipped } = *entry else {
                continue;
            };
            *entry = next[index];
            if flipped {
                match entry {
                    LiteralTrace::Output { flipped, .. }
                    | LiteralTrace::Eliminated { flipped, .. } => *flipped = !*flipped,
                    LiteralTrace::Impossible => (),
                }
            }
        }
    }
}

impl LiteralTrace {
    pub fn step_id(&self) -> Option<usize> {
        match *self {
            Self::Eliminated { step, .. } => Some(step),
            _ => None,
        }
    }
}
