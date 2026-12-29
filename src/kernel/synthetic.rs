// Modified for Venticorn.
use crate::{
    acorn_type::AcornType,
    atom::{Atom, AtomId},
    clause::Clause,
};
use std::{collections::HashMap, sync::Arc};

/// Exact normalized shape of a witness group within one normalizer.
/// Types matter even if simplification removed every use of a witness.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SyntheticKey {
    pub(crate) types: Arc<[AcornType]>,
    pub(crate) clauses: Vec<Clause>,
}

impl SyntheticKey {
    pub fn new(clauses: &[Clause], ids: &[AtomId], types: &[AcornType]) -> Result<Self, String> {
        if ids.is_empty() || ids.len() != types.len() {
            return Err("expected one type per witness".into());
        }
        // Keep the shared binder slots fixed when sorting conjuncts. Never
        // reorder the original clauses, which carry proof-step positions.
        let mut clauses: Vec<_> = generalize_witnesses(clauses, ids)?
            .into_iter()
            .map(|c| c.canonical_with_prefix(ids.len()))
            .collect();
        clauses.sort_unstable_by(|a, b| a.literals.cmp(&b.literals));
        Ok(Self {
            types: Arc::from(types),
            clauses,
        })
    }
}

/// The clauses and symbols introduced together by one normalization.
/// Its concrete symbols remain distinct from the
/// symbols of any later normalization, including an identical statement.
#[derive(Debug)]
pub struct SyntheticDefinition {
    pub(crate) ids: Vec<AtomId>,
    // Share the exact declaration order with the lookup key, including
    // parameters absent from the normalized clauses.
    pub(crate) signatures: Arc<[AcornType]>,
    pub(crate) clauses: Vec<Clause>,
}

impl std::fmt::Display for SyntheticDefinition {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "witnesses {:?} satisfying ", self.ids)?;
        if self.clauses.is_empty() {
            return f.write_str("true");
        }
        for (i, clause) in self.clauses.iter().enumerate() {
            if i != 0 {
                f.write_str(" and ")?;
            }
            write!(f, "({clause})")?;
        }
        Ok(())
    }
}

impl SyntheticDefinition {
    pub(crate) fn declarations(&self) -> impl Iterator<Item = (AtomId, &AcornType)> {
        self.ids.iter().copied().zip(self.signatures.iter())
    }

    pub fn ids(&self) -> &[AtomId] {
        &self.ids
    }
    /// One definition may expand into several clauses. They share the
    /// same existential witnesses, with universal variables local to each clause.
    pub fn clauses(&self) -> &[Clause] {
        &self.clauses
    }
}

#[derive(Clone, Default)]
pub(crate) struct WitnessIndex {
    pub(crate) by_id: HashMap<AtomId, Arc<SyntheticDefinition>>,
    pub(crate) by_shape: HashMap<SyntheticKey, Arc<SyntheticDefinition>>,
}

impl WitnessIndex {
    // Preserve each identity for replay. Structural lookup can reuse the
    // first definition without redirecting later allocations to that owner.
    pub(crate) fn register(&mut self, key: SyntheticKey, info: Arc<SyntheticDefinition>) {
        for id in info.ids() {
            self.by_id.insert(*id, Arc::clone(&info));
        }
        self.by_shape.entry(key).or_insert(info);
    }
}

pub(crate) fn generalize_witnesses(
    clauses: &[Clause],
    ids: &[AtomId],
) -> Result<Vec<Clause>, String> {
    let symbols: Vec<_> = ids
        .iter()
        .copied()
        .map(|id| Atom::Symbol(crate::atom::Symbol::Synthetic(id)))
        .collect();
    let prefix = crate::atom::VariablePrefix::new(&symbols)?;
    clauses
        .iter()
        .map(|clause| clause.with_variable_prefix(&prefix).map_err(str::to_owned))
        .collect()
}

#[test]
fn witness_keys_ignore_order_but_keep_multiplicity_and_prefix() {
    use crate::{
        literal::Literal,
        term::{Term, BOOL},
    };
    let clause = |id| {
        Clause::new(vec![Literal::positive(Term::atom(
            BOOL,
            Atom::Symbol(crate::atom::Symbol::Synthetic(id)),
        ))])
    };
    let key = |rows: &[Clause], ids: &[AtomId]| {
        SyntheticKey::new(rows, ids, &[AcornType::Bool, AcornType::Bool]).unwrap()
    };
    let a = key(&[clause(3), clause(4), clause(4)], &[3, 4]);
    assert_eq!(a, key(&[clause(9), clause(9), clause(8)], &[8, 9]));
    assert_ne!(a, key(&[clause(9), clause(9), clause(8)], &[9, 8]));
    assert_ne!(a, key(&[clause(8), clause(9)], &[8, 9]));
}
