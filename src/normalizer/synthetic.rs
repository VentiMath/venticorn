// Modified for Venticorn.
use super::{AcornType, AtomId, Clause, Normalizer};
use std::{collections::HashMap, sync::Arc};

/// Exact normalized shape of a witness group within one normalizer.
/// Types matter even if simplification removed every use of a witness.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SyntheticKey {
    pub(super) types: Arc<[AcornType]>,
    pub(super) clauses: Vec<Clause>,
}

impl SyntheticKey {
    pub fn new(clauses: &[Clause], ids: &[AtomId], types: &[AcornType]) -> Result<Self, String> {
        if ids.is_empty() || ids.len() != types.len() {
            return Err("expected one type per witness".into());
        }
        // Keep the shared binder slots fixed when sorting conjuncts. Never
        // reorder the original clauses, which carry proof-step positions.
        let mut clauses: Vec<_> = Normalizer::generalize_witnesses(clauses, ids)?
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
    pub(super) ids: Vec<AtomId>,
    // Share the exact declaration order with the lookup key, including
    // parameters absent from the normalized clauses.
    pub(super) signatures: Arc<[AcornType]>,
    pub(super) clauses: Vec<Clause>,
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
pub(super) struct WitnessIndex {
    pub(super) by_id: HashMap<AtomId, Arc<SyntheticDefinition>>,
    pub(super) by_shape: HashMap<SyntheticKey, Arc<SyntheticDefinition>>,
}

impl WitnessIndex {
    // Preserve each identity for replay. Structural lookup can reuse the
    // first definition without redirecting later allocations to that owner.
    pub(super) fn register(&mut self, key: SyntheticKey, info: Arc<SyntheticDefinition>) {
        for id in info.ids() {
            self.by_id.insert(*id, Arc::clone(&info));
        }
        self.by_shape.entry(key).or_insert(info);
    }
}
