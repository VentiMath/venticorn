//! Immutable lexical authority for proof search and verification reuse.
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::acorn_type::{AcornType, Datatype, Typeclass};
use crate::module::ModuleId;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MembershipKey {
    pub(crate) data: Datatype,
    pub(crate) class: Typeclass,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProofScope {
    /// The module declaring the implementation, independent of the data owner.
    pub(crate) implementations: Arc<BTreeMap<MembershipKey, ModuleId>>,
    /// A scheme authorizes only the applications satisfying its argument bounds.
    pub(crate) schemes: Arc<BTreeMap<MembershipKey, Vec<crate::acorn_type::TypeParam>>>,
    pub(crate) memberships: Arc<BTreeSet<MembershipKey>>,
    pub(crate) denied_memberships: Arc<BTreeSet<MembershipKey>>,
    /// Canonical transitive bases of each visible interface, including imports.
    pub(crate) ancestors: Arc<BTreeMap<Typeclass, BTreeSet<Typeclass>>>,
    /// Values bound in this lexical context. Never inherited from an import.
    pub(crate) inputs: Arc<BTreeSet<AcornType>>,
    /// A nullary constructor or closed construction independent of family arguments.
    pub(crate) nullary: Arc<BTreeSet<Datatype>>,
    /// An interface that exports a value of its representative type.
    pub(crate) providers: Arc<BTreeSet<Typeclass>>,
    pub(crate) imports: Arc<Vec<ModuleId>>,
}

impl ProofScope {
    pub(crate) fn record_input(&mut self, ty: &AcornType) {
        // An abstract concrete datatype may be empty just like a rigid parameter.
        if !ty.has_generic() && !self.inhabited(ty) {
            Arc::make_mut(&mut self.inputs).insert(ty.clone());
        }
    }

    /// A rigid parameter has no default element. Only a value in scope
    /// can justify a fresh unconstrained choice of that type.
    pub(crate) fn inhabited(&self, ty: &AcornType) -> bool {
        match ty {
            AcornType::Index(_) | AcornType::Empty | AcornType::Variable(_) => false,
            AcornType::Bool => true,
            AcornType::Arbitrary(param) => {
                self.has_input(ty)
                    || param.typeclass.as_ref().is_some_and(|bound| {
                        self.providers.contains(bound)
                            || self
                                .ancestors
                                .get(bound)
                                .is_some_and(|bases| !bases.is_disjoint(&self.providers))
                    })
            }
            AcornType::Data(owner, _) => {
                // Arity is not evidence. In particular, a type axiom promises
                // no constructor, and a family may have other empty fields.
                !ty.has_generic() && (self.nullary.contains(owner) || self.has_input(ty))
            }
            AcornType::Function(f) => {
                !ty.has_generic()
                    && (self.has_input(ty)
                        || f.arg_types.contains(&f.return_type)
                        || self.inhabited(&f.return_type))
            }
        }
    }

    pub(crate) fn record_provider(&mut self, owner: Typeclass) {
        Arc::make_mut(&mut self.providers).insert(owner);
    }

    pub(crate) fn record_nullary(&mut self, data: Datatype) {
        Arc::make_mut(&mut self.nullary).insert(data);
    }

    pub(crate) fn has_input(&self, ty: &AcornType) -> bool {
        self.inputs.contains(ty)
    }

    // These records describe visible declarations, not proof certificates.
    pub fn has_membership(&self, module: ModuleId, name: &str, class: &Typeclass) -> bool {
        let key = MembershipKey {
            data: Datatype::new(module, name.to_string()),
            class: class.clone(),
        };
        self.memberships.contains(&key) && !self.denied_memberships.contains(&key)
    }

    pub fn has_class_membership(&self, data: &Datatype, class: &Typeclass) -> bool {
        self.has_membership(data.module_id, &data.name, class)
    }

    pub(crate) fn record_bases(&mut self, class: &Typeclass, bases: &BTreeSet<Typeclass>) {
        if !bases.is_empty() {
            Arc::make_mut(&mut self.ancestors).insert(class.clone(), bases.clone());
        }
    }

    /// Check strict ancestry by canonical class identity in this snapshot.
    pub fn extends(&self, child: &Typeclass, base: &Typeclass) -> bool {
        crate::type_unifier::TypeclassRegistry::extends(self, child, base)
    }

    pub fn imports(&self) -> &[ModuleId] {
        &self.imports
    }

    #[cfg(test)]
    pub(crate) fn record_instance(&mut self, module: ModuleId, name: &str, class: &Typeclass) {
        self.record_implementation(Datatype::new(module, name.to_owned()), class, module);
    }

    pub(crate) fn record_implementation(
        &mut self,
        data: Datatype,
        class: &Typeclass,
        owner: ModuleId,
    ) {
        let key = MembershipKey {
            data,
            class: class.clone(),
        };
        Arc::make_mut(&mut self.memberships).insert(key.clone());
        Arc::make_mut(&mut self.implementations).insert(key, owner);
    }

    pub(crate) fn implementation(&self, data: &Datatype, class: &Typeclass) -> Option<ModuleId> {
        let key = MembershipKey {
            data: data.clone(),
            class: class.clone(),
        };
        self.implementations.get(&key).copied()
    }

    pub(crate) fn deny_instance(&mut self, module: ModuleId, name: &str, class: &Typeclass) {
        Arc::make_mut(&mut self.denied_memberships).insert(MembershipKey {
            data: Datatype::new(module, name.to_string()),
            class: class.clone(),
        });
    }

    pub(crate) fn import(&mut self, module: ModuleId) {
        if !self.imports.contains(&module) {
            Arc::make_mut(&mut self.imports).push(module);
        }
    }

    pub(crate) fn include_memberships(&mut self, imported: &ProofScope) {
        if !imported.schemes.is_empty() {
            let schemes = Arc::make_mut(&mut self.schemes);
            for (key, params) in imported.schemes.iter() {
                schemes.entry(key.clone()).or_insert_with(|| params.clone());
            }
        }
        if !imported.providers.is_subset(&self.providers) {
            Arc::make_mut(&mut self.providers).extend(imported.providers.iter().cloned());
        }
        if !imported.nullary.is_subset(&self.nullary) {
            Arc::make_mut(&mut self.nullary).extend(imported.nullary.iter().cloned());
        }
        if !imported.ancestors.is_empty() {
            let visible = Arc::make_mut(&mut self.ancestors);
            for (class, bases) in imported.ancestors.iter() {
                visible
                    .entry(class.clone())
                    .or_insert_with(|| bases.clone());
            }
        }
        if !imported.implementations.is_empty() {
            let owners = Arc::make_mut(&mut self.implementations);
            for (key, owner) in imported.implementations.iter() {
                owners.entry(key.clone()).or_insert(*owner);
            }
        }
        if !imported.memberships.is_subset(&self.memberships) {
            Arc::make_mut(&mut self.memberships).extend(imported.memberships.iter().cloned());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::acorn_type::TypeParam;

    #[test]
    fn inputs_are_lexical_and_do_not_export() {
        let t = AcornType::Arbitrary(TypeParam::unconstrained("T"));
        let mut outer = ProofScope::default();
        let mut inner = outer.clone();
        inner.record_input(&t);
        assert!(inner.has_input(&t));
        outer.include_memberships(&inner);
        assert!(!outer.has_input(&t));
        assert!(!inner.has_input(&AcornType::Arbitrary(TypeParam::unconstrained("U"))));
    }
}
