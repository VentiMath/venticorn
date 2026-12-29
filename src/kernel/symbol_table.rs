// Modified for Venticorn.
use std::{collections::HashMap, sync::Arc};

use crate::acorn_type::AcornType;
use crate::acorn_value::{AcornValue, ConstantInstance};
use crate::atom::{Atom, AtomId, Symbol};
use crate::clause::Clause;
use crate::constant_map::ConstantMap;
use crate::literal::Literal;
use crate::names::GlobalName;
use crate::term::{ClosedType, Term};
use crate::type_store::TypeStore;

// Check the first-order type boundary before assigning prover type IDs.
pub(crate) fn check_normalized_type(acorn_type: &AcornType) -> Result<(), String> {
    match acorn_type {
        AcornType::Index(v) => check_normalized_type(&v.get_type()),
        AcornType::Data(_, actuals) => {
            for actual in actuals {
                check_normalized_type(actual)?;
            }
            Ok(())
        }
        AcornType::Function(function) => {
            if function.arg_types.is_empty() {
                return Err(format!("Function type {} has no arguments", function));
            }
            for argument in &function.arg_types {
                check_normalized_type(argument)?;
            }
            if function.return_type.is_functional() {
                return Err(format!(
                    "Function type has a functional return type: {}",
                    function
                ));
            }
            check_normalized_type(&function.return_type)
        }
        AcornType::Variable(..) => Err(format!(
            "Type variables must be instantiated before normalization: {}",
            acorn_type
        )),
        AcornType::Bool | AcornType::Empty | AcornType::Arbitrary(..) => Ok(()),
    }
}

/// Control which constants may be introduced while converting a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NewConstantType {
    Global,
    Local,
    Disallowed,
}

impl From<bool> for NewConstantType {
    fn from(local: bool) -> Self {
        if local {
            Self::Local
        } else {
            Self::Global
        }
    }
}

// Application identity is the canonical declaration and its ordered
// arguments. A mismatched residual type is an error, never a new symbol.
// Borrow the same view for lookup without allocating or cloning either part.
trait ApplicationKey {
    fn parts(&self) -> (&GlobalName, &[AcornType]);
}
impl ApplicationKey for ConstantInstance {
    fn parts(&self) -> (&GlobalName, &[AcornType]) {
        (self.global_name(), &self.params)
    }
}
impl PartialEq for dyn ApplicationKey + '_ {
    fn eq(&self, other: &Self) -> bool {
        self.parts() == other.parts()
    }
}
impl Eq for dyn ApplicationKey + '_ {}
impl std::hash::Hash for dyn ApplicationKey + '_ {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.parts().hash(state);
    }
}
#[derive(Clone)]
struct Application(Arc<ConstantInstance>);
impl<'a> std::borrow::Borrow<dyn ApplicationKey + 'a> for Application {
    fn borrow(&self) -> &(dyn ApplicationKey + 'a) {
        self.0.as_ref()
    }
}
impl PartialEq for Application {
    fn eq(&self, other: &Self) -> bool {
        self.0.parts() == other.0.parts()
    }
}
impl Eq for Application {}
impl std::hash::Hash for Application {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.parts().hash(state);
    }
}

/// Own the rich constant and type identities used by one normalizer.
///
/// The component maps retain their checked interning and reverse lookups. Their
/// public compatibility APIs remain available, while production normalization
/// uses this single owner. Equality assumptions remain explicit proof clauses;
/// production normalization does not activate the explicit low-level alias API.
#[derive(Clone)]
pub struct SymbolTable {
    constants: ConstantMap,
    types: Arc<TypeStore>,
    // Checked applications include aliases with a concrete implementation.
    monomorph_to_id: HashMap<Application, (Symbol, ClosedType)>,

    // Reverse entries retain every ordered actual and the canonical owner.
    id_to_monomorph: Vec<(Arc<ConstantInstance>, ClosedType)>,
    // A declared name can precede its first typed occurrence.
    global_types: Vec<Option<ClosedType>>,
    local_types: Vec<Option<ClosedType>>,
    synthetic_types: Vec<ClosedType>,
}

impl SymbolTable {
    pub fn new() -> Self {
        Self {
            constants: ConstantMap::new(),
            types: Arc::new(TypeStore::new()),
            id_to_monomorph: vec![],
            monomorph_to_id: HashMap::new(),
            global_types: vec![],
            local_types: vec![],
            synthetic_types: vec![],
        }
    }

    pub fn get_symbol(&self, name: &GlobalName) -> Option<Symbol> {
        self.constants.symbol_for_name(name)
    }

    /// Look up a head in its own namespace. Untyped declarations and
    /// indices outside the current table have no usable signature.
    pub fn symbol_type(&self, symbol: Symbol) -> Option<ClosedType> {
        match symbol {
            Symbol::True | Symbol::False => Some(crate::term::BOOL),
            Symbol::GlobalConstant(i) => self.global_types.get(usize::from(i)).copied().flatten(),
            Symbol::ScopedConstant(i) => self.local_types.get(usize::from(i)).copied().flatten(),
            Symbol::TypeApplication(i) => {
                self.id_to_monomorph.get(usize::from(i)).map(|(_, ty)| *ty)
            }
            Symbol::Synthetic(i) => self.synthetic_types.get(usize::from(i)).copied(),
        }
    }

    /// Imported examples need not have an unqualified binding here.
    /// Only typed heads already present in this premise universe qualify.
    pub(crate) fn registered_example(&self, ty: ClosedType) -> Option<Term> {
        let symbol = if let Some(i) = self.local_types.iter().position(|t| *t == Some(ty)) {
            Symbol::ScopedConstant(i.try_into().ok()?)
        } else if let Some(i) = self.global_types.iter().position(|t| *t == Some(ty)) {
            Symbol::GlobalConstant(i.try_into().ok()?)
        } else {
            let i = self.id_to_monomorph.iter().position(|(_, t)| *t == ty)?;
            Symbol::TypeApplication(i.try_into().ok()?)
        };
        Some(Term::atom(ty, Atom::Symbol(symbol)))
    }

    pub(crate) fn synthetic_types(&self) -> &[ClosedType] {
        &self.synthetic_types
    }

    pub(crate) fn truncate_synthetics(&mut self, count: usize) {
        self.synthetic_types.truncate(count);
    }

    pub fn declare_synthetic(&mut self, ty: ClosedType) -> Result<Symbol, String> {
        let id = AtomId::try_from(self.synthetic_types.len())
            .map_err(|_| "too many skolem constants")?;
        self.try_get_type(ty).ok_or("unknown synthetic type")?;
        self.synthetic_types.push(ty);
        Ok(Symbol::Synthetic(id))
    }

    /// Intern the complete canonical identity with the existing locality rule.
    pub fn add_constant(&mut self, name: GlobalName, local: bool) -> Atom {
        self.constants.add_constant_named(name, local)
    }

    /// Compatibility spelling for callers already using typed constant names.
    pub fn add_constant_named(&mut self, name: GlobalName, local: bool) -> Atom {
        self.add_constant(name, local)
    }

    pub(crate) fn read_constant(&self, c: &ConstantInstance) -> Result<Term, String> {
        check_normalized_type(&c.instance_type)?;
        for argument in &c.params {
            check_normalized_type(argument)?;
        }
        if c.global_name().is_internal() {
            if !c.params.is_empty() {
                return Err("skolem witnesses cannot have type arguments".into());
            }
            let index = c
                .global_name()
                .synthetic_id()
                .ok_or("invalid structured skolem name")?;
            let symbol = Symbol::Synthetic(index);
            let type_id = self
                .symbol_type(symbol)
                .ok_or("unknown skolem identifier or mismatched type")?;
            if self.get_type(type_id) != &c.instance_type {
                return Err("unknown skolem identifier or mismatched type".into());
            }
            Ok(Term::atom(type_id, Atom::Symbol(symbol)))
        } else if c.params.is_empty() {
            self.known_constant(c)
        } else {
            self.known_monomorph(c)
                .ok_or_else(|| format!("unrecognized instance: {c}"))
        }
    }

    fn register_constant(
        &mut self,
        c: &ConstantInstance,
        policy: NewConstantType,
    ) -> Result<(), String> {
        if policy == NewConstantType::Disallowed || c.global_name().is_internal() {
            return self.read_constant(c).map(|_| ());
        }
        check_normalized_type(&c.instance_type)?;
        for arg in &c.params {
            check_normalized_type(arg)?;
        }
        if c.params.is_empty() {
            self.term_from_constant(c, policy == NewConstantType::Local)?;
        } else {
            self.register_monomorph(c)?;
        }
        Ok(())
    }

    /// Register just the goal's constant identities, in occurrence order.
    /// Witnesses still have to exist with their exact monomorphic type.
    pub(crate) fn register_goal_constants(&mut self, goal: &AcornValue) -> Result<(), String> {
        let mut result = Ok(());
        goal.for_each_constant(&mut |c| {
            if result.is_ok() {
                result = self.register_constant(c, NewConstantType::Local);
                if result.is_ok() {
                    for ty in &c.params {
                        self.add_type(ty);
                    }
                }
            }
        });
        result
    }

    /// Register resolved occurrences in the same order as the lowered value.
    pub(crate) fn add_from(
        &mut self,
        value: &AcornValue,
        policy: NewConstantType,
    ) -> Result<(), String> {
        let mut result = Ok(());
        value.for_each_constant(&mut |c| {
            if result.is_ok() {
                result = self.register_constant(c, policy);
            }
        });
        if result.is_err() {
            return result;
        }
        value.for_each_type(&mut |ty| {
            if result.is_ok() {
                result = check_normalized_type(ty).map(|()| {
                    self.add_type(ty);
                });
            }
        });
        result
    }

    fn known_constant(&self, constant: &ConstantInstance) -> Result<Term, String> {
        let name = constant.global_name();
        let atom = self
            .constants
            .symbol_for_name(name)
            .ok_or_else(|| format!("unrecognized constant: {name}"))?;
        let ty = self
            .symbol_type(atom)
            .ok_or_else(|| format!("missing type for {name}"))?;
        if self.get_type(ty) != &constant.instance_type {
            return Err("constant identity already has a different type".into());
        }
        Ok(Term::atom(ty, Atom::Symbol(atom)))
    }

    /// Intern a fixed non-generic constant while recording its effective type.
    pub fn term_from_constant(
        &mut self,
        constant: &ConstantInstance,
        local: bool,
    ) -> Result<Term, String> {
        if !constant.params.is_empty() || constant.global_name().is_internal() {
            return Err("expected a non-parameterized ordinary constant".into());
        }
        if !constant.instance_type.is_normalized() {
            return Err("constant type is not normalized".into());
        }
        let atom = self.constants.intern(constant.key(), local);
        if let Some(id) = self.symbol_type(atom) {
            if self.get_type(id) != &constant.instance_type {
                return Err("constant identity already has a different type".into());
            }
            return Ok(Term::atom(id, Atom::Symbol(atom)));
        }
        let type_id = self.add_type(&constant.instance_type);
        let (table, i) = match atom {
            Symbol::GlobalConstant(i) => (&mut self.global_types, usize::from(i)),
            Symbol::ScopedConstant(i) => (&mut self.local_types, usize::from(i)),
            _ => return Err("expected an ordinary symbol".into()),
        };
        if table.len() <= i {
            table.resize(i + 1, None);
        }
        table[i] = Some(type_id);
        Ok(Term::atom(type_id, Atom::Symbol(atom)))
    }

    /// Explicit low-level alias registration; this operation grants no proof authority.
    /// The caller must separately establish the defining equality. The target must
    /// have a recorded matching type, and an emitted conflicting atom is never replaced.
    pub fn alias_monomorph(
        &mut self,
        instance: ConstantInstance,
        target: &GlobalName,
        constant_type: &AcornType,
    ) -> Result<(), String> {
        Self::check_alias_metadata(&instance, target, constant_type)?;
        let atom = self
            .constants
            .symbol_for_name(target)
            .ok_or("alias target is not registered")?;
        let type_id = self
            .symbol_type(atom)
            .ok_or("alias target has no recorded type")?;
        if self.get_type(type_id) != constant_type {
            return Err("alias target has a different type".into());
        }
        self.record_alias(instance, atom, type_id)
    }

    fn check_alias_metadata(
        instance: &ConstantInstance,
        target: &GlobalName,
        constant_type: &AcornType,
    ) -> Result<(), String> {
        if instance.params.is_empty()
            || instance.global_name().is_internal()
            || target.is_internal()
            || &instance.instance_type != constant_type
            || !constant_type.is_normalized()
            || instance.params.iter().any(|actual| !actual.is_normalized())
        {
            return Err("invalid instantiated alias type metadata".into());
        }
        AcornValue::Constant(instance.clone()).validate()?;
        Ok(())
    }

    pub(crate) fn alias_monomorph_to_constant(
        &mut self,
        instance: ConstantInstance,
        target: &ConstantInstance,
    ) -> Result<(), String> {
        Self::check_alias_metadata(&instance, target.global_name(), &target.instance_type)?;
        if !target.params.is_empty() {
            return Err("alias target must be a non-parameterized constant".into());
        }
        if let Some(&(atom, type_id)) = self.monomorph_to_id.get(&instance as &dyn ApplicationKey) {
            if self.constants.symbol_for_name(target.global_name()) != Some(atom)
                || self.get_type(type_id) != &target.instance_type
            {
                return Err("instantiated constant already has a different atom".into());
            }
        }
        self.term_from_constant(target, false)?;
        self.alias_monomorph(instance, target.global_name(), &target.instance_type)
    }

    pub fn has_constant_named(&self, name: &GlobalName) -> bool {
        self.constants.has_constant_named(name)
    }

    pub fn name_for_global_id(&self, id: AtomId) -> &GlobalName {
        self.constants.name_for_global_id(id)
    }

    pub fn name_for_local_id(&self, id: AtomId) -> &GlobalName {
        self.constants.name_for_local_id(id)
    }

    /// Assign a type ID, preserving the normalized-type check and reserved IDs.
    pub fn declare_constructor(
        &mut self,
        data: crate::acorn_type::Datatype,
        arity: usize,
    ) -> Result<super::closed_type::GroundTypeId, &'static str> {
        Arc::make_mut(&mut self.types).declare_constructor(data, arity)
    }

    pub fn add_type(&mut self, acorn_type: &AcornType) -> ClosedType {
        // A hit must not detach the shared declarations of a replay branch.
        if Arc::strong_count(&self.types) > 1 {
            if let Some(id) = self.types.lookup(acorn_type) {
                return id;
            }
        }
        Arc::make_mut(&mut self.types).add_type(acorn_type)
    }

    /// Resolve a type without assigning a new identity.
    pub fn get_closed_type(&self, ty: &AcornType) -> Result<ClosedType, String> {
        self.types.get_closed_type(ty)
    }

    pub(crate) fn try_get_type(&self, id: ClosedType) -> Option<&AcornType> {
        self.types.try_get_type(id)
    }

    pub fn get_type(&self, id: ClosedType) -> &AcornType {
        self.types.get_type(id)
    }

    pub fn check_term(&self, term: &Term) {
        self.types.check_term(term);
    }

    pub fn check_literal(&self, literal: &Literal) {
        self.types.check_literal(literal);
    }

    pub fn check_clause(&self, clause: &Clause) {
        self.types.check_clause(clause);
    }

    pub(crate) fn known_monomorph(&self, instance: &ConstantInstance) -> Option<Term> {
        self.monomorph_mapping(instance)
            .map(|(atom, ty)| Term::atom(ty, Atom::Symbol(atom)))
    }

    // The supplied instance must be fully monomorphic.
    pub fn term_from_monomorph(&mut self, instance: &ConstantInstance) -> Term {
        let (atom, ty) = self
            .register_monomorph(instance)
            .expect("too many monomorphic instances");
        Term::atom(ty, Atom::Symbol(atom))
    }

    /// Reuse explicit aliases and retain the complete parameter list in the key.
    pub(crate) fn register_monomorph(
        &mut self,
        instance: &ConstantInstance,
    ) -> Result<(Symbol, ClosedType), String> {
        if let Some(&mapping) = self.monomorph_to_id.get(instance as &dyn ApplicationKey) {
            if self.get_type(mapping.1) != &instance.instance_type {
                return Err("type application has a conflicting result type".into());
            }
            return Ok(mapping);
        }
        let id = AtomId::try_from(self.id_to_monomorph.len())
            .map_err(|_| "too many monomorphic instances")?;
        let mapping = (
            Symbol::TypeApplication(id),
            self.add_type(&instance.instance_type),
        );
        let applied = Arc::new(instance.clone());
        self.id_to_monomorph.push((applied.clone(), mapping.1));
        self.monomorph_to_id.insert(Application(applied), mapping);
        Ok(mapping)
    }

    pub(crate) fn monomorph_mapping(
        &self,
        instance: &ConstantInstance,
    ) -> Option<(Symbol, ClosedType)> {
        self.monomorph_to_id
            .get(instance as &dyn ApplicationKey)
            .copied()
            .filter(|(_, ty)| self.get_type(*ty) == &instance.instance_type)
    }

    fn record_alias(
        &mut self,
        instance: ConstantInstance,
        atom: Symbol,
        type_id: ClosedType,
    ) -> Result<(), String> {
        let mapping = (atom, type_id);
        if let Some(existing) = self.monomorph_to_id.get(&instance as &dyn ApplicationKey) {
            return if *existing == mapping {
                Ok(())
            } else {
                Err("instantiated constant already has a different atom".into())
            };
        }
        self.monomorph_to_id
            .insert(Application(Arc::new(instance)), mapping);
        Ok(())
    }

    pub fn get_monomorph(&self, id: AtomId) -> &ConstantInstance {
        &self.id_to_monomorph[id as usize].0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::acorn_type::Datatype;
    use crate::names::LocalName;
    use crate::term::{BOOL, EMPTY};

    #[test]
    fn shared_mapping_preserves_names_phantom_actuals_and_clone_state() {
        let mut map = SymbolTable::new();
        assert_eq!(map.get_type(EMPTY), &AcornType::Empty);
        assert_eq!(map.get_type(BOOL), &AcornType::Bool);
        let global = GlobalName::new(
            crate::module::ModuleId(41),
            LocalName::Unqualified("f".into()),
        );
        let local = GlobalName::new(
            crate::module::ModuleId(42),
            LocalName::Unqualified("f".into()),
        );
        assert_eq!(
            map.add_constant(global.clone(), false),
            Atom::Symbol(crate::atom::Symbol::GlobalConstant(0))
        );
        assert_eq!(
            map.add_constant(local.clone(), true),
            Atom::Symbol(crate::atom::Symbol::ScopedConstant(0))
        );
        assert_eq!(map.name_for_global_id(0), &global);
        assert_eq!(map.name_for_local_id(0), &local);
        let first = ConstantInstance {
            name: global.clone(),
            params: vec![AcornType::Bool],
            instance_type: AcornType::Bool,
        };
        let second = ConstantInstance {
            params: vec![AcornType::Data(
                Datatype::new(crate::module::ModuleId(43), "Item".into()),
                vec![],
            )],
            ..first.clone()
        };
        let first_term = map.term_from_monomorph(&first);
        let second_term = map.term_from_monomorph(&second);
        assert_eq!(
            first_term.head(),
            Atom::Symbol(crate::atom::Symbol::TypeApplication(0))
        );
        assert_eq!(
            second_term.head(),
            Atom::Symbol(crate::atom::Symbol::TypeApplication(1))
        );
        assert_ne!(first_term.head(), second_term.head());
        map.check_term(&first_term);
        map.check_clause(&Clause::new(vec![Literal::positive(second_term.clone())]));
        let mut copied = map.clone();
        assert!(std::ptr::eq(map.get_monomorph(0), copied.get_monomorph(0)));
        assert_eq!(copied.get_monomorph(0), &first);
        assert_eq!(copied.get_monomorph(1), &second);
        assert_eq!(copied.term_from_monomorph(&second), second_term);
        assert_eq!(copied.name_for_global_id(0), &global);
        assert_eq!(copied.name_for_local_id(0), &local);
        let later = GlobalName::new(
            crate::module::ModuleId(41),
            LocalName::Unqualified("later".into()),
        );
        copied.add_constant(later.clone(), false);
        assert!(!map.has_constant_named(&later));
    }
}

#[cfg(test)]
mod alias_tests {
    use super::*;
    use crate::acorn_type::TypeParam;
    use crate::names::LocalName;

    fn constant(name: &str, params: Vec<AcornType>, instance_type: AcornType) -> ConstantInstance {
        ConstantInstance {
            name: GlobalName::new(crate::module::ModuleId(8), LocalName::unqualified(name)),
            params,
            instance_type,
        }
    }

    #[test]
    fn signatures_are_scoped_and_indices_may_have_holes() {
        use crate::term::{BOOL, EMPTY};
        let mut table = SymbolTable::new();
        let bare = constant("bare", vec![], AcornType::Bool);
        table.add_constant(bare.key(), false);
        let global = constant("global", vec![], AcornType::Bool);
        let local = constant("local", vec![], AcornType::Empty);
        table.term_from_constant(&global, false).unwrap();
        table.term_from_constant(&local, true).unwrap();
        assert_eq!(table.symbol_type(Symbol::GlobalConstant(0)), None);
        assert_eq!(table.symbol_type(Symbol::GlobalConstant(1)), Some(BOOL));
        assert_eq!(table.symbol_type(Symbol::ScopedConstant(0)), Some(EMPTY));
        assert_eq!(table.symbol_type(Symbol::TypeApplication(0)), None);
        assert!(table.declare_synthetic(ClosedType::MAX).is_err());
        assert_eq!(table.declare_synthetic(BOOL).unwrap(), Symbol::Synthetic(0));
        assert_eq!(table.symbol_type(Symbol::Synthetic(0)), Some(BOOL));
        assert_eq!(table.symbol_type(Symbol::Synthetic(1)), None);
        table.term_from_constant(&bare, false).unwrap();
        assert_eq!(table.symbol_type(Symbol::GlobalConstant(0)), Some(BOOL));
        assert_eq!(table.symbol_type(Symbol::GlobalConstant(1)), Some(BOOL));
    }

    #[test]
    fn explicit_alias_registration_requires_a_typed_target_and_fixed_matching_metadata() {
        let mut map = SymbolTable::new();
        let target = constant("target", vec![], AcornType::Bool);
        let source = constant("source", vec![AcornType::Bool], AcornType::Bool);
        assert!(map
            .alias_monomorph(source.clone(), &target.name, &AcornType::Bool)
            .is_err());
        map.add_constant_named(target.name.clone(), false);
        assert!(map
            .alias_monomorph(source.clone(), &target.name, &AcornType::Bool)
            .is_err());
        let target_term = map.term_from_constant(&target, false).unwrap();
        for invalid in [
            constant("source", vec![], AcornType::Bool),
            constant(
                "source",
                vec![AcornType::Variable(TypeParam::unconstrained("T"))],
                AcornType::Bool,
            ),
            constant("source", vec![AcornType::Bool], AcornType::Empty),
        ] {
            assert!(map
                .alias_monomorph(invalid, &target.name, &AcornType::Bool)
                .is_err());
        }
        map.alias_monomorph(source.clone(), &target.name, &AcornType::Bool)
            .unwrap();
        map.alias_monomorph(source.clone(), &target.name, &AcornType::Bool)
            .unwrap();
        assert_eq!(map.term_from_monomorph(&source), target_term);
        assert_eq!(map.name_for_global_id(0), &target.name);
        let unaliased = constant("other", vec![AcornType::Bool], AcornType::Bool);
        assert_eq!(
            map.term_from_monomorph(&unaliased).head(),
            Atom::Symbol(crate::atom::Symbol::TypeApplication(0))
        );
        assert_eq!(map.get_monomorph(0), &unaliased);
    }

    #[test]
    fn existing_atom_and_type_conflicts_leave_registered_identity_unchanged() {
        let mut map = SymbolTable::new();
        let target = constant("target", vec![], AcornType::Bool);
        let target_term = map.term_from_constant(&target, false).unwrap();
        let wrong_type = ConstantInstance {
            instance_type: AcornType::functional(vec![AcornType::Bool], AcornType::Bool),
            ..target.clone()
        };
        assert!(map.term_from_constant(&wrong_type, false).is_err());
        assert_eq!(map.term_from_constant(&target, true).unwrap(), target_term);
        let source = constant("source", vec![AcornType::Bool], AcornType::Bool);
        let original = map.term_from_monomorph(&source);
        assert!(map
            .alias_monomorph(source.clone(), &target.name, &AcornType::Bool)
            .is_err());
        assert_eq!(map.term_from_monomorph(&source), original);
        assert_eq!(map.get_monomorph(0), &source);
        let other = constant("other", vec![], AcornType::Bool);
        let other_term = map.term_from_constant(&other, true).unwrap();
        let alias = constant("alias", vec![AcornType::Bool], AcornType::Bool);
        map.alias_monomorph(alias.clone(), &other.name, &AcornType::Bool)
            .unwrap();
        assert!(map
            .alias_monomorph(alias.clone(), &target.name, &AcornType::Bool)
            .is_err());
        assert_eq!(map.term_from_monomorph(&alias), other_term);
        assert_eq!(map.name_for_local_id(0), &other.name);
    }
}

impl SymbolTable {
    pub fn type_store(&self) -> &TypeStore {
        &self.types
    }
}

impl SymbolTable {
    pub(crate) fn capture_scope(&mut self, scope: &crate::proof_scope::ProofScope) {
        Arc::make_mut(&mut self.types).capture_scope(scope);
    }
}

impl SymbolTable {
    /// Reconstruct a type application without adding symbols, type declarations
    /// or aliases. Normalization already checked each argument on entry.
    pub fn type_application(&self, id: AtomId) -> Option<(&GlobalName, &[AcornType], ClosedType)> {
        let (instance, ty) = self.id_to_monomorph.get(usize::from(id))?;
        Some((instance.global_name(), &instance.params, *ty))
    }
}
#[test]
fn type_application_retains_argument_order_on_readback() {
    use crate::{module::ModuleId, names::LocalName};
    let name = GlobalName::new(ModuleId(7), LocalName::unqualified("pick"));
    let c = ConstantInstance {
        name: name.clone(),
        params: vec![AcornType::Empty, AcornType::Bool],
        instance_type: AcornType::Bool,
    };
    let mut map = SymbolTable::new();
    map.register_monomorph(&c).unwrap();
    assert_eq!(
        map.type_application(0),
        Some((&name, c.params.as_slice(), crate::term::BOOL))
    );
    let mut invalid = c.clone();
    invalid.instance_type = AcornType::Empty;
    assert!(map.register_monomorph(&invalid).is_err());
    assert!(map.known_monomorph(&invalid).is_none());
    assert!(map.type_application(1).is_none());
    let mut swapped = c.clone();
    swapped.params.reverse();
    assert_ne!(
        map.register_monomorph(&c).unwrap(),
        map.register_monomorph(&swapped).unwrap()
    );
}

#[test]
fn equal_spellings_in_distinct_modules_retain_their_own_global_identity() {
    use crate::module::ModuleId;
    let mut symbols = SymbolTable::new();
    let mut types = TypeStore::new();
    let mut seen = vec![];
    for module in [ModuleId(7), ModuleId(23)] {
        let name = GlobalName::unqualified(module, "point".into());
        let atom = symbols.add_constant_named(name.clone(), false);
        let Atom::Symbol(Symbol::GlobalConstant(id)) = atom else {
            panic!("expected a global")
        };
        assert_eq!(symbols.name_for_global_id(id), &name);
        let ty = AcornType::Data(
            crate::acorn_type::Datatype::new(module, "Point".into()),
            vec![],
        );
        let closed = types.add_type(&ty);
        assert_eq!(types.get_type(closed), &ty);
        let class = crate::acorn_type::Typeclass {
            module_id: module,
            name: "Order".into(),
        };
        let class_id = types.add_typeclass(&class);
        assert_eq!(types.get_typeclass(class_id), Some(&class));
        seen.push((atom, closed, class_id));
    }
    assert_ne!(seen[0].0, seen[1].0);
    assert_ne!(seen[0].1, seen[1].1);
    assert_ne!(seen[0].2, seen[1].2);
}

#[test]
fn cloned_symbol_tables_share_types_until_the_first_new_declaration() {
    let base = SymbolTable::new();
    let mut branch = base.clone();
    assert_eq!(branch.add_type(&AcornType::Bool), crate::term::BOOL);
    assert!(Arc::ptr_eq(&base.types, &branch.types));
    let local = AcornType::Arbitrary(crate::acorn_type::TypeParam::unconstrained("T"));
    branch.add_type(&local);
    assert!(!Arc::ptr_eq(&base.types, &branch.types));
    assert!(base.get_closed_type(&local).is_err());
}

impl SymbolTable {
    /// Resolve checked constructor instances in the same symbol universe
    /// as the scrutinee. Names alone cannot distinguish specializations.
    pub(crate) fn match_symbols(
        &self,
        cases: &[(Vec<AcornType>, AcornValue, AcornValue)],
    ) -> Result<Vec<Symbol>, String> {
        let mut symbols = Vec::with_capacity(cases.len());
        for (_, pattern, _) in cases {
            let AcornValue::Constant(c) = pattern.unapply() else {
                return Err("expected a constructor head".into());
            };
            let Atom::Symbol(symbol) = self.read_constant(c)?.head() else {
                return Err("non-symbol constructor".into());
            };
            if symbols.contains(&symbol) {
                return Err("duplicate match symbol".into());
            }
            symbols.push(symbol);
        }
        Ok(symbols)
    }
}

#[test]
fn constructor_metadata_uses_the_current_symbol_table() {
    let mut symbols = SymbolTable::new();
    let c = AcornValue::constant(
        crate::module::ModuleId(2),
        "D.first".into(),
        vec![],
        AcornType::Bool,
    );
    let case = (vec![], c.clone(), AcornValue::Bool(true));
    assert!(symbols.match_symbols(std::slice::from_ref(&case)).is_err());
    symbols.add_from(&c, NewConstantType::Local).unwrap();
    assert_eq!(
        symbols
            .match_symbols(std::slice::from_ref(&case))
            .unwrap()
            .len(),
        1
    );
    assert!(symbols.match_symbols(&[case.clone(), case]).is_err());
}

#[test]
fn proof_examples_must_have_registered_signatures() {
    let mut table = SymbolTable::new();
    let b = crate::term::BOOL;
    assert!(table.registered_example(b).is_none());
    table.declare_synthetic(b).unwrap();
    assert!(table.registered_example(b).is_none());
    let example = AcornValue::constant(
        crate::module::ModuleId(3),
        "visible".into(),
        vec![],
        AcornType::Bool,
    );
    table.add_from(&example, NewConstantType::Global).unwrap();
    assert_eq!(
        table.registered_example(b).unwrap().head(),
        Atom::Symbol(Symbol::GlobalConstant(0))
    );
}
