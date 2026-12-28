// Modified for Venticorn.
use super::closed_type::{ClosedTypeKind, GroundTypeId};
use std::collections::HashMap;

use crate::acorn_type::{AcornType, Datatype, TypeParam, Typeclass};
use crate::proof_scope::ProofScope;

/// An index into this store's canonical class names.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct TypeclassId(usize);

use crate::clause::Clause;
use crate::literal::Literal;
use crate::term::Term;

use super::closed_type::{ClosedType, BOOL, EMPTY};
#[derive(Clone)]
struct Declaration {
    surface: AcornType,
    kind: ClosedTypeKind,
}

/// Intern normalized surface declarations and their closed kernel structure.
#[derive(Clone)]
pub struct TypeStore {
    index_domains: HashMap<GroundTypeId, ClosedType>,
    arities: HashMap<GroundTypeId, usize>,
    datatypes: HashMap<Datatype, GroundTypeId>,
    arbitrary: HashMap<TypeParam, GroundTypeId>,
    composite: HashMap<AcornType, ClosedType>,
    declarations: Vec<Declaration>,
    classes: Vec<Typeclass>,
    class_ids: HashMap<Typeclass, TypeclassId>,
    scope: ProofScope,
}

impl Default for TypeStore {
    fn default() -> Self {
        Self::new()
    }
}

impl TypeStore {
    pub fn new() -> TypeStore {
        let mut map = TypeStore {
            arbitrary: HashMap::new(),
            index_domains: HashMap::new(),
            arities: HashMap::new(),
            datatypes: HashMap::new(),
            composite: HashMap::new(),
            declarations: vec![],
            classes: vec![],
            class_ids: HashMap::new(),
            scope: ProofScope::default(),
        };
        for (surface, ground) in [
            (AcornType::Empty, super::closed_type::GROUND_EMPTY),
            (AcornType::Bool, super::closed_type::GROUND_BOOL),
        ] {
            assert_eq!(map.declarations.len(), usize::from(ground.to_closed_type()));
            map.declarations.push(Declaration {
                surface,
                kind: ClosedTypeKind::Ground(ground),
            });
        }
        map
    }

    /// Intern a normalized declaration, reusing the built-ins directly.
    pub fn add_type(&mut self, acorn_type: &AcornType) -> ClosedType {
        if let Some(closed) = self.lookup(acorn_type) {
            return closed;
        }
        if !acorn_type.is_normalized() {
            panic!("Type {} is not normalized", acorn_type);
        }
        // Intern each child once and reuse its ID directly. A nested
        // application is a child in its own right, even with the same head.
        let arrow = if let AcornType::Data(data, args) = acorn_type {
            if args.is_empty() {
                None
            } else {
                let arguments = args.iter().map(|arg| self.add_type(arg)).collect();
                let constructor = self.datatype_to_ground_id(data).unwrap_or_else(|| {
                    let base = self.add_type(&AcornType::Data(data.clone(), vec![]));
                    self.get_ground_type_id(base).expect("bare constructor")
                });
                self.arities.entry(constructor).or_insert(args.len());
                Some(ClosedTypeKind::Application {
                    constructor,
                    arguments,
                })
            }
        } else if let AcornType::Function(f) = acorn_type {
            let input = self.add_type(&f.arg_types[0]);
            // Preserve the child numbering used in serialized terms.
            for arg in &f.arg_types[1..] {
                self.add_type(arg);
            }
            self.add_type(&f.return_type);
            let output = self.add_type(&f.applied_type(1));
            Some(ClosedTypeKind::Pi { input, output })
        } else {
            None
        };
        let id =
            ClosedType::new(u16::try_from(self.declarations.len()).expect("type store exhausted"));
        self.declarations.push(Declaration {
            surface: acorn_type.clone(),
            kind: arrow.unwrap_or(ClosedTypeKind::Ground(GroundTypeId(id))),
        });
        match acorn_type {
            AcornType::Arbitrary(param) => {
                self.arbitrary.insert(param.clone(), GroundTypeId(id));
            }
            AcornType::Data(data, args) if args.is_empty() => {
                self.datatypes.insert(data.clone(), GroundTypeId(id));
            }
            _ => {
                self.composite.insert(acorn_type.clone(), id);
            }
        }
        id
    }

    /// Resolve a declaration without extending the type store.
    pub fn get_closed_type(&self, ty: &AcornType) -> Result<ClosedType, String> {
        self.lookup(ty)
            .ok_or_else(|| format!("unregistered type: {ty}"))
    }

    pub fn arbitrary_to_ground_id(&self, param: &TypeParam) -> Option<GroundTypeId> {
        self.arbitrary.get(param).copied()
    }
    pub fn datatype_to_ground_id(&self, data: &Datatype) -> Option<GroundTypeId> {
        self.datatypes.get(data).copied()
    }

    pub(super) fn lookup(&self, ty: &AcornType) -> Option<ClosedType> {
        match ty {
            AcornType::Arbitrary(param) => self
                .arbitrary_to_ground_id(param)
                .map(GroundTypeId::to_closed_type),
            AcornType::Data(data, args) if args.is_empty() => self
                .datatype_to_ground_id(data)
                .map(GroundTypeId::to_closed_type),
            AcornType::Bool => Some(BOOL),
            AcornType::Empty => Some(EMPTY),
            _ => self.composite.get(ty).copied(),
        }
    }

    pub(crate) fn try_get_type(&self, closed: ClosedType) -> Option<&AcornType> {
        self.declarations
            .get(usize::from(closed))
            .map(|d| &d.surface)
    }

    pub fn get_type(&self, closed: ClosedType) -> &AcornType {
        &self.declarations[usize::from(closed)].surface
    }

    /// Check the declaration and each residual arrow without cloning a surface type.
    pub fn check_term(&self, term: &Term) {
        self.validate_term(term).expect("invalid term annotation");
    }

    fn validate_term(&self, term: &Term) -> Result<ClosedType, &'static str> {
        let mut result = term.get_head_type();
        if result.kind(self).is_none() {
            return Err("unknown head type");
        }
        for arg in term.args() {
            result = self.apply_argument(result, self.validate_term(arg)?)?;
        }
        if result != term.get_term_type() {
            return Err("wrong result annotation");
        }
        Ok(result)
    }

    pub fn check_literal(&self, literal: &Literal) {
        self.check_term(&literal.left);
        self.check_term(&literal.right);
        assert_eq!(literal.left.get_term_type(), literal.right.get_term_type());
    }

    pub fn check_clause(&self, clause: &Clause) {
        for literal in &clause.literals {
            self.check_literal(literal);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_type_store_defaults() {
        use super::super::closed_type::{GROUND_BOOL, GROUND_EMPTY};
        let map = TypeStore::new();
        assert_eq!(map.get_ground_type_id(BOOL), Some(GROUND_BOOL));
        assert_eq!(map.get_ground_type_id(EMPTY), Some(GROUND_EMPTY));
        assert!(map.composite.is_empty());
        assert_eq!(map.get_closed_type(&AcornType::Bool), Ok(BOOL));
        assert_eq!(map.get_type(EMPTY), &AcornType::Empty);
        assert_eq!(map.get_type(BOOL), &AcornType::Bool);
    }
}

impl TypeStore {
    pub fn add_typeclass(&mut self, class: &Typeclass) -> TypeclassId {
        *self.class_ids.entry(class.clone()).or_insert_with(|| {
            let id = TypeclassId(self.classes.len());
            self.classes.push(class.clone());
            id
        })
    }
    pub fn get_typeclass_id(&self, class: &Typeclass) -> Option<TypeclassId> {
        self.class_ids.get(class).copied()
    }
    pub fn get_typeclass(&self, id: TypeclassId) -> Option<&Typeclass> {
        self.classes.get(id.0)
    }
    /// Registering a name never grants a class relationship.
    pub fn typeclass_extends(&self, child: TypeclassId, base: TypeclassId) -> bool {
        match (self.get_typeclass(child), self.get_typeclass(base)) {
            (Some(c), Some(b)) => self.scope.extends(c, b),
            _ => false,
        }
    }
    pub fn is_instance_of(&self, ty: GroundTypeId, class: TypeclassId) -> bool {
        let Some(class) = self.get_typeclass(class) else {
            return false;
        };
        match self.try_get_type(ty.to_closed_type()) {
            Some(AcornType::Data(data, args)) if args.is_empty() => {
                self.scope.has_class_membership(data, class)
            }
            Some(AcornType::Arbitrary(p)) => p
                .typeclass
                .as_ref()
                .is_some_and(|c| c == class || self.scope.extends(c, class)),
            _ => false,
        }
    }
}
#[test]
fn interning_a_class_does_not_authorize_an_instance() {
    let mut store = TypeStore::new();
    let class = |n| Typeclass {
        module_id: crate::module::ModuleId(n),
        name: "Ordered".into(),
    };
    let a = store.add_typeclass(&class(3));
    let b = store.add_typeclass(&class(4));
    assert_ne!(a, b);
    assert_eq!(a, store.add_typeclass(&class(3)));
    assert_eq!(store.get_typeclass(b), Some(&class(4)));
    assert!(!store.is_instance_of(super::closed_type::GROUND_BOOL, b));
    assert!(!store.typeclass_extends(a, b));
}

impl TypeStore {
    pub(super) fn capture_scope(&mut self, scope: &ProofScope) {
        self.scope = scope.clone();
        for (class, bases) in scope.ancestors.iter() {
            self.add_typeclass(class);
            for base in bases {
                self.add_typeclass(base);
            }
        }
        for entry in scope.memberships.iter() {
            if scope.has_class_membership(&entry.data, &entry.class) {
                self.add_typeclass(&entry.class);
            }
        }
    }
}

impl TypeStore {
    pub fn closed_type(&self, id: ClosedType) -> Option<&ClosedTypeKind> {
        self.declarations.get(usize::from(id)).map(|d| &d.kind)
    }
    /// Applications and arrows cannot be used as a constructor atom.
    pub fn get_ground_type_id(&self, id: ClosedType) -> Option<GroundTypeId> {
        self.closed_type(id)?.as_ground()
    }
    /// Return the bare constructor, independent of its arguments.
    pub fn get_constructor_id(&self, id: ClosedType) -> Option<GroundTypeId> {
        match self.closed_type(id)? {
            ClosedTypeKind::Application { constructor, .. } => Some(*constructor),
            ClosedTypeKind::Ground(g) if matches!(self.get_type(id), AcornType::Data(..)) => {
                Some(*g)
            }
            _ => None,
        }
    }
}
#[test]
fn intern_curried_suffixes_in_the_same_store() {
    let mut types = TypeStore::new();
    let f = AcornType::functional(vec![AcornType::Bool, AcornType::Bool], AcornType::Bool);
    let id = types.add_type(&f);
    let (a, rest) = id.kind(&types).and_then(ClosedTypeKind::as_pi).unwrap();
    assert_eq!(types.get_ground_type_id(a).unwrap().to_closed_type(), BOOL);
    assert_eq!(types.get_ground_type_id(rest), None);
    assert_eq!(types.get_ground_type_id(ClosedType::MAX), None);
    assert_eq!(a, BOOL);
    assert_eq!(
        rest.kind(&types).and_then(ClosedTypeKind::as_pi),
        Some((BOOL, BOOL))
    );
    assert_eq!(types.add_type(&f), id);
    assert_eq!(types.get_closed_type(types.get_type(rest)), Ok(rest));
    assert!(types.closed_type(ClosedType::MAX).is_none());
}

#[test]
fn parameterized_types_keep_constructor_and_ordered_arguments() {
    use crate::{acorn_type::Datatype, module::ModuleId};
    let mut types = TypeStore::new();
    let data = Datatype::new(ModuleId(7), "Pair".into());
    let pair = AcornType::Data(data.clone(), vec![AcornType::Bool, AcornType::Empty]);
    let id = types.add_type(&pair);
    let base = types.add_type(&AcornType::Data(data, vec![]));
    let Some(ClosedTypeKind::Application {
        constructor,
        arguments,
    }) = types.closed_type(id)
    else {
        panic!()
    };
    assert_eq!(
        Some(*constructor),
        types.closed_type(base).unwrap().as_ground()
    );
    assert_eq!(arguments.as_ref(), [BOOL, EMPTY]);
    assert_ne!(base, id);
}

impl TypeStore {
    /// Consume one arrow. Neither the argument nor the result needs to
    /// reconstruct a surface type in the middle of a kernel traversal.
    pub(crate) fn apply_argument(
        &self,
        head: ClosedType,
        arg: ClosedType,
    ) -> Result<ClosedType, &'static str> {
        self.closed_type(head)
            .ok_or("unregistered function type")?
            .apply(arg)
            .ok_or("argument type or arity mismatch")
    }
}
#[test]
fn check_each_residual_input_and_reject_overapplication() {
    let mut store = TypeStore::new();
    let f = store.add_type(&AcornType::functional(
        vec![AcornType::Bool, AcornType::Empty],
        AcornType::Bool,
    ));
    let partial = store.apply_argument(f, BOOL).unwrap();
    assert!(store.apply_argument(partial, BOOL).is_err());
    assert_eq!(store.apply_argument(partial, EMPTY), Ok(BOOL));
    assert!(store.apply_argument(BOOL, BOOL).is_err());
}

#[test]
fn constructors_are_shared_only_within_a_datatype() {
    use crate::{acorn_type::Datatype, module::ModuleId};
    let mut store = TypeStore::new();
    let list = |m, args| AcornType::Data(Datatype::new(ModuleId(m), "List".into()), args);
    let booleans = store.add_type(&list(3, vec![AcornType::Bool]));
    let empty = store.add_type(&list(3, vec![AcornType::Empty]));
    let other = store.add_type(&list(4, vec![AcornType::Bool]));
    let bare = store.lookup(&list(3, vec![])).unwrap();
    let head = store.get_ground_type_id(bare).unwrap();
    assert_eq!(
        store.datatype_to_ground_id(&Datatype::new(ModuleId(3), "List".into())),
        Some(head)
    );
    assert_eq!(store.get_ground_type_id(booleans), None);
    assert_ne!(booleans, empty);
    for t in [bare, booleans, empty] {
        assert_eq!(store.get_constructor_id(t), Some(head));
    }
    assert_ne!(store.get_constructor_id(other), Some(head));
    assert_eq!(store.get_ground_type_id(booleans), None);
    assert_eq!(store.get_constructor_id(BOOL), None);
}

#[test]
fn nested_applications_keep_each_child_identity() {
    use crate::{acorn_type::Datatype, module::ModuleId};
    let mut store = TypeStore::new();
    let list = |arg| AcornType::Data(Datatype::new(ModuleId(3), "List".into()), vec![arg]);
    let nested = list(list(AcornType::Bool));
    let outer = store.add_type(&nested);
    let inner = store.lookup(&list(AcornType::Bool)).unwrap();
    let head = store.get_constructor_id(outer).unwrap();
    for (parent, child) in [(outer, inner), (inner, BOOL)] {
        assert_eq!(
            store.closed_type(parent),
            Some(&ClosedTypeKind::Application {
                constructor: head,
                arguments: Box::new([child])
            })
        );
    }
    assert_eq!(store.add_type(&nested), outer);
}

#[test]
fn a_function_argument_is_a_single_child_of_its_constructor() {
    use crate::{acorn_type::Datatype, module::ModuleId};
    let mut store = TypeStore::new();
    let list = |arg| AcornType::Data(Datatype::new(ModuleId(3), "List".into()), vec![arg]);
    let inner = list(AcornType::Bool);
    let arrow = AcornType::functional(vec![inner.clone()], AcornType::Bool);
    let outer = store.add_type(&list(arrow.clone()));
    let child = store.lookup(&arrow).unwrap();
    let Some(ClosedTypeKind::Application { arguments, .. }) = store.closed_type(outer) else {
        panic!()
    };
    assert_eq!(arguments.as_ref(), [child]);
    assert_eq!(store.get_constructor_id(child), None);
    assert_eq!(
        child.kind(&store).and_then(ClosedTypeKind::as_pi),
        Some((store.lookup(&inner).unwrap(), BOOL))
    );
    assert_eq!(
        store.get_constructor_id(outer),
        store.get_constructor_id(store.lookup(&inner).unwrap())
    );
}

#[test]
fn lookup_never_registers_a_missing_arrow() {
    let mut store = TypeStore::new();
    let ty = AcornType::functional(vec![AcornType::Bool], AcornType::Empty);
    assert!(store.get_closed_type(&ty).is_err());
    let closed = store.add_type(&ty);
    assert_eq!(store.get_closed_type(&ty), Ok(closed));
    assert_eq!(closed.apply(&store, BOOL), Some(EMPTY));
    assert_eq!(closed.apply(&store, EMPTY), None);
}

#[test]
fn invalid_wire_annotations_never_validate() {
    use crate::atom::Atom;
    let mut store = TypeStore::new();
    assert!(store
        .validate_term(&Term::atom(ClosedType::MAX, Atom::Variable(0)))
        .is_err());
    let head = store.add_type(&AcornType::functional(
        vec![AcornType::Bool],
        AcornType::Empty,
    ));
    let app = |result, arg| {
        Term::new(
            result,
            head,
            Atom::Variable(0),
            vec![Term::atom(arg, Atom::Variable(1))],
        )
    };
    assert_eq!(store.validate_term(&app(EMPTY, BOOL)), Ok(EMPTY));
    assert!(store.validate_term(&app(BOOL, BOOL)).is_err());
    assert!(store.validate_term(&app(EMPTY, EMPTY)).is_err());
}

#[test]
fn arbitrary_identity_includes_its_class_bound() {
    let mut store = TypeStore::new();
    let free = TypeParam {
        name: "T".into(),
        typeclass: None,
    };
    let bound = TypeParam {
        name: "T".into(),
        typeclass: Some(Typeclass {
            module_id: crate::module::ModuleId(4),
            name: "C".into(),
        }),
    };
    let a = store.add_type(&AcornType::Arbitrary(free.clone()));
    assert!(store.arbitrary_to_ground_id(&bound).is_none());
    let b = store.add_type(&AcornType::Arbitrary(bound.clone()));
    assert_ne!(a, b);
    let class = store.add_typeclass(bound.typeclass.as_ref().unwrap());
    assert!(store.is_instance_of(store.arbitrary_to_ground_id(&bound).unwrap(), class));
    assert!(!store.is_instance_of(store.arbitrary_to_ground_id(&free).unwrap(), class));
    for (ty, p) in [(a, free), (b, bound)] {
        assert_eq!(
            store.arbitrary_to_ground_id(&p),
            store.get_ground_type_id(ty)
        );
        assert_eq!(store.add_type(&AcornType::Arbitrary(p)), ty);
    }
}

impl TypeStore {
    pub(crate) fn needs_witness(&self, ty: ClosedType) -> bool {
        self.try_get_type(ty)
            .is_none_or(|t| t.has_arbitrary() && !self.scope.inhabited(t))
    }

    /// Search needs only the registered arrow edges for typing partial applications.
    /// Record only domains requiring evidence, once per newly interned
    /// signature. Most searches have no such types.
    pub(crate) fn extend_empty_candidates(&self, seen: &mut usize, blocked: &mut Vec<ClosedType>) {
        for (index, decl) in self.declarations.iter().enumerate().skip(*seen) {
            if decl.surface.has_arbitrary() && !self.scope.inhabited(&decl.surface) {
                blocked.push(ClosedType::new(index as u16));
            }
        }
        *seen = self.declarations.len();
    }

    pub(crate) fn arrows(&self) -> Vec<Option<(ClosedType, ClosedType)>> {
        self.declarations.iter().map(|d| d.kind.as_pi()).collect()
    }
}

impl TypeStore {
    /// Register the kind even when no instance has been interned yet.
    pub fn declare_constructor(
        &mut self,
        data: Datatype,
        arity: usize,
    ) -> Result<GroundTypeId, &'static str> {
        if arity > u8::MAX as usize {
            return Err("constructor arity too large");
        }
        let base = self.add_type(&AcornType::Data(data, Vec::new()));
        let id = self
            .get_ground_type_id(base)
            .ok_or("expected constructor")?;
        if *self.arities.entry(id).or_insert(arity) != arity {
            return Err("conflicting constructor arity");
        }
        Ok(id)
    }
    pub fn constructor_arity(&self, id: GroundTypeId) -> Option<usize> {
        (self.get_ground_type_id(id.to_closed_type()) == Some(id))
            .then(|| self.arities.get(&id).copied().unwrap_or(0))
    }
}

impl TypeStore {
    pub fn declare_indexed_family(
        &mut self,
        data: Datatype,
        domain: ClosedType,
    ) -> Result<GroundTypeId, &'static str> {
        if self.closed_type(domain).is_none() || domain == EMPTY {
            return Err("invalid index domain");
        }
        if let Some(id) = self.datatype_to_ground_id(&data) {
            if self.index_domains.get(&id) == Some(&domain) {
                return Ok(id);
            }
            return Err("conflicting family declaration");
        }
        let id = self.declare_constructor(data, 1)?;
        self.index_domains.insert(id, domain);
        Ok(id)
    }
    pub fn index_domain(&self, id: GroundTypeId) -> Option<ClosedType> {
        self.index_domains.get(&id).copied()
    }
}

#[test]
fn arrow_reconstruction_preserves_slot_names_and_bounds() {
    let mut store = TypeStore::new();
    let class = Typeclass {
        module_id: crate::module::ModuleId(6),
        name: "Group".into(),
    };
    let slot = |name: &str| {
        AcornType::Arbitrary(TypeParam {
            name: name.into(),
            typeclass: Some(class.clone()),
        })
    };
    let (a, b) = (slot("Domain"), slot("Range"));
    store.add_type(&b);
    let arrow = AcornType::functional(vec![a.clone()], b.clone());
    let signature = AcornType::functional(vec![arrow, b], a);
    let id = store.add_type(&signature);
    assert_eq!(store.try_get_type(id), Some(&signature));
}
