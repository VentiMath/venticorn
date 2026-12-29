// Modified for Venticorn.
use super::symbol_table::SymbolTable;
use super::type_store::TypeStore;
use std::sync::Arc;

use super::synthetic::WitnessIndex;
use crate::{acorn_value::AcornValue, elaborator::premises::PremiseIndex, term::Term};

#[derive(Clone)]
pub(crate) struct Symbols(Arc<SymbolTable>);
impl std::ops::Deref for Symbols {
    type Target = SymbolTable;
    fn deref(&self) -> &SymbolTable {
        &self.0
    }
}
impl std::ops::DerefMut for Symbols {
    fn deref_mut(&mut self) -> &mut SymbolTable {
        Arc::make_mut(&mut self.0)
    }
}

/// One lexical universe owns the symbols, witnesses, captured proof
/// scope and lifted functions. Per-clause stacks live in the clausifier.
#[derive(Clone)]
pub struct KernelContext {
    pub(crate) map: Symbols,
    pub(crate) premises: PremiseIndex,
    pub(crate) witnesses: WitnessIndex,
    pub(crate) closed_lambdas: Vec<(AcornValue, Term)>,
    pub(crate) lifted_lambdas: Vec<(AcornValue, Term)>,
}
impl KernelContext {
    pub fn new() -> Self {
        Self::with_scope(Default::default())
    }
    pub fn symbol_table(&self) -> &SymbolTable {
        &self.map
    }
    pub fn type_store(&self) -> &TypeStore {
        self.map.type_store()
    }
}
impl Default for KernelContext {
    fn default() -> Self {
        Self::new()
    }
}
impl std::ops::Deref for KernelContext {
    type Target = SymbolTable;
    fn deref(&self) -> &SymbolTable {
        &self.map
    }
}
impl std::ops::DerefMut for KernelContext {
    fn deref_mut(&mut self) -> &mut SymbolTable {
        &mut self.map
    }
}
#[test]
fn context_clones_do_not_publish_witnesses() {
    use crate::term::BOOL;
    let base = KernelContext::new();
    let mut branch = base.clone();
    assert!(Arc::ptr_eq(&branch.map.0, &base.map.0));
    let symbol = branch.declare_synthetic(BOOL).unwrap();
    assert!(!Arc::ptr_eq(&branch.map.0, &base.map.0));
    assert!(std::ptr::eq(base.type_store(), branch.type_store()));
    assert_eq!(branch.symbol_type(symbol), Some(BOOL));
    assert_eq!(
        branch.type_store().get_type(BOOL),
        &crate::acorn_type::AcornType::Bool
    );
    assert_eq!(base.symbol_type(symbol), None);
}

#[cfg(test)]
impl KernelContext {
    /// Use the same registration path as a normalized constant, including its signature.
    pub(crate) fn test_constants(
        types: &[crate::acorn_type::AcornType],
        local: bool,
    ) -> (Self, Vec<crate::term::Term>) {
        let mut k = Self::new();
        let terms = types
            .iter()
            .enumerate()
            .map(|(i, ty)| {
                let name = format!("constant{i}");
                k.test_symbol_in(&name, ty.clone(), local)
            })
            .collect();
        (k, terms)
    }
}
#[test]
fn context_checks_composite_applications() {
    use crate::{
        acorn_type::AcornType,
        term::{Term, BOOL},
    };
    let f = AcornType::new_functional(vec![AcornType::Bool], AcornType::Bool);
    let (kernel, terms) = KernelContext::test_constants(&[f, AcornType::Bool], true);
    let scope = super::local_context::LocalContext::empty();
    let apply = |arg| Term::new(BOOL, terms[0].get_head_type(), terms[0].head(), vec![arg]);
    let arg = apply(terms[1].clone());
    assert_eq!(
        apply(arg).get_term_type_with_context(&scope, &kernel),
        Ok(BOOL)
    );
    assert!(apply(terms[0].clone())
        .get_term_type_with_context(&scope, &kernel)
        .is_err());
}

impl KernelContext {
    pub(crate) fn with_scope(scope: crate::proof_scope::ProofScope) -> Self {
        let mut table = SymbolTable::new();
        table.capture_scope(&scope);
        Self {
            map: Symbols(Arc::new(table)),
            premises: PremiseIndex::with_scope(scope),
            witnesses: WitnessIndex::default(),
            closed_lambdas: vec![],
            lifted_lambdas: vec![],
        }
    }
}

impl KernelContext {
    pub fn atom_str(&self, atom: &crate::atom::Atom) -> String {
        use crate::atom::Atom;
        match atom {
            Atom::Symbol(crate::atom::Symbol::True) => "true".to_string(),
            Atom::Symbol(crate::atom::Symbol::False) => "false".to_string(),
            Atom::Symbol(crate::atom::Symbol::GlobalConstant(i)) => {
                self.name_for_global_id(*i).to_string()
            }
            Atom::Symbol(crate::atom::Symbol::ScopedConstant(i)) => {
                self.name_for_local_id(*i).to_string()
            }
            Atom::Symbol(crate::atom::Symbol::TypeApplication(i)) => {
                self.get_monomorph(*i).to_string()
            }
            Atom::Variable(i) => format!("x{}", i),
            Atom::Symbol(crate::atom::Symbol::Synthetic(i)) => format!("s{}", i),
        }
    }
}

#[cfg(test)]
impl KernelContext {
    /// Register a fixture datatype in the same module as test_constants.
    pub(crate) fn test_datatype(&mut self, name: &str) -> crate::acorn_type::AcornType {
        use crate::{
            acorn_type::{AcornType, Datatype},
            module::ModuleId,
        };
        let ty = AcornType::Data(Datatype::new(ModuleId(8), name.into()), vec![]);
        self.add_type(&ty);
        ty
    }

    pub(crate) fn test_symbol(
        &mut self,
        name: &str,
        ty: crate::acorn_type::AcornType,
    ) -> crate::term::Term {
        self.test_symbol_in(name, ty, true)
    }
    fn test_symbol_in(
        &mut self,
        name: &str,
        ty: crate::acorn_type::AcornType,
        local: bool,
    ) -> crate::term::Term {
        use crate::{
            acorn_value::ConstantInstance,
            module::ModuleId,
            names::{GlobalName, LocalName},
        };
        self.term_from_constant(
            &ConstantInstance {
                name: GlobalName::new(ModuleId(8), LocalName::unqualified(name)),
                params: vec![],
                instance_type: ty,
            },
            local,
        )
        .unwrap()
    }
}
#[test]
fn named_fixture_types_share_the_registered_signature() {
    use crate::acorn_type::AcornType;
    let mut k = KernelContext::new();
    let item = k.test_datatype("Item");
    let x = k.test_symbol("item", item.clone());
    let f = k.test_symbol(
        "predicate",
        AcornType::functional(vec![item.clone(), item], AcornType::Bool),
    );
    let arg = x.get_term_type();
    let partial = f.get_head_type().apply(k.type_store(), arg).unwrap();
    assert_eq!(partial.apply(k.type_store(), arg), Some(crate::term::BOOL));
}

#[cfg(test)]
impl KernelContext {
    pub(crate) fn test_symbols(&mut self, names: &[&str], ty: &crate::acorn_type::AcornType) {
        for name in names {
            self.test_symbol(name, ty.clone());
        }
    }
    pub(crate) fn test_local(
        &mut self,
        types: &[crate::acorn_type::AcornType],
    ) -> super::local_context::LocalContext {
        super::local_context::LocalContext::new(types.iter().map(|ty| self.add_type(ty)).collect())
    }
    pub(crate) fn test_clause(
        &mut self,
        text: &str,
        variables: &[crate::acorn_type::AcornType],
    ) -> Result<crate::clause::Clause, &'static str> {
        let local = self.test_local(variables);
        crate::clause::Clause::parse_with_context(text, &local, self)
    }
}
#[test]
fn fixture_clause_projects_sparse_variable_types() {
    let mut k = KernelContext::new();
    let item = k.test_datatype("Item");
    k.test_symbols(&["first", "second"], &item);
    let clause = k
        .test_clause(
            "x1 = c1",
            &[crate::acorn_type::AcornType::Bool, item.clone()],
        )
        .unwrap();
    assert_eq!(clause.get_local_context().unwrap(), k.test_local(&[item]));
}

#[cfg(test)]
impl KernelContext {
    pub(crate) fn test_term(
        &mut self,
        text: &str,
        variables: &[crate::acorn_type::AcornType],
    ) -> Result<crate::term::Term, &'static str> {
        let local = self.test_local(variables);
        crate::term::Term::parse_with_context(text, &local, self)
    }
    pub(crate) fn test_datatypes<const N: usize>(
        &mut self,
        names: [&str; N],
    ) -> [crate::acorn_type::AcornType; N] {
        names.map(|name| self.test_datatype(name))
    }
}
#[test]
fn fixture_terms_check_the_declared_input_types() {
    let mut k = KernelContext::new();
    let [a, b] = k.test_datatypes(["A", "B"]);
    k.test_symbol(
        "convert",
        crate::acorn_type::AcornType::functional(vec![a.clone()], b.clone()),
    );
    assert!(k.test_term("c0(x0)", &[a]).is_ok());
    assert!(k.test_term("c0(x0)", &[b]).is_err());
}
