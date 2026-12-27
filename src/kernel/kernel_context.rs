// Modified for Venticorn.
use super::symbol_table::SymbolTable;
use super::type_store::TypeStore;

/// Symbol IDs and their types must always be resolved in the same universe.
/// SymbolTable already owns its TypeStore, including monomorphic signatures.
#[derive(Clone)]
pub struct KernelContext {
    symbols: SymbolTable,
}
impl KernelContext {
    pub fn new() -> Self {
        Self {
            symbols: SymbolTable::new(),
        }
    }
    pub fn symbol_table(&self) -> &SymbolTable {
        &self.symbols
    }
    pub fn type_store(&self) -> &TypeStore {
        self.symbols.type_store()
    }
}
impl Default for KernelContext {
    fn default() -> Self {
        Self::new()
    }
}
impl std::ops::Deref for KernelContext {
    type Target = SymbolTable;
    fn deref(&self) -> &Self::Target {
        &self.symbols
    }
}
impl std::ops::DerefMut for KernelContext {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.symbols
    }
}
#[test]
fn context_clones_do_not_publish_witnesses() {
    use crate::term::BOOL;
    let base = KernelContext::new();
    let mut branch = base.clone();
    let symbol = branch.declare_synthetic(BOOL).unwrap();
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
        use crate::names::{GlobalName, LocalName};
        let mut k = Self::new();
        let terms = types
            .iter()
            .enumerate()
            .map(|(i, ty)| {
                let c = crate::acorn_value::ConstantInstance {
                    name: GlobalName::new(
                        crate::module::ModuleId(8),
                        LocalName::unqualified(&format!("constant{i}")),
                    ),
                    params: vec![],
                    instance_type: ty.clone(),
                };
                k.term_from_constant(&c, local).unwrap()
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
    pub(crate) fn with_scope(scope: &crate::proof_scope::ProofScope) -> Self {
        let mut k = Self::new();
        k.symbols.capture_scope(scope);
        k
    }
}

impl KernelContext {
    pub fn atom_str(&self, atom: &crate::atom::Atom) -> String {
        use crate::atom::Atom;
        match atom {
            Atom::True => "true".to_string(),
            Atom::Symbol(crate::atom::Symbol::GlobalConstant(i)) => {
                self.name_for_global_id(*i).to_string()
            }
            Atom::Symbol(crate::atom::Symbol::ScopedConstant(i)) => {
                self.name_for_local_id(*i).to_string()
            }
            Atom::Symbol(crate::atom::Symbol::Monomorph(i)) => self.get_monomorph(*i).to_string(),
            Atom::Variable(i) => format!("x{}", i),
            Atom::Symbol(crate::atom::Symbol::Synthetic(i)) => format!("s{}", i),
        }
    }
}
