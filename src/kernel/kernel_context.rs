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
