// Modified for Venticorn.
//! Type aliases that switch between Fat and Thin implementations based on feature flags.

#[cfg(not(feature = "thin"))]
pub use crate::kernel::fat_clause::FatClause as Clause;
#[cfg(not(feature = "thin"))]
pub use crate::kernel::fat_literal::FatLiteral as Literal;
#[cfg(not(feature = "thin"))]
pub use crate::kernel::fat_term::FatTerm as Term;

#[cfg(feature = "thin")]
pub use crate::kernel::thin_clause::ThinClause as Clause;
#[cfg(feature = "thin")]
pub use crate::kernel::thin_literal::ThinLiteral as Literal;
#[cfg(feature = "thin")]
pub use crate::kernel::thin_term::ThinTerm as Term;

/// Public compatibility types keep typed clients independent of the storage feature.
pub mod typed {
    pub use crate::kernel::{fat_clause::Clause, fat_literal::Literal, fat_term::Term};
}
#[test]
fn common_literal_notation() {
    let lit = Literal::parse("not c0(x0)");
    assert_eq!(lit.to_string(), "not c0(x0)");
}

/// Select the representation used to retain suspended definitions.
/// These clauses are already normalized, so their slots are dense.
#[cfg(feature = "thin")]
pub(crate) fn store(
    c: typed::Clause,
    k: &super::kernel_context::KernelContext,
) -> Result<Clause, &'static str> {
    Clause::from_typed(&c, c.get_local_context()?, k)
}
#[cfg(not(feature = "thin"))]
pub(crate) fn store(
    c: typed::Clause,
    _: &super::kernel_context::KernelContext,
) -> Result<Clause, &'static str> {
    Ok(c)
}
#[cfg(feature = "thin")]
pub(crate) fn recover(
    c: Clause,
    k: &super::kernel_context::KernelContext,
) -> Result<typed::Clause, &'static str> {
    c.materialize(k)
}
#[cfg(all(test, not(feature = "thin")))]
pub(crate) fn recover(
    c: Clause,
    _: &super::kernel_context::KernelContext,
) -> Result<typed::Clause, &'static str> {
    Ok(c)
}
#[test]
fn recover_definitions_without_changing_premise_order() {
    let k = super::kernel_context::KernelContext::new();
    let c = typed::Clause {
        literals: vec![typed::Literal::positive(typed::Term::atom(
            crate::term::BOOL,
            crate::atom::Atom::Variable(0),
        ))],
    };
    assert_eq!(recover(store(c.clone(), &k).unwrap(), &k).unwrap(), c);
}

#[test]
fn parse_in_the_declared_namespace() {
    use crate::kernel::{kernel_context::KernelContext, local_context::LocalContext};
    let local = LocalContext::new(vec![crate::term::BOOL]);
    let k = KernelContext::new();
    assert!(Clause::parse_with_context("not x0 or x1", &local, &k).is_err());
    assert!(Term::parse_with_context("c0(x0)", &local, &k).is_err());
    assert!(Literal::parse_with_context("x0(true)", &local, &k).is_err());
    let c = Clause::parse_with_context("not x0 or not x0", &local, &k).unwrap();
    assert_eq!(c.to_string(), "not x0");
}
