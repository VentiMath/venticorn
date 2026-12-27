// Modified for Venticorn.
//! Compact stored definitions and their checked, typed conversion boundary.
pub use crate::kernel::compact_clause::ThinClause as Clause;
pub use crate::kernel::compact_literal::ThinLiteral as Literal;
pub use crate::kernel::compact_term::ThinTerm as Term;

/// Typed terms carry the annotations required by inference and proof replay.
pub mod typed {
    pub use crate::kernel::{typed_clause::Clause, typed_literal::Literal, typed_term::Term};
}
#[test]
fn common_literal_notation() {
    let lit = Literal::parse("not c0(x0)");
    assert_eq!(lit.to_string(), "not c0(x0)");
}

/// Select the representation used to retain suspended definitions.
/// These clauses are already normalized, so their slots are dense.
pub(crate) fn store(
    c: typed::Clause,
    k: &super::kernel_context::KernelContext,
) -> Result<Clause, &'static str> {
    Clause::from_typed(&c, c.get_local_context()?, k)
}
pub(crate) fn recover(
    c: Clause,
    k: &super::kernel_context::KernelContext,
) -> Result<typed::Clause, &'static str> {
    c.materialize(k)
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
