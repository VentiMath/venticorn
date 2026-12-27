// Modified for Venticorn.
//! Checked conversion for definitions held until normalization completes.
use super::compact_clause::ThinClause as Clause;
#[cfg(test)]
use super::{compact_literal::ThinLiteral as Literal, compact_term::ThinTerm as Term};
#[test]
fn common_literal_notation() {
    let lit = Literal::parse("not c0(x0)");
    assert_eq!(lit.to_string(), "not c0(x0)");
}

/// Select the representation used to retain suspended definitions.
/// These clauses are already normalized, so their slots are dense.
pub(crate) fn store(
    c: crate::clause::Clause,
    k: &super::kernel_context::KernelContext,
) -> Result<Clause, &'static str> {
    Clause::from_typed(&c, c.get_local_context()?, k)
}
pub(crate) fn recover(
    c: Clause,
    k: &super::kernel_context::KernelContext,
) -> Result<crate::clause::Clause, &'static str> {
    c.materialize(k)
}
#[test]
fn recover_definitions_without_changing_premise_order() {
    let k = super::kernel_context::KernelContext::new();
    let c = crate::clause::Clause {
        literals: vec![crate::literal::Literal::positive(crate::term::Term::atom(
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
