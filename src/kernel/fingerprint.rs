// Modified for Venticorn.
//! The two candidate filters share the same insertion and lookup interface.
pub use super::argument_fingerprint::{FingerprintSpecializer, FingerprintUnifier};
#[test]
fn partial_applications_distinguish_the_filters() {
    use super::{application_fingerprint as binary, argument_fingerprint as flat};
    use crate::{
        term::Term,
        unifier::{Scope, Unifier},
    };
    let pattern = Term::parse("x0(c2)");
    let term = Term::parse("c1(c3,c2)");
    let mut flat = flat::FingerprintUnifier::new();
    let mut binary = binary::FingerprintUnifier::new();
    flat.insert(&term, 1);
    binary.insert(&term, 1);
    assert!(Unifier::new().unify(Scope::LEFT, &pattern, Scope::RIGHT, &term));
    assert!(flat.find_unifying(&pattern).is_empty());
    assert_eq!(binary.find_unifying(&pattern), vec![&1]);
}
