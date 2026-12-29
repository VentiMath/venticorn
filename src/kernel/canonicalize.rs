//! Optional structural comparison of Boolean expressions. Never
//! replace a submitted certificate or assign witnesses from this key.
use crate::acorn_value::{AcornValue as V, BinaryOp as Op};

/// Canonicalize conjunctions, disjunctions and equality under polarity.
/// Bound variables are levels, so crossing a quantifier changes polarity
/// but never its variable numbering. Opaque predicates stay opaque.
pub fn canonicalize(value: &V) -> V {
    signed(value, false)
}

fn signed(value: &V, negative: bool) -> V {
    match value {
        V::Not(x) => signed(x, !negative),
        V::ForAll(types, body) | V::Exists(types, body) => {
            let body = signed(body, negative);
            if matches!(value, V::ForAll(..)) ^ negative {
                V::forall(types.clone(), body)
            } else {
                V::exists(types.clone(), body)
            }
        }
        V::Binary(op @ (Op::Equals | Op::NotEquals), a, b) => {
            let (x, y) = if a <= b { (a, b) } else { (b, a) };
            let eq = V::equals(x.as_ref().clone(), y.as_ref().clone());
            if negative ^ (*op == Op::NotEquals) {
                eq.negate()
            } else {
                eq
            }
        }
        V::Binary(op, ..) => {
            let kind = if (*op == Op::And) ^ negative {
                Op::And
            } else {
                Op::Or
            };
            let mut items = vec![];
            let mut pending = vec![(value, negative)];
            while let Some((v, sign)) = pending.pop() {
                match v {
                    V::Not(x) => pending.push((x, !sign)),
                    V::Binary(o @ (Op::And | Op::Or | Op::Implies), x, y)
                        if ((*o == Op::And) ^ sign) == (kind == Op::And) =>
                    {
                        pending.push((x, sign ^ (*o == Op::Implies)));
                        pending.push((y, sign));
                    }
                    _ => items.push(signed(v, sign)),
                }
            }
            items.sort_unstable();
            items
                .into_iter()
                .reduce(|x, y| V::Binary(kind, Box::new(x), Box::new(y)))
                .expect("a binary formula has operands")
        }
        _ if negative => value.clone().negate(),
        _ => value.clone(),
    }
}

#[test]
fn canonicalization_preserves_scope_and_multiplicity() {
    use crate::acorn_type::AcornType::Bool;
    let a = V::Variable(0, Bool);
    let b = V::Variable(1, Bool);
    let x = V::and(a.clone(), V::and(a.clone(), b.clone()));
    let y = V::and(V::and(b.clone(), a.clone()), a.clone());
    assert_eq!(canonicalize(&x), canonicalize(&y));
    assert_ne!(
        canonicalize(&x),
        canonicalize(&V::and(a.clone(), b.clone()))
    );
    assert_eq!(
        canonicalize(&V::equals(a.clone(), b.clone())),
        canonicalize(&V::equals(b.clone(), a.clone()))
    );
    let scoped = V::forall(vec![Bool, Bool], V::implies(a.clone(), b.clone())).negate();
    let expected = V::exists(vec![Bool, Bool], V::and(a, b.negate()));
    let key = canonicalize(&scoped);
    assert_eq!(key, canonicalize(&expected));
    assert_eq!(key, canonicalize(&key));
    key.validate().unwrap();
}
