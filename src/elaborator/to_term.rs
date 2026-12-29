//! Borrow the checked names and types of a value while moving its
//! binding structure into the kernel. Variables count outwards from
//! their nearest binder, independently of the surrounding context.
use crate::{
    acorn_type::AcornType as Type,
    acorn_value::{AcornValue as Value, BinaryOp, ConstantInstance},
    kernel::{expression::Expression, logic::Logic},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Head<'a> {
    Bound(u16, &'a Type),
    Domain(&'a Type),
    Constant(&'a ConstantInstance),
    Boolean(bool),
    Operator(Logic),
    Eliminator(&'a [(Vec<Type>, Value, Value)]),
}
pub type ValueTerm<'a> = Expression<Head<'a>>;

pub fn to_term(value: &Value) -> Result<ValueTerm<'_>, String> {
    value.validate()?;
    lower(value, 0).map_err(String::from)
}

fn lower<'a>(value: &'a Value, depth: usize) -> Result<ValueTerm<'a>, &'static str> {
    use Value::*;
    let atom = Expression::atom;
    let op = |sym| atom(Head::Operator(sym));
    let sub = |v: &'a Value| lower(v, depth);
    let nest = |types: &[Type], body: &'a Value| lower(body, depth + types.len());
    Ok(match value {
        Variable(i, t) => atom(Head::Bound(
            u16::try_from(
                depth
                    .checked_sub(*i as usize + 1)
                    .ok_or("unbound variable")?,
            )
            .map_err(|_| "too many binders")?,
            t,
        )),
        Bool(b) => atom(Head::Boolean(*b)),
        Constant(c) => atom(Head::Constant(c)),
        Application(app) => {
            let mut f = sub(&app.function)?;
            for x in &app.args {
                f = f.apply(sub(x)?)?;
            }
            f
        }
        Not(x) => op(Logic::Not).apply(sub(x)?)?,
        Binary(kind, x, y) => {
            let (sym, mut left) = match kind {
                BinaryOp::And => (Logic::And, sub(x)?),
                BinaryOp::Or | BinaryOp::Implies => (Logic::Or, sub(x)?),
                BinaryOp::Equals | BinaryOp::NotEquals => (Logic::Eq, sub(x)?),
            };
            if *kind == BinaryOp::Implies {
                left = op(Logic::Not).apply(left)?;
            }
            let pair = op(sym).apply(left)?.apply(sub(y)?)?;
            if *kind == BinaryOp::NotEquals {
                op(Logic::Not).apply(pair)?
            } else {
                pair
            }
        }
        IfThenElse(c, x, y) => op(Logic::Ite)
            .apply(sub(c)?)?
            .apply(sub(x)?)?
            .apply(sub(y)?)?,
        Lambda(types, x) | ForAll(types, x) | Exists(types, x) => {
            let mut body = nest(types, x)?;
            for ty in types.iter().rev() {
                let domain = atom(Head::Domain(ty));
                body = match value {
                    Lambda(..) => domain.lambda(body)?,
                    ForAll(..) => domain.forall(body)?,
                    _ => domain.exists(body)?,
                };
            }
            body
        }
        Match(x, cases) => {
            check_patterns(cases, depth)?;
            let mut f = atom(Head::Eliminator(cases)).apply(sub(x)?)?;
            for (types, _, result) in cases {
                let mut body = nest(types, result)?;
                for ty in types.iter().rev() {
                    body = atom(Head::Domain(ty)).lambda(body)?;
                }
                f = f.apply(body)?;
            }
            f
        }
        Try(..) => return Err("postfix ? is unsupported in proofs"),
    })
}

#[test]
fn relative_indices_and_implication() {
    use Type::Bool;
    let v = Value::forall(
        vec![Bool],
        Value::exists(
            vec![Bool],
            Value::implies(Value::Variable(0, Bool), Value::Variable(1, Bool)),
        ),
    );
    let t = to_term(&v).unwrap();
    let body = t.view().split_forall().unwrap().1.split_exists().unwrap().1;
    let (head, args) = body.spine();
    assert_eq!(head.atom(), Some(Head::Operator(Logic::Or)));
    let (neg, outer) = args[0].split_application().unwrap();
    assert_eq!(neg.atom(), Some(Head::Operator(Logic::Not)));
    assert_eq!(outer.atom(), Some(Head::Bound(1, &Bool)));
    assert_eq!(args[1].atom(), Some(Head::Bound(0, &Bool)));
    assert!(to_term(&Value::Variable(0, Bool)).is_err());
}

/// Check the shape of the pattern binder even for values constructed
/// outside the evaluator. Authority for exhaustiveness stays with the
/// declaration, where we know the full constructor count.
fn check_patterns(cases: &[(Vec<Type>, Value, Value)], depth: usize) -> Result<(), &'static str> {
    let mut seen = std::collections::BTreeSet::new();
    for (fields, pattern, _) in cases {
        let (head, args) = match pattern {
            Value::Application(app) => (app.function.as_ref(), app.args.as_slice()),
            x => (x, &[][..]),
        };
        let Value::Constant(c) = head else {
            return Err("expected a constructor");
        };
        if !seen.insert(&c.name) {
            return Err("duplicate match constructor");
        }
        if args.len()!=fields.len() || !args.iter().enumerate().all(|(i,x)|matches!(x,Value::Variable(level,t) if *level as usize==depth+i && t==&fields[i])){
            return Err("match fields do not bind the declared variables");
        }
    }
    Ok(())
}

#[test]
fn duplicated_constructor_identity_is_rejected() {
    let c = Value::constant(
        crate::module::ModuleId(2),
        "D.one".into(),
        vec![],
        Type::Bool,
    );
    let case = (vec![], c.clone(), Value::Bool(true));
    assert!(to_term(&Value::Match(Box::new(c), vec![case.clone(), case])).is_err());
}
