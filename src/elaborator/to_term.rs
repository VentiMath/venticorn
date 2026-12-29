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
            let (sym, negative) = binary_head(*kind);
            let mut left = sub(x)?;
            if negative && sym == Logic::Or {
                left = op(Logic::Not).apply(left)?;
            }
            let pair = op(sym).apply(left)?.apply(sub(y)?)?;
            if negative && sym == Logic::Eq {
                op(Logic::Not).apply(pair)?
            } else {
                pair
            }
        }
        IfThenElse(c, x, y) => op(Logic::Ite)
            .apply(sub(c)?)?
            .apply(sub(x)?)?
            .apply(sub(y)?)?,
        // A single missing Boolean argument may be represented by a
        // lambda around a partial operator. Remove exactly its own binder.
        Lambda(types, body) if types.as_slice() == [Type::Bool] => {
            let partial = match body.as_ref() {
                Binary(kind @ (BinaryOp::And | BinaryOp::Or), left, right)
                    if matches!(right.as_ref(),Variable(i, Type::Bool) if usize::from(*i)==depth)
                        && !left.visit_until(
                            &mut |v| matches!(v,Variable(i, _) if usize::from(*i)>=depth),
                        )
                        && !left.contains_lambda() =>
                {
                    Some((kind, left))
                }
                _ => None,
            };
            if let Some((kind, left)) = partial {
                op(binary_head(*kind).0).apply(sub(left)?)?
            } else {
                atom(Head::Domain(&types[0])).lambda(nest(types, body)?)?
            }
        }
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

use crate::kernel::expression::View;
type TermView<'a> = View<'a, Head<'a>>;

/// Quote a universal in literal position without turning its binder into a
/// leading clause parameter. Plain grouping has no semantic effect.
pub fn literal_value(value: Value) -> Value {
    if matches!(value, Value::ForAll(..)) {
        Value::equals(value, Value::Bool(true))
    } else {
        value
    }
}

/// Reconstruct a value from a closed term. Resolve relative indices
/// against the domains encountered while descending into the body.
pub fn quote(term: &ValueTerm<'_>) -> Result<Value, String> {
    let mut value = read(term.view(), &mut vec![])?;
    value.validate()?;
    normalize_boolean_terms(&mut value);
    Ok(value)
}

fn read(t: TermView<'_>, scope: &mut Vec<Type>) -> Result<Value, String> {
    if let Some((quantifier, ty, body)) =
        t.split_lambda().map(|(ty, x)| (None, ty, x)).or_else(|| {
            t.split_quantifier()
                .map(|(forall, ty, x)| (Some(forall), ty, x))
        })
    {
        let Some(Head::Domain(ty)) = ty.atom() else {
            return Err("missing domain".into());
        };
        scope.push(ty.clone());
        let result = read(body, scope);
        scope.pop();
        let x = result?;
        let Some(forall) = quantifier else {
            return Ok(Value::lambda(vec![ty.clone()], x));
        };
        if !x.is_bool_type() {
            return Err("expected a proposition".into());
        }
        return Ok(if forall {
            Value::forall(vec![ty.clone()], x)
        } else {
            Value::exists(vec![ty.clone()], x)
        });
    }
    let (head, args) = t.spine();
    let mut args = args.into_iter();
    let supplied = args.len();
    let handler_base = scope.len();
    let mut next = || {
        args.next()
            .ok_or_else(|| String::from("missing argument"))
            .and_then(|arg| read(arg, scope))
    };
    let f = match head.atom() {
        Some(Head::Bound(i, ty)) => {
            let level = scope
                .len()
                .checked_sub(i as usize + 1)
                .ok_or("escaping binder")?;
            if &scope[level] != ty {
                return Err("bound variable type mismatch".into());
            }
            Value::Variable(level.try_into().map_err(|_| "scope too large")?, ty.clone())
        }
        Some(Head::Constant(c)) => Value::Constant(c.clone()),
        Some(Head::Boolean(b)) => Value::Bool(b),
        Some(Head::Domain(_)) => return Err("domain in value position".into()),
        Some(Head::Operator(op)) => {
            // Equality and conditionals carry no domain in the bare head.
            // Reject that shape before building a function from a peeled application.
            if supplied == 0 && matches!(op, Logic::Eq | Logic::Ite) {
                return Err(
                    "a polymorphic operator requires an operand to recover its type".into(),
                );
            }
            // Only these operators have a known domain without an operand.
            if matches!(op, Logic::Not | Logic::And | Logic::Or)
                && supplied < if op == Logic::Not { 1 } else { 2 }
            {
                let first = if supplied == 1 { Some(next()?) } else { None };
                let index = scope.len();
                let var = |i: usize| -> Result<_, String> {
                    Ok(Value::Variable(
                        i.try_into().map_err(|_| "scope too large")?,
                        Type::Bool,
                    ))
                };
                let x = match first {
                    Some(x) if x.is_bool_type() => x,
                    Some(_) => return Err("expected a boolean operand".into()),
                    None => var(index)?,
                };
                if op == Logic::Not {
                    return Ok(Value::lambda(vec![Type::Bool], Value::Not(Box::new(x))));
                }
                let kind = if op == Logic::And {
                    BinaryOp::And
                } else {
                    BinaryOp::Or
                };
                let y = var(index + 1 - supplied)?;
                return Ok(Value::lambda(
                    vec![Type::Bool; 2 - supplied],
                    Value::Binary(kind, Box::new(x), Box::new(y)),
                ));
            }
            // Equality without a domain cannot be reconstructed. A
            // single typed argument determines the missing operand.
            let x = next()?;
            if op == Logic::Eq && supplied == 1 {
                let ty = x.type_at_depth(handler_base);
                let index = scope.len().try_into().map_err(|_| "scope too large")?;
                return Ok(Value::lambda(
                    vec![ty.clone()],
                    Value::equals(x, Value::Variable(index, ty)),
                ));
            }
            if op != Logic::Eq && !x.is_bool_type() {
                return Err("expected a boolean operand".into());
            }
            match op {
                Logic::Not => Value::Not(Box::new(x)),
                Logic::Ite => {
                    let y = next()?;
                    let z = next()?;
                    if !z.is_type_at_depth(&y.type_at_depth(handler_base), handler_base) {
                        return Err("incompatible branches".into());
                    }
                    Value::IfThenElse(Box::new(x), Box::new(y), Box::new(z))
                }
                _ => {
                    let y = next()?;
                    if !y.is_type_at_depth(&x.type_at_depth(handler_base), handler_base) {
                        return Err("incompatible operands".into());
                    }
                    let kind = match op {
                        Logic::And => BinaryOp::And,
                        Logic::Or => BinaryOp::Or,
                        _ => BinaryOp::Equals,
                    };
                    Value::Binary(kind, Box::new(x), Box::new(y))
                }
            }
        }
        Some(Head::Eliminator(cases)) => {
            if cases.is_empty() {
                return Err("empty match".into());
            }
            let x = next()?;
            let mut rebuilt = Vec::with_capacity(cases.len());
            for (types, pattern, _) in cases {
                let mut handler = next()?;
                for (i, ty) in types.iter().enumerate() {
                    if let Value::Lambda(domain, body) = handler {
                        if domain.as_slice() != std::slice::from_ref(ty) {
                            return Err("wrong handler domain".into());
                        }
                        handler = *body;
                    } else {
                        // A shortened handler can already be a function. Its
                        // pattern still binds every declared constructor field.
                        let level = (handler_base + i)
                            .try_into()
                            .map_err(|_| "scope too large")?;
                        handler = Value::apply(handler, vec![Value::Variable(level, ty.clone())]);
                        if let Value::Application(app) = &handler {
                            app.typecheck()?;
                        }
                    }
                }
                rebuilt.push((types.clone(), pattern.clone(), handler));
            }
            Value::Match(Box::new(x), rebuilt)
        }
        None if head.split_pi().is_some() => return Err("type in value position".into()),
        None => read(head, scope)?,
    };
    // The operator consumes only its own inputs. Any remaining
    // arguments apply to its result, which may itself be a function.
    if args.len() != 0 {
        let Type::Function(signature) = f.type_at_depth(handler_base) else {
            return Err("arguments after a saturated term".into());
        };
        if args.len() > signature.arg_types.len() {
            return Err("too many arguments for the result".into());
        }
    }
    let rest = args
        .map(|a| read(a, scope))
        .collect::<Result<Vec<_>, _>>()?;
    let value = Value::apply(f, rest);
    if let Value::Application(app) = &value {
        app.typecheck()?;
    }
    Ok(value)
}
#[test]
fn logical_terms_round_trip_and_reject_escaping_variables() {
    use Type::Bool;
    let p = Value::Variable(0, Bool);
    let t = Value::IfThenElse(
        Box::new(p.clone()),
        Box::new(Value::Bool(false)),
        Box::new(p.clone()),
    );
    let v = Value::lambda(vec![Bool], Value::equals(p, t));
    assert_eq!(quote(&to_term(&v).unwrap()).unwrap(), v);
    assert!(quote(&Expression::atom(Head::Bound(0, &Bool))).is_err());
    let a = Expression::atom(Head::Boolean(true));
    assert!(quote(&a.clone().pi(a.clone()).unwrap()).is_err());
    assert!(quote(&a.clone().apply(a).unwrap()).is_err());
}

#[test]
fn lambda_arguments_after_conditionals_are_values() {
    use Type::Bool;
    let id = Value::lambda(vec![Bool], Value::Variable(0, Bool));
    let apply = Value::lambda(vec![id.get_type()], Value::Variable(0, id.get_type()));
    let select = Value::IfThenElse(
        Box::new(Value::Bool(false)),
        Box::new(apply.clone()),
        Box::new(apply),
    );
    let value = Value::apply(select, vec![id]);
    assert_eq!(quote(&to_term(&value).unwrap()).unwrap(), value);
    let malformed = Expression::atom(Head::Boolean(false));
    assert!(quote(&malformed.clone().apply(malformed).unwrap()).is_err());
}

/// A lazy view of the logical term at a normalization boundary. Keep
/// operand values borrowed for typed applications and witness capture.
/// An implication is a disjunction with a negative first operand.
#[derive(Clone, Copy)]
pub(crate) enum Formula<'a> {
    Connective(Logic, &'a Value, bool, &'a Value),
    Conditional(&'a Value, &'a Value, &'a Value),
    Negative(&'a Value),
    Quantified(bool, &'a [Type], &'a Value),
    Leaf(&'a Value),
}
impl<'a> Formula<'a> {
    pub(crate) fn view(value: &'a Value) -> Self {
        match value {
            Value::Binary(op, x, y) => {
                let (logic, negative) = binary_head(*op);
                Self::Connective(logic, x, negative, y)
            }
            Value::Not(body) => Self::Negative(body),
            Value::IfThenElse(c, x, y) => Self::Conditional(c, x, y),
            Value::ForAll(types, body) => Self::Quantified(true, types, body),
            Value::Exists(types, body) => Self::Quantified(false, types, body),
            _ => Self::Leaf(value),
        }
    }
}
fn binary_head(op: BinaryOp) -> (Logic, bool) {
    match op {
        BinaryOp::And => (Logic::And, false),
        BinaryOp::Or => (Logic::Or, false),
        BinaryOp::Implies => (Logic::Or, true),
        BinaryOp::Equals => (Logic::Eq, false),
        BinaryOp::NotEquals => (Logic::Eq, true),
    }
}

/// Normalize each closed argument independently so reducing nested calls
/// cannot erase the outer premise or its binder positions.
pub(crate) fn normalize_claim_arguments(value: &mut Value) -> Result<(), String> {
    if let Value::Application(app) = value {
        if app.function.is_lambda() {
            for arg in &mut app.args {
                if arg.contains_lambda() {
                    *arg = normalize_term(&to_term(arg)?)?;
                }
            }
        }
    }
    normalize_boolean_terms(value);
    Ok(())
}

/// Clean up Boolean subterms in a checked value. Keep binder levels and
/// connective order intact. De Morgan expansion belongs to clausification.
pub(crate) fn normalize_boolean_terms(value: &mut Value) {
    use Value::*;
    match value {
        Variable(..) | Constant(_) | Bool(_) => {}
        Application(app) => {
            normalize_boolean_terms(&mut app.function);
            for arg in &mut app.args {
                normalize_boolean_terms(arg);
            }
        }
        Lambda(_, body) | ForAll(_, body) | Exists(_, body) | Try(body, _) => {
            normalize_boolean_terms(body)
        }
        Not(body) => {
            normalize_boolean_terms(body);
            if matches!(
                body.as_ref(),
                Not(_) | Binary(BinaryOp::Equals | BinaryOp::NotEquals, ..)
            ) {
                *value = std::mem::replace(body.as_mut(), Bool(false)).negate();
            }
        }
        Binary(op, x, y) => {
            normalize_boolean_terms(x);
            normalize_boolean_terms(y);
            if matches!(op, BinaryOp::Equals | BinaryOp::NotEquals) && **y < **x {
                std::mem::swap(x, y);
            }
        }
        IfThenElse(c, x, y) => {
            normalize_boolean_terms(c);
            normalize_boolean_terms(x);
            normalize_boolean_terms(y);
        }
        Match(scrutinee, cases) => {
            normalize_boolean_terms(scrutinee);
            for (_, _, result) in cases {
                normalize_boolean_terms(result);
            }
        }
    }
}

#[test]
fn nested_boolean_normalization_keeps_the_connective_and_its_scope() {
    let variable = Value::Variable(0, Type::Bool);
    let double = Value::Not(Box::new(Value::Not(Box::new(variable.clone()))));
    let wrap = |x| Value::forall(vec![Type::Bool], Value::and(x, Value::Bool(true)).negate());
    let mut v = wrap(double);
    normalize_boolean_terms(&mut v);
    assert_eq!(v, wrap(variable));
    v.validate().unwrap();
}

/// Reduce a closed higher-order expression after checking the relative
/// binder indices. No symbol table or existential definitions are needed.
pub fn normalize_term(term: &ValueTerm<'_>) -> Result<Value, String> {
    let value = quote(term)?;
    let ty = value.get_type();
    let mut reduced = value.reduce_lambdas(0, true);
    normalize_boolean_terms(&mut reduced);
    reduced.validate()?;
    if !reduced.is_type(&ty) {
        return Err("lambda reduction changed the result type".into());
    }
    Ok(reduced)
}

#[test]
fn beta_reduction_keeps_a_captured_value_outside_the_inner_quantifier() {
    use Type::Bool;
    let inner = Value::forall(
        vec![Bool],
        Value::equals(Value::Variable(1, Bool), Value::Variable(2, Bool)),
    );
    let applied = Value::apply(
        Value::lambda(vec![Bool], inner),
        vec![Value::Variable(0, Bool)],
    );
    let input = Value::lambda(vec![Bool], applied);
    let result = beta_reduce(&to_term(&input).unwrap()).unwrap();
    assert_eq!(
        result,
        Value::lambda(
            vec![Bool],
            Value::forall(
                vec![Bool],
                Value::equals(Value::Variable(0, Bool), Value::Variable(1, Bool))
            )
        )
    );
}

#[test]
fn a_failed_binder_read_restores_the_callers_type_context() {
    let b = Type::Bool;
    let f = Type::functional(vec![b.clone()], b.clone());
    let domain = Expression::atom(Head::Domain(&b));
    let bad = Expression::atom(Head::Bound(0, &f));
    let good = Expression::atom(Head::Bound(1, &f));
    for nested in [
        domain.clone().lambda(bad.clone()).unwrap(),
        domain.clone().forall(bad.clone()).unwrap(),
        domain.clone().exists(bad).unwrap(),
    ] {
        let mut outer = vec![f.clone()];
        assert!(read(nested.view(), &mut outer).is_err());
        assert_eq!(outer, std::slice::from_ref(&f));
        let term = domain.clone().lambda(good.clone()).unwrap();
        let body = read(term.view(), &mut outer).unwrap();
        assert_eq!(
            body,
            Value::lambda(vec![b.clone()], Value::Variable(0, f.clone()))
        );
    }
}

#[test]
fn quantified_predicates_keep_inner_and_outer_references_distinct() {
    use Type::Bool;
    let body = Value::Variable(0, Bool);
    let a = Value::lambda(vec![Bool], Value::exists(vec![Bool], body.clone()));
    let b = Value::lambda(vec![Bool], Value::forall(vec![Bool], body));
    let c = Value::lambda(
        vec![Bool],
        Value::exists(vec![Bool], Value::Variable(1, Bool)),
    );
    for v in [&a, &b, &c] {
        assert_eq!(&quote(&to_term(v).unwrap()).unwrap(), v);
    }
    assert_ne!(to_term(&a).unwrap(), to_term(&b).unwrap());
    assert_ne!(to_term(&a).unwrap(), to_term(&c).unwrap());
}

#[test]
fn quoting_a_negated_quantifier_does_not_move_its_binder() {
    let x = Value::Variable(0, Type::Bool);
    let expr = Value::forall(
        vec![Type::Bool],
        Value::Not(Box::new(Value::Not(Box::new(x.clone())))),
    )
    .negate();
    let result = quote(&to_term(&expr).unwrap()).unwrap();
    assert_eq!(result, Value::forall(vec![Type::Bool], x).negate());
}

#[test]
fn partially_applied_equality_closes_over_the_first_argument() {
    let op = Expression::atom(Head::Operator(Logic::Eq));
    assert!(quote(&op).is_err());
    let partial = op
        .apply(Expression::atom(Head::Bound(0, &Type::Bool)))
        .unwrap();
    let term = Expression::atom(Head::Domain(&Type::Bool))
        .lambda(partial)
        .unwrap();
    let var = |i| Value::Variable(i, Type::Bool);
    assert_eq!(
        quote(&term).unwrap(),
        Value::lambda(
            vec![Type::Bool],
            Value::lambda(vec![Type::Bool], Value::equals(var(0), var(1)))
        )
    );
}

#[test]
fn reversed_equality_has_the_same_checked_boolean_form() {
    let eq =
        |a, b| quote(&to_term(&Value::equals(Value::Bool(a), Value::Bool(b))).unwrap()).unwrap();
    assert_eq!(eq(true, false), eq(false, true));
}

#[test]
fn boolean_operators_bind_only_the_missing_arguments() {
    for op in [Logic::And, Logic::Or, Logic::Not] {
        let f = Expression::atom(Head::Operator(op));
        let Value::Lambda(types, _) = quote(&f).unwrap() else {
            panic!()
        };
        assert_eq!(types.len(), if op == Logic::Not { 1 } else { 2 });
    }
    let partial = Expression::atom(Head::Operator(Logic::And))
        .apply(Expression::atom(Head::Bound(0, &Type::Bool)))
        .unwrap();
    let term = Expression::atom(Head::Domain(&Type::Bool))
        .lambda(partial)
        .unwrap();
    let x = |i| Value::Variable(i, Type::Bool);
    assert_eq!(
        quote(&term).unwrap(),
        Value::lambda(
            vec![Type::Bool],
            Value::lambda(vec![Type::Bool], Value::and(x(0), x(1)))
        )
    );
}

#[test]
fn a_lambda_argument_reduces_inside_a_quantified_claim() {
    let var = |i| Value::Variable(i, Type::Bool);
    let id = Value::lambda(vec![Type::Bool], var(1));
    let f = Type::functional(vec![Type::Bool], Type::Bool);
    let body = Value::apply(Value::Variable(1, f.clone()), vec![var(0)]);
    let claim = Value::forall(
        vec![Type::Bool],
        Value::apply(Value::lambda(vec![f], body), vec![id]),
    );
    let reduced = beta_reduce(&to_term(&claim).unwrap()).unwrap();
    assert_eq!(reduced, Value::forall(vec![Type::Bool], var(0)));
    assert_eq!(beta_reduce(&to_term(&reduced).unwrap()).unwrap(), reduced);
}

/// Retain the original spelling for callers that normalize lambda applications.
pub fn beta_reduce(term: &ValueTerm<'_>) -> Result<Value, String> {
    normalize_term(term)
}

#[test]
fn canonical_terms_agree_with_the_beta_entry_point() {
    let v = Value::equals(Value::Bool(true), Value::Bool(false));
    let term = to_term(&v).unwrap();
    let first = normalize_term(&term).unwrap();
    assert_eq!(first, beta_reduce(&term).unwrap());
    assert_eq!(first, normalize_term(&to_term(&first).unwrap()).unwrap());
}

#[test]
fn reducing_an_argument_keeps_the_proof_function() {
    let identity = Value::lambda(vec![Type::Bool], Value::Variable(0, Type::Bool));
    let apply = |x| Value::apply(identity.clone(), vec![x]);
    let mut line = apply(apply(Value::Bool(true)));
    normalize_claim_arguments(&mut line).unwrap();
    assert_eq!(line, apply(Value::Bool(true)));
}

#[test]
fn nested_disequality_has_one_spelling_inside_a_claim_argument() {
    let x = Value::Variable(0, Type::Bool);
    let y = Value::Variable(1, Type::Bool);
    let wrap = |body| {
        Value::lambda(
            vec![Type::Bool, Type::Bool],
            Value::and(Value::Bool(true), body),
        )
    };
    let mut direct = wrap(Value::not_equals(x.clone(), y.clone()));
    let mut negative = wrap(Value::Not(Box::new(Value::equals(y, x))));
    normalize_boolean_terms(&mut direct);
    normalize_boolean_terms(&mut negative);
    assert_eq!(negative, direct);
    // Kernel lambda nodes bind one argument at a time.
    let canonical = |v: &Value| normalize_term(&to_term(v).unwrap()).unwrap();
    let term = canonical(&direct);
    assert_eq!(term, canonical(&negative));
    assert_eq!(term, canonical(&term));
}

#[test]
fn a_partial_connective_uses_only_the_captured_outer_input() {
    let var = |i| Value::Variable(i, Type::Bool);
    let wrap = |arg| {
        Value::lambda(
            vec![Type::Bool],
            Value::lambda(vec![Type::Bool], Value::and(arg, var(1))),
        )
    };
    let captured = wrap(var(0));
    let repeated = wrap(var(1));
    let term = to_term(&captured).unwrap();
    let expected = Expression::atom(Head::Domain(&Type::Bool))
        .lambda(
            Expression::atom(Head::Operator(Logic::And))
                .apply(Expression::atom(Head::Bound(0, &Type::Bool)))
                .unwrap(),
        )
        .unwrap();
    assert_eq!(term, expected);
    assert_eq!(quote(&term).unwrap(), captured);
    assert_eq!(quote(&to_term(&repeated).unwrap()).unwrap(), repeated);
}

#[test]
fn quoting_an_operator_counts_even_an_unused_outer_slot() {
    let domain = || Expression::atom(Head::Domain(&Type::Bool));
    let op = Expression::atom(Head::Operator(Logic::And));
    let term = domain().lambda(domain().lambda(op).unwrap()).unwrap();
    let body = Value::and(
        Value::Variable(2, Type::Bool),
        Value::Variable(3, Type::Bool),
    );
    let inner = Value::lambda(vec![Type::Bool; 2], body);
    let expected = Value::lambda(vec![Type::Bool], Value::lambda(vec![Type::Bool], inner));
    assert_eq!(quote(&term).unwrap(), expected);
}

#[test]
fn shortening_a_forwarder_exposes_the_next_forwarded_argument() {
    let b = Type::Bool;
    let f = Value::constant(
        crate::module::ModuleId(2),
        "relation".into(),
        vec![],
        Type::functional(vec![b.clone(); 2], b.clone()),
    );
    let var = |id| Value::Variable(id, b.clone());
    let bind = |v| Value::lambda(vec![b.clone()], v);
    let call = |x, y| Value::apply(f.clone(), vec![x, y]);
    let input = bind(bind(call(var(0), var(1))));
    let expected = f.clone();
    let normalize = |v: &Value| normalize_term(&to_term(v).unwrap()).unwrap();
    assert_eq!(normalize(&input), expected);
    for body in [call(var(1), var(1)), call(var(1), var(0))] {
        let nested = bind(bind(body));
        assert_eq!(normalize(&nested), nested);
    }
}

#[test]
fn an_explicit_match_handler_keeps_the_constructor_field() {
    let ctor = Value::constant(
        crate::module::ModuleId(2),
        "Wrapper.wrap".into(),
        vec![],
        Type::functional(vec![Type::Bool], Type::Bool),
    );
    let var = Value::Variable(0, Type::Bool);
    let pattern = Value::apply(ctor.clone(), vec![var.clone()]);
    let result = Value::apply(ctor, vec![var]);
    let cases = vec![(vec![Type::Bool], pattern, result)];
    let v = Value::Match(Box::new(Value::Bool(true)), cases);
    assert_eq!(quote(&to_term(&v).unwrap()).unwrap(), v);
}

#[test]
fn a_shortened_match_handler_reapplies_only_the_bound_fields() {
    let function = Value::constant(
        crate::module::ModuleId(2),
        "Wrapper.wrap".into(),
        vec![],
        Type::functional(vec![Type::Bool], Type::Bool),
    );
    let field = Value::Variable(0, Type::Bool);
    let pattern = Value::apply(function.clone(), vec![field]);
    let cases = vec![(vec![Type::Bool], pattern.clone(), pattern.clone())];
    let branch = |handler| {
        Expression::atom(Head::Eliminator(&cases))
            .apply(Expression::atom(Head::Boolean(true)))
            .unwrap()
            .apply(handler)
            .unwrap()
    };
    let value = quote(&branch(to_term(&function).unwrap())).unwrap();
    assert_eq!(
        value,
        Value::Match(Box::new(Value::Bool(true)), cases.clone())
    );
    assert!(quote(&branch(Expression::atom(Head::Boolean(true)))).is_err());
}

#[test]
fn direct_forwarders_reduce_under_binders_without_capturing_their_arguments() {
    let b = Type::Bool;
    let op = Type::functional(vec![b.clone(); 2], b.clone());
    let f = Value::Variable(0, op.clone());
    let x = |i| Value::Variable(i, Type::Bool);
    let outer = |v| Value::lambda(vec![op.clone()], v);
    let wrap = |args| {
        outer(Value::lambda(
            vec![b.clone(); 2],
            Value::apply(f.clone(), args),
        ))
    };
    let normalize = |v: &Value| normalize_term(&to_term(v).unwrap()).unwrap();
    assert_eq!(normalize(&wrap(vec![x(1), x(2)])), outer(f.clone()));
    for v in [wrap(vec![x(2), x(1)]), wrap(vec![x(1), x(1)])] {
        assert_eq!(normalize(&v), quote(&to_term(&v).unwrap()).unwrap());
    }
    let captured = Value::lambda(
        vec![b],
        Value::apply(
            Value::constant(crate::module::ModuleId(2), "op".into(), vec![], op),
            vec![x(0), x(0)],
        ),
    );
    assert_eq!(normalize(&captured), captured);
}

#[test]
fn bare_polymorphic_heads_cannot_escape_normalization() {
    for op in [Logic::Eq, Logic::Ite] {
        let term = Expression::atom(Head::Operator(op));
        assert!(normalize_term(&term)
            .unwrap_err()
            .contains("requires an operand"));
    }
    let mono = Expression::atom(Head::Operator(Logic::Not));
    assert!(normalize_term(&mono).is_ok());
    let ite = Value::IfThenElse(
        Box::new(Value::Bool(true)),
        Box::new(Value::Bool(false)),
        Box::new(Value::Bool(true)),
    );
    assert_eq!(normalize_term(&to_term(&ite).unwrap()).unwrap(), ite);
}

#[test]
fn quoting_separate_lambda_binders_preserves_dependent_argument_positions() {
    let mut env = crate::environment::Environment::new_test();
    env.add("type Nat: axiom\ntype Fin[n: Nat]: axiom");
    env.add("define right(n: Nat,m: Nat, x: Fin[n],y: Fin[m]) -> Fin[m] { y }");
    let definition = env.get_definition("right").unwrap();
    let quoted = quote(&to_term(definition).unwrap()).unwrap();
    assert_eq!(quoted.get_type(), definition.get_type());
}
