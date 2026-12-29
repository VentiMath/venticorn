// Modified for Venticorn.
#[test]
fn test_normalizing_exists_inside_neq_lambda() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let f: (Nat, Nat) -> Bool = axiom
            let g: Nat -> Bool = axiom

            theorem goal {
                g != function(x: Nat) {
                        exists(y: Nat) {
                            f(x, y)
                        }
                    }
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "goal",
        &["not f(s0, x0) or not g(s0)", "f(s0, s1) or g(s0)"],
    );
}

#[test]
fn test_normalizing_forall_inside_neq_lambda() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let f: (Nat, Nat) -> Bool = axiom
            let g: Nat -> Bool = axiom

            theorem goal {
                g != function(x: Nat) {
                        forall(y: Nat) {
                            f(x, y)
                        }
                    }
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "goal",
        &["not f(s0, s1) or not g(s0)", "f(s0, x0) or g(s0)"],
    );
}

#[test]
fn test_normalizing_forall_inside_lambda() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let f: (Nat, Nat) -> Bool = axiom
            let g: Nat -> Bool = axiom

            theorem goal {
                g = function(x: Nat) {
                        forall(y: Nat) {
                            f(x, y)
                        }
                    }
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "goal",
        &["not g(x0) or f(x0, x1)", "not f(x0, s0(x0)) or g(x0)"],
    );
}

#[test]
fn test_normalizing_not_or_exists() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let f: Nat -> Bool = axiom
            let g: Nat -> Bool = axiom

            theorem goal {
                not (exists(x: Nat) {
                    f(x)
                } or exists(y: Nat) {
                    g(y)
                })
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(&env, "goal", &["not f(x0)", "not g(x0)"]);
    assert!(norm.map.synthetic_types().is_empty());
    let value = env
        .nodes
        .iter()
        .find_map(|node| node.as_theorem().map(|(_, v)| v))
        .unwrap();
    let raw = norm.clauses_from_value(value).unwrap();
    assert_eq!(raw.len(), 2);
    assert_eq!(raw[0].literals[0].left.args()[0].atomic_variable(), Some(0));
    assert_eq!(raw[1].literals[0].left.args()[0].atomic_variable(), Some(1));
    assert!(norm.map.synthetic_types().is_empty());
}
#[test]
fn test_normalizing_equals_exists() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let b: Bool = axiom
            let f: Nat -> Bool = axiom

            theorem goal {
                b = exists(x: Nat) {
                    f(x)
                }
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(&env, "goal", &["not b or f(s0)", "not f(x0) or b"]);
}
#[test]
fn test_normalizing_functional_or() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let f: Nat -> Bool = axiom
            let g: Nat -> Bool = axiom
            let h: Nat -> Bool = axiom
            let dis: Nat -> Bool = axiom

            theorem goal(a: Nat) {
                dis(a) = (f(a) or g(a) or h(a))
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "goal",
        &[
            "not dis(x0) or h(x0) or g(x0) or f(x0)",
            "not f(x0) or dis(x0)",
            "not g(x0) or dis(x0)",
            "not h(x0) or dis(x0)",
        ],
    );
}
#[test]
fn nested_signs_survive_a_predicate_result_but_not_an_argument() {
    let b = AcornType::Bool;
    let x = AcornValue::Variable(0, b.clone());
    let not = |v| AcornValue::Not(Box::new(v));
    let f = AcornValue::constant(
        ModuleId(2),
        "f".into(),
        vec![],
        AcornType::functional(vec![b.clone()], b.clone()),
    );
    let scope = |v| AcornValue::forall(vec![b.clone()], v);
    let good = scope(not(not(AcornValue::apply(f.clone(), vec![x.clone()]))));
    let bad = scope(AcornValue::apply(f, vec![not(x)]));
    let mut n = KernelContext::new();
    n.register_value(&good, NewConstantType::Local).unwrap();
    assert!(n.clause_from_value(&good).unwrap().literals[0].positive);
    assert!(n.clause_from_value(&bad).is_err());
}
#[test]
fn a_partial_lambda_keeps_its_remaining_parameter_in_scope() {
    let b = AcornType::Bool;
    let v = |i| AcornValue::Variable(i, b.clone());
    let lambda = AcornValue::lambda(vec![b.clone(), b.clone()], AcornValue::implies(v(1), v(2)));
    let partial = AcornValue::apply(lambda, vec![v(0)]).expand_lambdas(1);
    assert_eq!(
        partial,
        AcornValue::lambda(vec![b.clone()], AcornValue::implies(v(0), v(1)))
    );
    let full = AcornValue::apply(partial, vec![AcornValue::Bool(false)]);
    let claim = AcornValue::forall(vec![b.clone()], full);
    let n = KernelContext::new();
    let expected = AcornValue::forall(vec![b.clone()], AcornValue::Not(Box::new(v(0))));
    assert_eq!(
        n.clauses_from_value(&claim).unwrap(),
        n.clauses_from_value(&expected).unwrap()
    );
}
#[test]
fn test_lambda_normalization() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let f1: (Nat, Nat) -> Nat = axiom
            let f2: (Nat, Nat) -> Nat = axiom

            theorem goal {
                forall(a: Nat) {
                    f1(a) = function(b: Nat) {
                        f2(a)(b)
                    }
                }
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(&env, "goal", &["f2(x0, x1) = f1(x0, x1)"]);
}
#[test]
fn test_if_then_else_with_true_branch_under_equality() {
    let mut env = Environment::test();
    env.add(
        r#"
            let a: Bool = axiom
            let b: Bool = axiom
            let d: Bool = axiom

            theorem goal {
                a = if b {
                    true
                } else {
                    d
                }
            }
            "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "goal",
        &["not a or d or b", "not b or a", "not d or b or a"],
    );
}
#[test]
fn test_if_then_else_under_equality() {
    let mut env = Environment::test();
    env.add(
        r#"
            let a: Bool = axiom
            let b: Bool = axiom
            let c: Bool = axiom
            let d: Bool = axiom

            theorem goal {
                a = if b {
                    c
                } else {
                    d
                }
            }
            "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "goal",
        &[
            "not b or not a or c",
            "not a or d or b",
            "not c or not b or a",
            "not d or b or a",
        ],
    );
}
#[test]
fn conditional_equality_with_a_bound_predicate() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Elem: axiom
            let foo: (Elem -> Bool, Elem, Elem) -> Bool = axiom

            theorem goal(f: Elem -> Bool, item: Elem, x: Elem) {
                foo(f, item, x) = if x = item {
                    true
                } else {
                    f(x)
                }
            }
            "#,
    );

    let value = env
        .nodes
        .iter()
        .find_map(|node| node.as_theorem().map(|(_, v)| v))
        .unwrap();
    let mut n = KernelContext::new();
    let clauses = n.normalize(value, true).expect_clauses();
    assert_eq!(
        clauses.iter().map(Clause::len).collect::<Vec<_>>(),
        [3, 2, 3]
    );
    let mut signatures = vec![];
    for clause in &clauses {
        clause.validate();
        n.check_denormalize_renormalize(clause);
        signatures.push(
            clause
                .literals
                .iter()
                .map(|l| l.positive)
                .collect::<Vec<_>>(),
        );
    }
    assert_eq!(
        signatures,
        [
            vec![false, true, true],
            vec![false, true],
            vec![false, true, true]
        ]
    );
}
#[test]
fn test_normalizing_exists_inside_if() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let b: Bool = axiom
            let f: Nat -> Bool = axiom
            let g: Nat -> Bool = axiom

            theorem goal {
                if b {
                    exists(x: Nat) { f(x) }
                } else {
                    exists(y: Nat) { g(y) }
                }
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(&env, "goal", &["not b or f(s0)", "g(s1) or b"]);
}
#[test]
fn literal_probe_distinguishes_structure_from_invalid_bindings() {
    let n = KernelContext::new();
    let a = AcornValue::Variable(0, AcornType::Bool);
    let formula = AcornValue::and(a.clone(), a.clone());
    assert_eq!(n.try_bound_literal(&formula, Some(&[])).unwrap(), None);
    assert_eq!(
        n.try_bound_literal(&a, Some(&[])).unwrap_err(),
        "unbound variable 0 at depth 0"
    );
    let wrong = Term::atom(ClosedType::new(2), Atom::Variable(0));
    assert_eq!(
        n.try_bound_literal(&a, Some(&[wrong])).unwrap_err(),
        "mistyped variable 0, expected Bool"
    );
}
#[test]
fn test_normalizing_lambda_inside_equality() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let z: Nat = axiom
            let f: (Nat, Nat) -> Bool = axiom
            let g: Nat -> Nat = axiom
            let h: (Nat, Nat) -> Nat = axiom

            theorem goal(a: Nat) {
                f(a) = function(b: Nat) {
                    g(h(a, b)) = z
                }
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "goal",
        &[
            "not f(x0, x1) or g(h(x0, x1)) = z",
            "g(h(x0, x1)) != z or f(x0, x1)",
        ],
    );
}
#[test]
fn test_normalizing_function_equality() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let f: Nat -> Nat = axiom
            let g: (Nat, Nat) -> Nat = axiom
            let a: Nat = axiom

            theorem goal {
                f = g(a)
            }
        "#,
    );
    let mut norm = KernelContext::new();
    // We need to add the expanded version here because we don't have the types
    // in the prover.
    norm.check(&env, "goal", &["g(a, x0) = f(x0)", "g(a) = f"]);
}
#[test]
fn test_normalizing_function_inequality() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let f: Nat -> Nat = axiom
            let g: (Nat, Nat) -> Nat = axiom
            let a: Nat = axiom

            theorem goal {
                f != g(a)
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(&env, "goal", &["g(a, s0) != f(s0)"]);
}
#[test]
fn test_normalizing_func_eq_inside_lambda() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let f: Nat -> Bool = axiom
            let g: (Nat, Nat) -> Nat = axiom
            let h: (Nat, Nat) -> Nat = axiom

            theorem goal {
                f = function(x: Nat) {
                    g(x) = h(x)
                }
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "goal",
        &[
            "not f(x0) or h(x0, x1) = g(x0, x1)",
            "h(x0, s0(x0)) != g(x0, s0(x0)) or f(x0)",
        ],
    );
}
#[test]
fn test_normalizing_exists_inside_lambda() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let f: (Nat, Nat) -> Bool = axiom
            let g: Nat -> Bool = axiom

            theorem goal {
                g = function(x: Nat) {
                        exists(y: Nat) {
                            f(x, y)
                        }
                    }
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "goal",
        &["not g(x0) or f(x0, s0(x0))", "not f(x0, x1) or g(x0)"],
    );
}
#[test]
fn a_compound_constructor_argument_has_one_complete_definition() {
    let mut env = Environment::test();
    env.add(
        r#"
structure BoxedBool {
    value: Bool
}
let f: (BoxedBool, BoxedBool) -> BoxedBool = axiom
theorem goal {
    f = function(a: BoxedBool, b: BoxedBool) {
        BoxedBool.new(a.value and b.value)
    }
}
"#,
    );
    let goal = env
        .nodes
        .iter()
        .find_map(|node| {
            node.as_theorem()
                .and_then(|(name, v)| (name == "goal").then_some(v))
        })
        .unwrap();
    let mut n = KernelContext::new();
    let clauses = n.normalize_value(goal, true).unwrap();
    assert_eq!(clauses.len(), 4);
    assert_eq!(n.witness_counts(), (1, 1));
    assert_eq!(n.get_synthetic_info(0).unwrap().clauses(), clauses);
    let rendered: Vec<_> = clauses
        .iter()
        .map(|c| n.display_clause(c).to_string())
        .collect();
    assert_eq!(
        rendered,
        [
            "not s0(x0, x1) or BoxedBool.value(x0)",
            "not s0(x0, x1) or BoxedBool.value(x1)",
            "not BoxedBool.value(x0) or not BoxedBool.value(x1) or s0(x0, x1)",
            "BoxedBool.new(s0(x0, x1)) = f(x0, x1)",
        ]
    );
    assert!(n.proof_clauses(goal).is_err());
    assert_eq!(n.witness_counts(), (1, 1));
}
#[test]
fn definitions_can_follow_an_unrecorded_witness() {
    let mut n = KernelContext::new();
    n.new_synthetic_value(AcornType::Bool).unwrap();
    let v = AcornValue::exists(
        vec![AcornType::Bool],
        AcornValue::Variable(0, AcornType::Bool),
    );
    for id in [1, 2] {
        let clauses = n.normalize_value(&v, false).unwrap();
        assert_eq!(clauses.len(), 1);
        assert_eq!(n.get_synthetic_info(id).unwrap().ids(), [id]);
    }
    assert_eq!(n.witness_counts(), (1, 2));
    assert!(n.get_synthetic_info(0).is_none());
    assert_eq!(n.get_synthetic_info(1).unwrap().ids(), [1]);
}
#[test]
fn test_normalizing_pre_expanded_exists_inside_lambda() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let f: (Nat, Nat) -> Bool = axiom
            let g: Nat -> Bool = axiom

            theorem goal(a: Nat) {
                g(a) = function(x: Nat) {
                            exists(y: Nat) {
                                f(x, y)
                            }
                        }(a)
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "goal",
        &["not g(x0) or f(x0, s0(x0))", "not f(x0, x1) or g(x0)"],
    );
}
#[test]
fn test_more_normalizing_function_equality() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom

            let is_min: (Nat -> Bool, Nat) -> Bool = axiom
            let gcd_term: (Nat, Nat) -> Bool = axiom
            let p: Nat = axiom
            let f: Nat -> Bool = axiom

            theorem goal {
                is_min(gcd_term(p)) = f
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "goal",
        &["is_min(gcd_term(p), x0) = f(x0)", "is_min(gcd_term(p)) = f"],
    );
}
#[test]
fn test_normalizing_boolean_function_inequality() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom
            let f: Nat -> Bool = axiom
            let g: Nat -> Bool = axiom

            theorem goal {
                f != g
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(&env, "goal", &["g != f"]);
}
#[test]
fn test_normalizing_boolean_function_equality() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Nat: axiom
            let f: Nat -> Bool = axiom
            let g: Nat -> Bool = axiom

            theorem goal {
                f = g
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(&env, "goal", &["g(x0) = f(x0)", "g = f"]);
}
#[test]
fn test_normalizing_lambda_inside_lambda() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Elem: axiom
            type Foo: axiom
            let nil: Foo = axiom
            let cons: (Elem, Foo) -> Foo = axiom
            let p: (Foo, Elem) -> Bool = axiom
            let item: Elem = axiom

            theorem goal {
                function (x0: Foo -> Bool) {
                    (
                        x0(nil) and
                        forall (x1: Elem, x2: Foo) {
                            x0(x2) implies x0(cons(x1, x2))
                        }
                    ) implies
                    forall (x1: Foo) { x0(x1) }
                }
                (
                    function (x0: Foo) {
                        p(x0, item)
                    }
                )
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "goal",
        &[
            "not p(nil, item) or p(s1, item) or p(x0, item)",
            "not p(cons(s0, s1), item) or not p(nil, item) or p(x0, item)",
        ],
    );
}
#[test]
fn test_normalizing_lambda_applied_to_lambda() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Foo: axiom
            let a: Foo = axiom
            let g: Foo -> Bool = axiom

            theorem goal {
                function(f: Foo -> Bool) {
                    f(a)
                }
                (
                    function(x: Foo) {
                        g(x)
                    }
                )
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(&env, "goal", &["g(a)"]);
}
#[test]
fn test_normalizing_lambda_applied_to_lambda_with_capture() {
    let mut env = Environment::test();
    env.add(
        r#"
            type Foo: axiom
            let a: Foo = axiom
            let b: Foo = axiom
            let g: (Foo, Foo) -> Bool = axiom

            theorem goal {
                function(f: Foo -> Bool) {
                    f(a)
                }(
                    function(x: Foo) {
                        g(x, b)
                    }
                )
            }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(&env, "goal", &["g(a, b)"]);
}
#[test]
fn redefining_a_witness_group_does_not_replace_its_evidence() {
    let mut n = KernelContext::new();
    let v = AcornValue::exists(
        vec![AcornType::Bool],
        AcornValue::Variable(0, AcornType::Bool),
    );
    let clauses = n.normalize_value(&v, false).unwrap();
    assert!(n
        .define_synthetic_atoms(0..1, &[])
        .unwrap_err()
        .contains("already defined"));
    assert_eq!(n.get_synthetic_info(0).unwrap().clauses, clauses);
    assert!(n.has_synthetic_definition(&v).unwrap());
    assert_eq!(n.witness_counts(), (1, 1));
}
#[test]
fn quantified_guard_uses_opposite_scopes_for_the_two_implications() {
    let test = AcornValue::Exists(
        vec![AcornType::Bool],
        Box::new(AcornValue::Variable(0, AcornType::Bool)),
    );
    let flag = |s: &str| AcornValue::constant(ModuleId(2), s.into(), vec![], AcornType::Bool);
    let value = AcornValue::IfThenElse(Box::new(test), Box::new(flag("yes")), Box::new(flag("no")));
    let mut n = KernelContext::new();
    let clauses = n.normalize(&value, true).expect_clauses();
    assert_eq!(clauses.len(), 2);
    assert_eq!(n.map.synthetic_types().len(), 1);
    assert!(clauses[0].has_any_variable());
    assert!(!clauses[1].has_any_variable());
    assert!(n.clauses_from_value(&value).is_err());
    assert_eq!(n.map.synthetic_types().len(), 1);
}
#[test]
fn proof_conditions_propagate_negation_only_to_the_arms() {
    let n = KernelContext::new();
    let v = |i| AcornValue::Variable(i, AcornType::Bool);
    let branch = AcornValue::IfThenElse(
        Box::new(v(0)),
        Box::new(AcornValue::and(v(1), v(2))),
        Box::new(v(3)),
    );
    for neg in [false, true] {
        let body = if neg {
            AcornValue::Not(Box::new(branch.clone()))
        } else {
            branch.clone()
        };
        let formula = AcornValue::forall(vec![AcornType::Bool; 4], body);
        let rows = n.clauses_from_value(&formula).unwrap();
        assert_eq!(rows.len(), if neg { 2 } else { 3 });
        for (i, row) in rows.iter().enumerate() {
            assert_eq!(row.literals[0].positive, i + 1 == rows.len());
            assert!(row.literals[1..].iter().all(|l| l.positive != neg));
        }
    }
}
#[test]
fn compound_guard_in_a_predicate_argument() {
    let mut n = KernelContext::new();
    let b = AcornType::Bool;
    let flag = |s: &str| AcornValue::constant(ModuleId(2), s.into(), vec![], b.clone());
    let f = AcornValue::constant(
        ModuleId(2),
        "f".into(),
        vec![],
        AcornType::functional(vec![b.clone()], b.clone()),
    );
    let arg = AcornValue::IfThenElse(
        Box::new(AcornValue::and(flag("p"), flag("q"))),
        Box::new(flag("a")),
        Box::new(flag("b")),
    );
    let value = AcornValue::apply(f, vec![arg]);
    n.register_value(&value, NewConstantType::Global).unwrap();
    let rows = n.clauses_from_value(&value).unwrap();
    assert_eq!(rows.iter().map(Clause::len).collect::<Vec<_>>(), [3, 2, 2]);
    let neg = n
        .clauses_from_value(&AcornValue::Not(Box::new(value)))
        .unwrap();
    for (a, b) in rows.iter().zip(&neg) {
        let last = a.len() - 1;
        assert_eq!(a.literals[..last], b.literals[..last]);
        assert_eq!(a.literals[last].negate(), b.literals[last]);
    }
}
#[test]
fn conditional_head_and_argument_are_independent() {
    let mut n = KernelContext::new();
    let boolean = AcornType::Bool;
    let ftype = AcornType::functional(vec![boolean.clone()], boolean.clone());
    let name = |s: &str, ty| AcornValue::constant(ModuleId(2), s.into(), vec![], ty);
    let choose = |test, a, b| AcornValue::IfThenElse(Box::new(test), Box::new(a), Box::new(b));
    let head = choose(
        name("p", boolean.clone()),
        name("f", ftype.clone()),
        name("g", ftype),
    );
    let arg = choose(
        name("q", boolean.clone()),
        name("a", boolean.clone()),
        name("b", boolean),
    );
    let app = AcornValue::apply(head, vec![arg]);
    n.register_value(&app, NewConstantType::Global).unwrap();
    let Branching::If(heads) = Clausifier::proof(&n).term_with_bindings(&app, &[]).unwrap() else {
        panic!()
    };
    let (Branching::If(left), Branching::If(right)) = (heads.1, heads.2) else {
        panic!()
    };
    assert_eq!(left.0, right.0);
    assert_ne!(heads.0, left.0);
    let leaf = |b| {
        if let Branching::Plain(t) = b {
            t
        } else {
            panic!()
        }
    };
    let (fa, fb, ga, gb) = (leaf(left.1), leaf(left.2), leaf(right.1), leaf(right.2));
    assert_ne!(fa.head(), ga.head());
    assert_eq!(fa.head(), fb.head());
    assert_eq!(ga.head(), gb.head());
    assert_ne!(fa.args(), fb.args());
    assert_eq!(fa.args(), ga.args());
    assert_eq!(fb.args(), gb.args());
}
#[test]
fn nested_term_branches_keep_their_own_guards() {
    let mut n = KernelContext::new();
    let atom = |s: &str| AcornValue::constant(ModuleId(2), s.into(), vec![], AcornType::Bool);
    let choose = |s, b| {
        AcornValue::IfThenElse(
            Box::new(atom(s)),
            Box::new(b),
            Box::new(AcornValue::Bool(true)),
        )
    };
    let nested = choose("outer", choose("inner", AcornValue::Bool(false)));
    n.register_value(&nested, NewConstantType::Global).unwrap();
    let Branching::If(branch) = Clausifier::proof(&n)
        .term_with_bindings(&nested, &[])
        .unwrap()
    else {
        panic!()
    };
    assert!(matches!(branch.1, Branching::If(_)));
    assert!(n.try_value_to_if_term(&nested, &[]).is_err());
}
#[test]
fn conditional_terms_preserve_the_binding_environment() {
    let n = KernelContext::new();
    let v = AcornValue::Variable(0, AcornType::Bool);
    let branch = AcornValue::IfThenElse(
        Box::new(v.clone()),
        Box::new(v.clone()),
        Box::new(AcornValue::Bool(true)),
    );
    assert!(n.try_value_to_if_term(&v, &[]).unwrap().is_none());
    assert!(n.try_value_to_if_term(&branch, &[]).is_err());
    let x = Term::atom(crate::term::BOOL, Atom::Variable(7));
    assert_eq!(
        n.try_value_to_if_term(&branch, std::slice::from_ref(&x))
            .unwrap(),
        Some((Literal::positive(x.clone()), x, Term::new_true()))
    );
}
#[test]
fn negation_preserves_the_compound_comparison_fallback() {
    let n = KernelContext::new();
    let pair = AcornValue::and(AcornValue::Bool(true), AcornValue::Bool(false));
    let not_pair = AcornValue::Not(Box::new(pair));
    assert_eq!(n.try_comparison_term(&not_pair, None).unwrap(), None);
    let value = AcornValue::equals(not_pair, AcornValue::Bool(true));
    assert!(n.proof_condition(&value).unwrap().is_empty());
}
#[test]
fn compound_boolean_comparisons_cover_both_directions() {
    let n = KernelContext::new();
    for a in [true, false] {
        for b in [true, false] {
            for c in [true, false] {
                let left = AcornValue::and(AcornValue::Bool(a), AcornValue::Bool(b));
                let right = AcornValue::Bool(c);
                for (v, expected) in [
                    (
                        AcornValue::equals(left.clone(), right.clone()),
                        (a && b) == c,
                    ),
                    (AcornValue::not_equals(left, right), (a && b) != c),
                ] {
                    let clauses = n.proof_condition(&v).unwrap();
                    assert_eq!(clauses.is_empty(), expected, "{v}");
                    assert!(clauses.iter().all(Clause::is_impossible));
                }
            }
        }
    }
}
#[test]
fn compound_comparisons_are_distinct_from_failed_lookups() {
    let n = KernelContext::new();
    let flag = AcornValue::constant(ModuleId(2), "unknown".into(), vec![], AcornType::Bool);
    let pair = AcornValue::and(AcornValue::Bool(true), flag.clone());
    assert!(n.try_comparison_term(&flag, None).is_err());
    assert_eq!(n.try_comparison_term(&pair, None).unwrap(), None);
}
#[test]
fn negating_an_implication_requires_a_true_antecedent_and_a_false_consequent() {
    let n = KernelContext::new();
    for a in [true, false] {
        for b in [true, false] {
            let v = AcornValue::implies(AcornValue::Bool(a), AcornValue::Bool(b));
            let pos = n.proof_condition(&v).unwrap();
            let neg = n.proof_condition(&AcornValue::Not(Box::new(v))).unwrap();
            assert_eq!(pos.is_empty(), !a || b);
            assert_eq!(neg.is_empty(), a && !b);
        }
    }
}
#[test]
fn negated_quantifiers_exchange_roles_without_leaking_binders() {
    let mut n = KernelContext::new();
    let v = AcornValue::Variable(0, AcornType::Bool);
    let neg = |v| AcornValue::Not(Box::new(v));
    let exists = neg(AcornValue::exists(vec![AcornType::Bool], v.clone()));
    let forall = neg(AcornValue::forall(vec![AcornType::Bool], v));
    let clauses = n.proof_condition(&exists).unwrap();
    let lit = &clauses[0].literals[0];
    assert!(!lit.positive);
    assert_eq!(lit.left.head(), Atom::Variable(0));
    assert!(n.proof_condition(&forall).is_err());
    let clauses = Clausifier::new(&mut n).clauses(&forall).unwrap();
    let lit = &clauses[0].literals[0];
    assert!(!lit.positive);
    assert_eq!(
        lit.left.head(),
        Atom::Symbol(crate::atom::Symbol::Synthetic(0))
    );
}
#[test]
fn explicit_boolean_constants_use_the_empty_clause_conventions() {
    let n = KernelContext::new();
    let v = AcornValue::not_equals(AcornValue::Bool(true), AcornValue::Bool(true));
    assert_eq!(n.proof_clauses(&v).unwrap(), [Clause::impossible()]);
    assert!(n
        .proof_clauses(&AcornValue::equals(
            AcornValue::Bool(false),
            AcornValue::Bool(false)
        ))
        .unwrap()
        .is_empty());
}
#[test]
fn proof_conditions_preserve_true_false_and_universal_bindings() {
    let n = KernelContext::new();
    assert!(n
        .proof_condition(&AcornValue::Bool(true))
        .unwrap()
        .is_empty());
    assert_eq!(
        n.proof_condition(&AcornValue::Bool(false)).unwrap(),
        [Clause::impossible()]
    );
    let v = AcornValue::forall(
        vec![AcornType::Bool],
        AcornValue::Variable(0, AcornType::Bool),
    );
    assert!(n.proof_condition(&v).unwrap()[0].has_any_variable());
}
#[test]
fn nested_literals_cannot_register_their_own_constants() {
    let c = AcornValue::constant(
        crate::module::ModuleId(2),
        "flag".into(),
        vec![],
        AcornType::Bool,
    );
    let value = AcornValue::and(
        AcornValue::Bool(true),
        AcornValue::forall(vec![AcornType::Bool], c),
    );
    let mut n = KernelContext::new();
    assert!(n.proof_condition(&value).is_err());
    assert!(n
        .register_value(&value, NewConstantType::Disallowed)
        .is_err());
    n.register_value(&value, NewConstantType::Local).unwrap();
    let first = n.proof_condition(&value).unwrap();
    assert_eq!(first, n.proof_condition(&value).unwrap());
}
#[test]
fn sorted_proof_clauses_keep_redundancy_for_evidence_matching() {
    let mut n = KernelContext::new();
    let a = AcornValue::constant(ModuleId(2), "p".into(), vec![], AcornType::Bool);
    n.register_value(&a, NewConstantType::Local).unwrap();
    let eq = AcornValue::equals(a.clone(), a.clone());
    let v = AcornValue::or(eq, AcornValue::or(a.clone(), a));
    assert!(n.proof_condition(&v).unwrap().is_empty());
    let raw = n.proof_clauses(&v).unwrap();
    assert_eq!(raw[0].len(), 3);
    assert!(raw[0].literals.windows(2).all(|pair| pair[0] <= pair[1]));
}
#[test]
fn a_proof_condition_cannot_allocate_an_existential() {
    let n = KernelContext::new();
    let value = AcornValue::exists(
        vec![AcornType::Bool],
        AcornValue::Variable(0, AcornType::Bool),
    );
    assert!(n.proof_condition(&value).is_err());
    assert!(n.get_synthetic_type(0).is_none());
}
#[test]
fn sibling_binders_keep_distinct_variables_when_distributed() {
    let each = || {
        AcornValue::forall(
            vec![AcornType::Bool],
            AcornValue::Variable(0, AcornType::Bool),
        )
    };
    let mut n = KernelContext::new();
    let value = AcornValue::or(each(), each());
    // Proofs always distribute, including when facts use closed predicates.
    let distributed = n.proof_condition(&value).unwrap();
    assert_eq!(distributed.len(), 1);
    let literals = &distributed[0].literals;
    assert_eq!(literals.len(), 2);
    assert_ne!(literals[0].left.head(), literals[1].left.head());

    let facts = n.normalize_value(&value, false).unwrap();
    {
        // Each binder has its own predicate and both defining implications.
        assert_eq!(facts.len(), 5);
        let conclusion = &facts[4];
        assert!(!conclusion.has_any_variable());
        assert_eq!(conclusion.literals.len(), 2);
        for literal in &conclusion.literals {
            let definitions: Vec<_> = facts[..4]
                .iter()
                .filter(|row| row.literals.iter().any(|l| l.left == literal.left))
                .collect();
            assert_eq!(definitions.len(), 2);
            assert_eq!(
                definitions
                    .iter()
                    .filter(|row| row.has_any_variable())
                    .count(),
                1
            );
        }
    }
}
#[test]
fn monomorphs_are_reserved_before_term_decoding() {
    let v = |t| AcornValue::constant(ModuleId(2), "flag".into(), vec![t], AcornType::Bool);
    let (a, b) = (v(AcornType::Bool), v(AcornType::Empty));
    let mut n = KernelContext::new();
    assert!(n.bound_term(&b, None).is_err());
    n.register_value(
        &AcornValue::and(a.clone(), b.clone()),
        NewConstantType::Global,
    )
    .unwrap();
    assert_eq!(
        n.bound_term(&b, None).unwrap().head(),
        Atom::Symbol(crate::atom::Symbol::TypeApplication(1))
    );
    assert_eq!(
        n.bound_term(&a, None).unwrap().head(),
        Atom::Symbol(crate::atom::Symbol::TypeApplication(0))
    );
}
#[test]
fn registered_signatures_include_nested_argument_and_result_types() {
    let elem = AcornType::Data(
        crate::acorn_type::Datatype::new(ModuleId(2), "Item".into()),
        vec![],
    );
    let list = AcornType::Data(
        crate::acorn_type::Datatype::new(ModuleId(2), "List".into()),
        vec![elem.clone()],
    );
    let ty = AcornType::functional(vec![list.clone()], elem.clone());
    let mut n = KernelContext::new();
    let id = n.declare_synthetic_atom(ty.clone()).unwrap();
    let tid = n.map.get_closed_type(&ty).unwrap();
    assert_eq!(
        n.bound_term(&KernelContext::synthetic_value(id, ty), None)
            .unwrap()
            .get_term_type(),
        tid
    );
    for t in [elem, list] {
        assert_eq!(n.map.get_type(n.map.get_closed_type(&t).unwrap()), &t);
    }
}
#[test]
fn unregistered_variable_type_is_rejected_during_decoding() {
    let ty = AcornType::functional(vec![AcornType::Bool], AcornType::Bool);
    let var = AcornValue::Variable(0, ty.clone());
    let mut n = KernelContext::new();
    assert!(n.bound_term(&var, None).is_err());
    assert!(n.map.get_closed_type(&ty).is_err());
    n.register_value(&var, NewConstantType::Local).unwrap();
    assert_eq!(
        n.bound_term(&var, None).unwrap().get_term_type(),
        n.map.get_closed_type(&ty).unwrap()
    );
}
#[test]
fn type_lookup_never_reserves_an_identity() {
    let mut n = KernelContext::new();
    let ty = AcornType::functional(vec![AcornType::Bool], AcornType::Bool);
    assert!(n.map.get_closed_type(&ty).is_err());
    assert!(n.map.get_closed_type(&ty).is_err());
    let id = n.map.add_type(&ty);
    assert_eq!(n.map.get_closed_type(&ty).unwrap(), id);
    assert_eq!(n.denormalize_type(id).unwrap(), &ty);
}
#[test]
fn type_visit_includes_partial_results_and_phantom_arguments() {
    let flag = AcornType::Bool;
    let f = AcornType::functional(vec![flag.clone(), flag.clone()], flag.clone());
    let term = AcornValue::constant(ModuleId(2), "f".into(), vec![AcornType::Empty], f.clone());
    let partial = AcornValue::apply(term, vec![AcornValue::Bool(true)]);
    let mut types = vec![];
    partial.for_each_type(&mut |ty| types.push(ty.clone()));
    assert_eq!(types, vec![f, AcornType::Empty, partial.get_type()]);
}
#[test]
fn input_cannot_borrow_the_next_witness_identity() {
    let mut n = KernelContext::new();
    let value = AcornValue::exists(
        vec![AcornType::Bool],
        KernelContext::synthetic_value(0, AcornType::Bool),
    );
    assert!(n.normalize_value(&value, true).is_err());
    assert!(n.get_synthetic_type(0).is_none());
    assert_eq!(n.witness_counts(), (0, 0));
}
#[test]
fn lookup_failure_does_not_commit_pending_witnesses() {
    let mut n = KernelContext::new();
    let value = AcornValue::exists(
        vec![AcornType::Bool],
        AcornValue::and(
            AcornValue::Variable(0, AcornType::Bool),
            AcornValue::constant(ModuleId(2), "absent".into(), vec![], AcornType::Bool),
        ),
    );
    assert!(n
        .normalize_value(&value, NewConstantType::Disallowed)
        .is_err());
    assert!(n.map.synthetic_types().is_empty());
    assert_eq!(n.witness_counts(), (0, 0));
    n.normalize_value(&value, NewConstantType::Local).unwrap();
    assert_eq!(n.get_synthetic_info(0).unwrap().ids(), &[0]);
}
#[test]
fn registration_stops_at_the_first_unknown_witness() {
    let flag = |s: &str| AcornValue::constant(ModuleId(2), s.into(), vec![], AcornType::Bool);
    let value = AcornValue::and(
        flag("a"),
        AcornValue::or(
            KernelContext::synthetic_value(5, AcornType::Bool),
            flag("b"),
        ),
    );
    let mut n = KernelContext::new();
    assert!(n.register_value(&value, NewConstantType::Local).is_err());
    let known = n
        .term_from_value(&flag("a"), NewConstantType::Disallowed)
        .unwrap();
    assert!(matches!(
        known.head(),
        Atom::Symbol(crate::atom::Symbol::ScopedConstant(_))
    ));
    assert!(n
        .term_from_value(&flag("b"), NewConstantType::Disallowed)
        .is_err());
}
#[test]
fn constant_visits_keep_repetitions_and_branch_order() {
    let flag = |s: &str| AcornValue::constant(ModuleId(2), s.into(), vec![], AcornType::Bool);
    let value = AcornValue::and(flag("a"), AcornValue::or(flag("b").negate(), flag("a")));
    let mut seen = vec![];
    value.for_each_constant(&mut |c| seen.push(c.clone()));
    assert_eq!(seen.len(), 3);
    assert_eq!(seen[0], seen[2]);
    assert_ne!(seen[1], seen[2]);
    let mut matches = vec![];
    value.find_constants(&|c| c == &seen[0], &mut matches);
    assert_eq!(matches, vec![seen[0].clone(); 2]);
}
#[test]
fn overflowing_binder_range_fails_before_substitution() {
    let value = AcornValue::exists(
        vec![AcornType::Bool],
        AcornValue::Variable(0, AcornType::Bool),
    );
    let mut n = KernelContext::new();
    let stack = vec![AcornType::Bool; usize::from(AtomId::MAX)];
    assert_eq!(
        n.skolemize(&stack, value).unwrap_err(),
        "too many bound variables"
    );
    assert!(n.map.synthetic_types().is_empty());
}
#[test]
fn functional_witness_keeps_outer_and_inner_arguments_distinct() {
    let ty = AcornType::Bool;
    let predicate = AcornType::functional(vec![ty.clone()], ty.clone());
    let application = AcornValue::apply(
        AcornValue::Variable(1, predicate.clone()),
        vec![AcornValue::Variable(2, ty.clone())],
    );
    let value = AcornValue::forall(
        vec![ty.clone()],
        AcornValue::exists(
            vec![predicate.clone()],
            AcornValue::forall(vec![ty.clone()], application),
        ),
    );
    let mut n = KernelContext::new();
    let clauses = n.normalize_value(&value, false).unwrap();
    let head = &clauses[0].literals[0].left;
    assert_eq!(
        head.head(),
        crate::atom::Atom::Symbol(crate::atom::Symbol::Synthetic(0))
    );
    assert_eq!(head.args().len(), 2);
    assert_eq!(head.args()[0].atomic_variable(), Some(0));
    assert_eq!(head.args()[1].atomic_variable(), Some(1));
    assert_eq!(
        n.get_synthetic_type(0),
        Some(&AcornType::functional(vec![ty], predicate))
    );
}
#[test]
fn test_functional_skolemization() {
    // This matches a pattern that failed in finite_constraint proving
    let mut env = Environment::test();
    env.add(
        r#"
            type Elem: axiom
            type List: axiom
            let contains: (List, Elem) -> Bool = axiom
            define finite_constraint(p: Elem -> Bool) -> Bool {
                exists(lst: List) {
                    forall(x: Elem) {
                        p(x) implies contains(lst, x)
                    }
                }
            }
            theorem test_finite(p: Elem -> Bool) {
                not finite_constraint(p) or
                exists(lst: List) {
                    forall(x: Elem) {
                        p(x) implies contains(lst, x)
                    }
                }
            }
            "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "test_finite",
        &["not finite_constraint(x0) or not x0(x1) or contains(s0(x0), x1)"],
    );
}
#[test]
fn invalid_declaration_groups_cannot_partially_publish() {
    let mut n = KernelContext::new();
    for _ in 0..2 {
        n.declare_synthetic_atom(AcornType::Bool).unwrap();
    }
    for range in [0..1, 0..3, 2..2] {
        assert!(n.define_synthetic_atoms(range, &[]).is_err());
    }
    assert_eq!(n.witness_counts(), (0, 0));
    n.define_synthetic_atoms(1..2, &[]).unwrap();
    assert!(n.define_synthetic_atoms(0..2, &[]).is_err());
    assert_eq!(n.witness_counts(), (1, 1));
    assert!(n.get_synthetic_info(0).is_none());
    assert_eq!(n.get_synthetic_info(1).unwrap().ids(), &[1]);
}
#[test]
fn two_partial_applications_retain_their_typed_equality() {
    let ty = AcornType::Data(
        crate::acorn_type::Datatype::new(ModuleId(2), "Item".into()),
        vec![],
    );
    let binary = AcornType::functional(vec![ty.clone(), ty.clone()], ty.clone());
    let term = |name: &str, t: &AcornType| {
        AcornValue::constant(ModuleId(2), name.into(), vec![], t.clone())
    };
    let partial = |f, x| AcornValue::apply(term(f, &binary), vec![term(x, &ty)]);
    let same = AcornValue::equals(partial("f", "a"), partial("f", "a"));
    assert!(KernelContext::new()
        .normalize_value(&same, false)
        .unwrap()
        .is_empty());
    let value = AcornValue::equals(partial("f", "a"), partial("g", "b"));
    let mut n = KernelContext::new();
    let result = n.normalize_value(&value, false).unwrap();
    assert_eq!(result.len(), 2);
    assert!(result[0].has_any_variable());
    assert!(!result[1].has_any_variable());
    assert_eq!(
        result,
        n.normalize_value(&value, NewConstantType::Disallowed)
            .unwrap()
    );
    assert_eq!(result[1..], Clausifier::proof(&n).clauses(&value).unwrap());
}
#[test]
fn pointwise_expansion_and_function_equality_have_distinct_uses() {
    let ty = AcornType::Data(
        crate::acorn_type::Datatype::new(ModuleId(2), "Item".into()),
        vec![],
    );
    let signature = AcornType::functional(vec![ty.clone()], ty);
    let term =
        |name: &str| AcornValue::constant(ModuleId(2), name.into(), vec![], signature.clone());
    let value = AcornValue::equals(term("f"), term("g"));
    let mut n = KernelContext::new();
    assert!(Clausifier::proof(&n).clauses(&value).is_err());
    n.register_value(&value, NewConstantType::Global).unwrap();
    let direct = Clausifier::proof(&n).clauses(&value).unwrap();
    let expanded = n
        .lower_proposition_to_clauses(&value, false.into())
        .unwrap();
    assert_eq!((direct.len(), expanded.len()), (1, 1));
    assert!(!direct[0].has_any_variable());
    assert!(expanded[0].has_any_variable());
    let normal = n.normalize_value(&value, false).unwrap();
    assert!(normal.contains(&direct[0]) && normal.contains(&expanded[0]));
}
#[test]
fn reordered_conjuncts_match_only_with_the_same_witness_slots() {
    let mut n = KernelContext::new();
    let var = |i| AcornValue::Variable(i, AcornType::Bool);
    let query = |a, b| AcornValue::exists(vec![AcornType::Bool; 2], AcornValue::and(a, b));
    n.normalize_value(&query(var(0), var(1).negate()), true)
        .unwrap();
    let info = n.get_synthetic_info(0).unwrap();
    assert_eq!(info.clauses().len(), 2);
    assert!(std::ptr::eq(info, n.get_synthetic_info(1).unwrap()));
    assert_eq!(info.to_string().matches(" and ").count(), 1);
    assert!(n
        .has_synthetic_definition(&query(var(1).negate(), var(0)))
        .unwrap());
    assert!(!n
        .has_synthetic_definition(&query(var(0).negate(), var(1)))
        .unwrap());
    assert_eq!(n.witness_counts(), (1, 2));
}
#[test]
fn high_witness_ids_stay_distinct_from_universal_variables() {
    let mut n = KernelContext::new();
    for _ in 0..AtomId::MAX {
        n.map.declare_synthetic(crate::term::BOOL).unwrap();
    }
    let value = AcornValue::exists(
        vec![AcornType::Bool],
        AcornValue::Variable(0, AcornType::Bool),
    );
    let clauses = n.normalize_value(&value, true).unwrap();
    assert_eq!(
        n.get_synthetic_info(AtomId::MAX).unwrap().ids(),
        &[AtomId::MAX]
    );
    let generalized = KernelContext::generalize_witnesses(&clauses, &[AtomId::MAX]).unwrap();
    assert!(generalized[0].has_any_variable());
    assert!(n.normalize_value(&value, true).is_err());
    assert_eq!(n.witness_counts(), (1, 1));
}
#[test]
fn source_clauses_split_only_at_conjunctions() {
    let mut n = KernelContext::new();
    let flag = AcornValue::constant(
        ModuleId::FIRST_NORMAL,
        "flag".into(),
        vec![],
        AcornType::Bool,
    );
    n.term_from_value(&flag, false).unwrap();
    let both = AcornValue::and(AcornValue::or(flag.clone(), flag.clone()), flag);
    let clauses = n.clauses_from_value(&both).unwrap();
    assert_eq!(clauses.iter().map(Clause::len).collect::<Vec<_>>(), [2, 1]);
    assert!(n
        .clauses_from_value(&AcornValue::Bool(true))
        .unwrap()
        .is_empty());
    assert_eq!(
        n.clauses_from_value(&AcornValue::Bool(false)).unwrap(),
        [Clause::impossible()]
    );
}
#[test]
fn round_trip_the_empty_clause_as_false() {
    let mut n = KernelContext::new();
    let value = n.quote_clause(&Clause::impossible());
    assert_eq!(value, AcornValue::Bool(false));
    assert_eq!(
        n.normalize_value(&value, NewConstantType::Disallowed)
            .unwrap(),
        [Clause::impossible()]
    );
}
#[test]
fn raw_disjunctions_preserve_repeated_literals_in_source_order() {
    let n = KernelContext::new();
    let a = AcornValue::Variable(0, AcornType::Bool);
    let b = AcornValue::Variable(1, AcornType::Bool);
    let clause = n
        .clause_from_value(&AcornValue::forall(
            vec![AcornType::Bool; 2],
            AcornValue::or(b.clone(), AcornValue::or(a, b)),
        ))
        .unwrap();
    let heads: Vec<_> = clause.literals.iter().map(|l| l.left.head()).collect();
    assert_eq!(
        heads,
        [Atom::Variable(1), Atom::Variable(0), Atom::Variable(1)]
    );
}
#[test]
fn lookup_only_names_require_the_original_type() {
    let mut n = KernelContext::new();
    let flag = |ty| AcornValue::constant(ModuleId::FIRST_NORMAL, "flag".into(), vec![], ty);
    let original = n.term_from_value(&flag(AcornType::Bool), true).unwrap();
    assert!(n
        .term_from_value(&flag(AcornType::Empty), NewConstantType::Disallowed)
        .is_err());
    assert_eq!(
        n.term_from_value(&flag(AcornType::Bool), NewConstantType::Disallowed)
            .unwrap(),
        original
    );
}
#[test]
fn witness_queries_leave_the_next_allocation_unchanged() {
    let mut n = KernelContext::new();
    let query = AcornValue::exists(
        vec![AcornType::Bool],
        AcornValue::Variable(0, AcornType::Bool),
    );
    n.normalize_value(&query, true).unwrap();
    let info = n.find_exact_synthetic_info(&query).unwrap().unwrap();
    assert_eq!(info.ids(), &[0]);
    assert!(info.to_string().contains("s0"));
    n.normalize_value(&query, true).unwrap();
    assert_eq!(n.get_synthetic_info(1).unwrap().ids(), &[1]);
    assert_eq!(n.witness_counts(), (1, 2));
}
#[test]
fn clause_conversion_keeps_binder_numbers_and_refuses_new_symbols() {
    let mut n = KernelContext::new();
    let value = AcornValue::forall(
        vec![AcornType::Bool; 2],
        AcornValue::Variable(1, AcornType::Bool),
    );
    let c = n.clause_from_value(&value).unwrap();
    assert_eq!(c.literals[0].left.head(), Atom::Variable(1));
    let flag = AcornValue::constant(
        ModuleId::FIRST_NORMAL,
        "flag".into(),
        vec![],
        AcornType::Bool,
    );
    assert!(n.clause_from_value(&flag).is_err());
    n.normalize_value(&flag, true).unwrap();
    assert!(n.clause_from_value(&flag).is_ok());
    assert!(n
        .clause_from_value(&AcornValue::and(flag.clone(), flag))
        .is_err());
}
#[test]
fn lookup_only_normalization_reuses_known_constants_and_instances() {
    let mut n = KernelContext::new();
    for params in [vec![], vec![AcornType::Bool]] {
        let value = AcornValue::constant(
            ModuleId::FIRST_NORMAL,
            "flag".into(),
            params,
            AcornType::Bool,
        );
        assert!(n
            .normalize_value(&value, NewConstantType::Disallowed)
            .is_err());
        let clauses = n.normalize_value(&value, NewConstantType::Global).unwrap();
        assert_eq!(
            n.normalize_value(&value, NewConstantType::Disallowed)
                .unwrap(),
            clauses
        );
    }
}
#[test]
fn boolean_comparisons_preserve_negation_parity() {
    let mut n = KernelContext::new();
    let v = AcornValue::Variable(0, AcornType::Bool);
    let t = AcornValue::Bool(true);
    for op in [BinaryOp::Equals, BinaryOp::NotEquals] {
        for left in [false, true] {
            for right in [false, true] {
                let a = if left { v.clone().negate() } else { v.clone() };
                let b = if right {
                    AcornValue::Bool(false)
                } else {
                    t.clone()
                };
                let value = AcornValue::Binary(op.clone(), Box::new(a), Box::new(b));
                n.register_value(&value, NewConstantType::Local).unwrap();
                let lit = n.bound_literal(&value, None).unwrap();
                assert_eq!(lit.positive, (op == BinaryOp::Equals) ^ left ^ right);
                assert!(lit.right.is_true());
            }
        }
    }
    assert!(n.term_from_value(&AcornValue::Bool(false), true).is_err());
}
#[test]
fn witness_keys_preserve_slots_across_conjuncts() {
    let mut n = KernelContext::new();
    let query = |second| {
        AcornValue::exists(
            vec![AcornType::Bool, AcornType::Bool],
            AcornValue::and(
                AcornValue::Variable(0, AcornType::Bool),
                AcornValue::Variable(second, AcornType::Bool),
            ),
        )
    };
    n.normalize_value(&query(1), true).unwrap();
    assert!(n.has_synthetic_definition(&query(1)).unwrap());
    assert!(!n.has_synthetic_definition(&query(0)).unwrap());
}
#[test]
fn witness_conditions_reuse_known_functions_without_creating_evidence() {
    use crate::{expression::Expression, project::Project};

    let mut env = Environment::test();
    env.add(
        "type Item: axiom\nlet p: (Item -> Item) -> Bool = axiom\nlet q: (Item, Item -> Item) -> Bool = axiom",
    );
    let project = Project::new_mock();
    let eval = |s: &str| {
        env.bindings
            .evaluate_value(&Expression::expect_value(s), None, &project)
            .unwrap()
    };
    let mut n = KernelContext::new();
    let known = eval("p(function(i: Item) { i })");
    let witness = eval("exists(x: Item) { q(x, function(i: Item) { i }) }");
    let different = eval("exists(x: Item) { q(x, function(i: Item) { x }) }");
    n.normalize_value(&known, true).unwrap();
    assert!(!n.has_synthetic_definition(&witness).unwrap());
    n.normalize_value(&witness, true).unwrap();
    let before = n.witness_counts();
    assert!(n.has_synthetic_definition(&witness).unwrap());
    assert!(!n.has_synthetic_definition(&different).unwrap());
    assert_eq!(n.witness_counts(), before);
}

#[test]
fn witness_conditions_preserve_the_captured_variable() {
    use crate::{expression::Expression, project::Project};

    let mut env = Environment::test();
    env.add("type Item: axiom\nlet p: (Item -> Item) -> Bool = axiom\nlet q: (Item, Item -> Item) -> Bool = axiom");
    let project = Project::new_mock();
    let eval = |s: &str| {
        env.bindings
            .evaluate_value(&Expression::expect_value(s), None, &project)
            .unwrap()
    };
    let mut n = KernelContext::new();
    let known = eval("forall(a: Item) { p(function(i: Item) { a }) }");
    let witness = eval("exists(x: Item) { q(x, function(i: Item) { x }) }");
    let different = eval("exists(x: Item) { q(x, function(i: Item) { i }) }");
    n.normalize_value(&known, true).unwrap();
    n.normalize_value(&witness, true).unwrap();
    let before = n.witness_counts();
    assert!(n.has_synthetic_definition(&witness).unwrap());
    assert!(!n.has_synthetic_definition(&different).unwrap());
    assert_eq!(n.witness_counts(), before);
}

#[test]
fn exact_witness_lookup_cannot_register_its_own_query() {
    let mut n = KernelContext::new();
    let ty = AcornType::Bool;
    let value = AcornValue::exists(vec![ty.clone()], AcornValue::Variable(0, ty.clone()));
    assert!(n.find_exact_synthetic_info(&value).unwrap().is_none());
    assert_eq!(n.witness_counts(), (0, 0));
    n.normalize_value(&value, true).unwrap();
    assert_eq!(
        n.find_exact_synthetic_info(&value).unwrap().unwrap().ids(),
        [0]
    );
    let other = AcornValue::exists(vec![ty.clone()], AcornValue::Variable(0, ty).negate());
    assert!(n.find_exact_synthetic_info(&other).unwrap().is_none());
    assert!(n
        .find_exact_synthetic_info(&AcornValue::Bool(true))
        .unwrap()
        .is_none());
    assert_eq!(n.witness_counts(), (1, 1));
}
use super::*;

fn evaluate_boolean(value: &AcornValue, variable: bool) -> bool {
    match value {
        AcornValue::Bool(value) => *value,
        value if value.as_name().is_some_and(|(_, name)| name == "p") => variable,
        AcornValue::Not(inner) => !evaluate_boolean(inner, variable),
        AcornValue::Binary(operator, left, right) => {
            let left = evaluate_boolean(left, variable);
            let right = evaluate_boolean(right, variable);
            match operator {
                BinaryOp::And => left && right,
                BinaryOp::Or => left || right,
                BinaryOp::Implies => !left || right,
                BinaryOp::Equals => left == right,
                BinaryOp::NotEquals => left != right,
            }
        }
        _ => panic!("unexpected truth-table expression: {}", value),
    }
}

fn assert_boolean_normalization(value: &AcornValue) {
    let mut normalizer = KernelContext::new();
    let normalized = normalizer.normalize(value, true);
    for assignment in [false, true] {
        let actual = match &normalized {
            Normalization::Clauses(clauses) => clauses
                .iter()
                .all(|clause| evaluate_boolean(&normalizer.quote_clause(clause), assignment)),
            Normalization::Error(error) => panic!("normalizing {}: {}", value, error),
        };
        assert_eq!(
            actual,
            evaluate_boolean(value, assignment),
            "normalizing {} must preserve its truth when p = {}",
            value,
            assignment,
        );
    }
}

#[test]
fn boolean_literal_comparisons_preserve_truth() {
    let variable = AcornValue::new_constant(
        crate::module::FIRST_NORMAL,
        "p".to_string(),
        vec![],
        AcornType::Bool,
    );
    let operands = [
        variable.clone(),
        variable.negate(),
        AcornValue::Bool(false),
        AcornValue::Bool(true),
    ];
    for operand in operands {
        for literal in [false, true] {
            for reverse in [false, true] {
                for operator in [BinaryOp::Equals, BinaryOp::NotEquals] {
                    let (left, right) = if reverse {
                        (AcornValue::Bool(literal), operand.clone())
                    } else {
                        (operand.clone(), AcornValue::Bool(literal))
                    };
                    let comparison = AcornValue::Binary(operator, Box::new(left), Box::new(right));
                    assert_boolean_normalization(&comparison);
                    assert_boolean_normalization(&AcornValue::Not(Box::new(comparison)));
                }
            }
        }
    }
}

#[test]
fn test_nat_normalization() {
    let mut env = Environment::new_test();
    let mut norm = KernelContext::new();
    env.add("type Nat: axiom");
    env.add("let zero: Nat = axiom");
    env.expect_type("zero", "Nat");
    env.add("let suc: Nat -> Nat = axiom");
    env.expect_type("suc", "Nat -> Nat");
    env.add("let one: Nat = suc(zero)");
    env.expect_type("one", "Nat");

    env.add("axiom suc_injective(x: Nat, y: Nat) { suc(x) = suc(y) implies x = y }");
    norm.check(&env, "suc_injective", &["suc(x0) != suc(x1) or x0 = x1"]);
    env.expect_type("suc_injective", "(Nat, Nat) -> Bool");

    env.add("axiom suc_neq_zero(x: Nat) { suc(x) != zero }");
    norm.check(&env, "suc_neq_zero", &["zero != suc(x0)"]);
    env.expect_type("suc_neq_zero", "Nat -> Bool");

    env.add(
            "axiom induction(f: Nat -> Bool) {\
            f(zero) and forall(k: Nat) { f(k) implies f(suc(k)) } implies forall(n: Nat) { f(n) } }",
        );

    norm.check(
        &env,
        "induction",
        &[
            "not x0(zero) or x0(s0(x0)) or x0(x1)",
            "not x0(suc(s0(x0))) or not x0(zero) or x0(x1)",
        ],
    );

    env.expect_type("induction", "(Nat -> Bool) -> Bool");

    env.add("define recursion(f: Nat -> Nat, a: Nat, n: Nat) -> Nat { axiom }");
    env.expect_type("recursion", "(Nat -> Nat, Nat, Nat) -> Nat");

    env.add("axiom recursion_base(f: Nat -> Nat, a: Nat) { recursion(f, a, zero) = a }");
    env.expect_type("recursion_base", "(Nat -> Nat, Nat) -> Bool");
    norm.check(&env, "recursion_base", &["recursion(x0, x1, zero) = x1"]);

    env.add(
        "axiom recursion_step(f: Nat -> Nat, a: Nat, n: Nat) {\
            recursion(f, a, suc(n)) = f(recursion(f, a, n)) }",
    );
    env.expect_type("recursion_step", "(Nat -> Nat, Nat, Nat) -> Bool");
    norm.check(
        &env,
        "recursion_step",
        &["recursion(x0, x1, suc(x2)) = x0(recursion(x0, x1, x2))"],
    );
}

#[test]
fn test_bool_formulas() {
    let mut env = Environment::new_test();
    let mut norm = KernelContext::new();
    env.add("theorem one(a: Bool) { a implies a or (a or a) }");
    norm.check(&env, "one", &["not x0 or x0"]);

    env.add("theorem two(a: Bool) { a implies a and (a and a) }");
    norm.check(
        &env,
        "two",
        &["not x0 or x0", "not x0 or x0", "not x0 or x0"],
    );
}

#[test]
fn test_tautology_elimination() {
    let mut env = Environment::new_test();
    let mut norm = KernelContext::new();
    env.add("type Nat: axiom");
    env.add("theorem one(n: Nat) { n = n }");
    norm.check(&env, "one", &[]);

    env.add("theorem two(n: Nat) { n = n or n != n }");
    norm.check(&env, "two", &[]);
}

#[test]
fn test_nested_skolemization() {
    let mut env = Environment::new_test();
    let mut norm = KernelContext::new();
    env.add("type Nat: axiom");
    env.add("theorem exists_eq(x: Nat) { exists(y: Nat) { x = y } }");
    norm.check(&env, "exists_eq", &["s0(x0) = x0"]);
}

#[test]
fn test_second_order_binding() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            let borf: (Nat, Nat, Nat) -> Bool = axiom
            define also_borf(a: Nat, b: Nat, c: Nat) -> Bool { borf(a, b, c) }
            let bb: Nat = axiom
            let cc: Nat = axiom
            define specific_borf(x: Nat) -> Bool { also_borf(x, bb, cc) }
            define always_true(f: Nat -> Bool) -> Bool { forall(n: Nat) { f(n) } }
            theorem goal { not always_true(specific_borf) }
        "#,
    );
    let mut norm = KernelContext::new();
    norm.check(&env, "goal", &["not always_true(specific_borf)"]);
}

#[test]
fn test_boolean_equality() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            let n0: Nat = axiom
            let n1: Nat = axiom
            let n2: Nat = axiom
            let n3: Nat = axiom
            theorem goal { (n0 = n1) = (n2 = n3) }
            "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "goal",
        &["n1 != n0 or n3 = n2", "n3 != n2 or n1 = n0"],
    );
}

#[test]
fn test_boolean_inequality() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            let n0: Nat = axiom
            let n1: Nat = axiom
            let n2: Nat = axiom
            let n3: Nat = axiom
            theorem goal { (n0 = n1) != (n2 = n3) }
            "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "goal",
        &["n3 != n2 or n1 != n0", "n3 = n2 or n1 = n0"],
    );
}

#[test]
fn test_functions_returning_lambdas() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            let addx: (Nat, Nat) -> Nat = axiom
            define adder(a: Nat) -> (Nat -> Nat) { function(b: Nat) { addx(a, b) } }
            theorem goal(a: Nat, b: Nat) { adder(a)(b) = adder(b)(a) }
            "#,
    );
    let mut norm = KernelContext::new();
    norm.check(&env, "goal", &["adder(x0, x1) = adder(x1, x0)"]);
}

#[test]
fn test_functional_equality() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            let zero: Nat = axiom
            define zerof(a: Nat) -> (Nat -> Nat) { function(b: Nat) { zero } }
            theorem goal(a: Nat, b: Nat) { zerof(a) = zerof(b) }
            "#,
    );
    let mut norm = KernelContext::new();
    norm.check(&env, "goal", &["zerof(x0, x1) = zerof(x2, x1)"]);
}

#[test]
fn shared_witness_order_survives_absent_and_repeated_occurrences() {
    let make = |id| Clause {
        literals: vec![Literal::new(
            true,
            Term::atom(
                crate::term::BOOL,
                Atom::Symbol(crate::atom::Symbol::Synthetic(id)),
            ),
            Term::new_true(),
        )],
    };
    let clauses = vec![make(7), make(2), make(7), make(3)];
    let generic = KernelContext::generalize_witnesses(&clauses, &[2, 7]).unwrap();
    assert!(generic[0].has_head(&Atom::Variable(1)));
    assert!(generic[1].has_head(&Atom::Variable(0)));
    assert_eq!(generic[2], generic[0]);
    assert_eq!(generic[3], clauses[3]);
    assert!(KernelContext::generalize_witnesses(&clauses, &[2, 2]).is_err());
}

#[test]
fn witness_cover_expands_each_group_once() {
    let mut n = KernelContext::new();
    let value = AcornValue::exists(
        vec![AcornType::Bool, AcornType::Bool],
        AcornValue::Variable(0, AcornType::Bool),
    );
    n.normalize(&value, true).expect_clauses();
    n.normalize(&value, true).expect_clauses();
    let records = n.find_covering_synthetic_info(&[3, 1, 2, 3]).unwrap();
    assert_eq!(
        records.iter().map(|r| r.ids()).collect::<Vec<_>>(),
        vec![&[2, 3][..], &[0, 1][..]]
    );
    assert!(n.find_covering_synthetic_info(&[1, 4]).is_err());
    assert_eq!(
        n.denormalize_synthetics(0).unwrap(),
        n.denormalize_synthetics(1).unwrap()
    );
    assert_ne!(
        n.denormalize_synthetics(0).unwrap(),
        n.denormalize_synthetics(2).unwrap()
    );
    assert!(n.denormalize_synthetics(4).is_err());
}

#[test]
fn registered_proof_examples_stay_local_to_the_copy() {
    let n = KernelContext::new();
    let mut rendering = n.clone();
    let unknown = AcornType::Arbitrary(crate::acorn_type::TypeParam::unconstrained("T"));
    let arbitrary = rendering.map.add_type(&unknown);
    for ty in [crate::term::EMPTY, ClosedType::MAX, arbitrary] {
        assert!(rendering.symbol_table().registered_example(ty).is_none());
    }
    let example = rendering.test_symbol("example", AcornType::Bool);
    assert_eq!(
        rendering
            .symbol_table()
            .registered_example(crate::term::BOOL),
        Some(example)
    );
    assert_eq!(rendering.witness_counts(), (0, 0));
    assert!(n
        .symbol_table()
        .registered_example(crate::term::BOOL)
        .is_none());
    assert_eq!(n.witness_counts(), (0, 0));
}
#[test]
fn proof_choices_do_not_capture_free_variables_of_the_same_type() {
    use crate::term::BOOL;
    let (n, examples) = KernelContext::test_constants(&[AcornType::Bool], true);
    let chosen = examples[0].clone();
    let free = Term::atom(BOOL, Atom::Variable(0));
    let clause = Clause::new(vec![Literal::equals(chosen, free)]);
    let value = n.quote_clause(&clause);
    value.validate().unwrap();
    assert!(matches!(value,AcornValue::ForAll(types,_) if types==vec![AcornType::Bool]));
}

#[test]
fn denormalize_type_checks_the_table_boundary() {
    let n = KernelContext::new();
    assert_eq!(
        n.denormalize_type(crate::term::BOOL).unwrap(),
        &AcornType::Bool
    );
    assert!(n.denormalize_type(ClosedType::MAX).is_err());
}

#[test]
fn witness_keys_distinguish_unused_types() {
    let bool_key = WitnessKey::new(&[], &[0], &[AcornType::Bool]).unwrap();
    assert_eq!(
        bool_key,
        WitnessKey::new(&[], &[3], &[AcornType::Bool]).unwrap()
    );
    let predicate = AcornType::functional(vec![AcornType::Bool], AcornType::Bool);
    assert_ne!(bool_key, WitnessKey::new(&[], &[0], &[predicate]).unwrap());
    assert!(WitnessKey::new(&[], &[0], &[]).is_err());
}

#[test]
fn test_normalizing_exists() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            let zero: Nat = axiom
            let one: Nat = axiom
            let addx: (Nat, Nat) -> Nat = axiom
            theorem goal { exists(x: Nat) { addx(x, zero) = one } }
            "#,
    );
    let mut norm = KernelContext::new();
    norm.check(&env, "goal", &["addx(s0, zero) = one"]);
    assert_eq!(norm.witness_counts(), (1, 1));
    norm.check(&env, "goal", &["addx(s1, zero) = one"]);
    assert_eq!(norm.witness_counts(), (1, 2));
    assert_eq!(norm.get_synthetic_info(1).unwrap().ids(), &[1]);
    assert!(norm.get_synthetic_info(2).is_none());
    assert!(norm.get_synthetic_type(2).is_none());
    assert_eq!(norm.get_synthetic_type(0), norm.get_synthetic_type(1));
    assert!(norm.get_synthetic_info(0).unwrap().clauses()[0].has_synthetic());
    assert!(!Arc::ptr_eq(
        &norm.premises.witness_ids[&0],
        &norm.premises.witness_ids[&1]
    ));
}

#[test]
fn test_denormalizing_disjunction() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            let zero: Nat = axiom
            let one: Nat = axiom
            let ltx: (Nat, Nat) -> Bool = axiom
            let addx: (Nat, Nat) -> Nat = axiom
            theorem foo(x0: Nat, x1: Nat) { addx(addx(x0, zero), x1) != zero or ltx(x1, zero) }
            "#,
    );
    let mut norm = KernelContext::new();
    norm.check(
        &env,
        "foo",
        &["addx(addx(x0, zero), x1) != zero or ltx(x1, zero)"],
    );
}

#[test]
fn witness_keys_keep_shared_slots_and_rename_only_clause_locals() {
    let key = |text: &str| {
        let clause = Clause {
            literals: text
                .split(" or ")
                .map(crate::literal::Literal::parse)
                .collect(),
        };
        WitnessKey::new(&[clause], &[0, 1], &[AcornType::Bool, AcornType::Bool]).unwrap()
    };
    let first = key("c1(x0, x1) or x1(s0(x0, x1))");
    assert_eq!(first, key("c1(x1, x0) or x0(s0(x1, x0))"));
    assert_ne!(first, key("c1(x0, x1) or x1(s1(x0, x1))"));
    assert_ne!(first, key("c1(x0, x1) or x1(s0(x1, x0))"));
}

#[test]
fn nested_arguments_expand_before_parameters_are_duplicated() {
    let b = AcornType::Bool;
    let v = |i| AcornValue::Variable(i, b.clone());
    let id = AcornValue::lambda(vec![b.clone()], v(1));
    let twice = AcornValue::lambda(vec![b.clone()], AcornValue::and(v(1), v(1)));
    let input = AcornValue::apply(id, vec![v(0)]);
    let output = AcornValue::apply(twice, vec![input]).expand_lambdas(1);
    assert_eq!(output, AcornValue::and(v(0), v(0)));
}

#[test]
fn witness_replay_distinguishes_closed_lifted_functions_from_captured_variables() {
    let mut env = Environment::test();
    env.add(
        r#"
        type Elem: axiom
        let f: (Elem, Elem) -> Elem = axiom
        let a: Elem = axiom
        let r: (Elem -> Elem, Elem) -> Bool = axiom
    "#,
    );
    let project = crate::project::Project::new_mock();
    let eval = |s| crate::checker::Checker::evaluate_source(s, &project, &env.bindings).unwrap();
    let mut n = KernelContext::new();
    let lifted = eval("forall(z: Elem) { r(function(i: Elem) { f(z, i) }, z) }");
    n.normalize_value(&lifted, true).unwrap();
    let premise = eval("exists(x: Elem) { r(function(i: Elem) { f(a, i) }, x) }");
    n.normalize_value(&premise, true).unwrap();
    let query =
        eval("exists(x: Elem) { r(function(z: Elem) { function(i: Elem) { f(z, i) } }(a), x) }");
    assert!(n.find_exact_synthetic_info(&query).unwrap().is_some());
    let changed = eval("exists(x: Elem) { r(function(i: Elem) { f(a, x) }, x) }");
    assert!(n.find_exact_synthetic_info(&changed).unwrap().is_none());
}

#[test]
fn universal_condition_preserves_the_quantified_variable_type() {
    // Test that if-then-else with a forall in the condition works correctly.
    // This exercises a code path where forall variables need their types tracked
    // in the context. The forall body is a conjunction so that it produces non-literal CNF.
    let mut env = Environment::test();
    env.add(
        r#"
        type Nat: axiom
        let zero: Nat = axiom
        let one: Nat = axiom
        let p: Nat -> Bool = axiom
        let q: Nat -> Bool = axiom

        theorem goal {
            if forall(n: Nat) { p(n) and q(n) } {
                zero
            } else {
                one
            } = zero
        }
        "#,
    );
    let mut norm = KernelContext::new();
    // Distribution gives (one = zero) or (p and q) directly.
    norm.check(
        &env,
        "goal",
        &["one = zero or p(x0)", "one = zero or q(x0)"],
    );
}

#[test]
fn witness_keys_sort_tied_literals_after_restoring_witness_slots() {
    let key = |s: &str| {
        WitnessKey::new(
            &[Clause::parse(s)],
            &[0, 1],
            &[AcornType::Bool, AcornType::Bool],
        )
        .unwrap()
    };
    assert_eq!(key("c0(s0) or c0(s1)"), key("c0(s1) or c0(s0)"));
    assert_ne!(key("c0(s0) or c1(s1)"), key("c0(s1) or c1(s0)"));
}

#[test]
fn false_as_data_round_trips_without_a_witness() {
    let f = AcornValue::constant(
        ModuleId(2),
        "f".into(),
        vec![],
        AcornType::functional(vec![AcornType::Bool], AcornType::Bool),
    );
    let v = AcornValue::apply(f, vec![AcornValue::Bool(false)]);
    let mut k = KernelContext::new();
    let cs = k.normalize_value(&v, true).unwrap();
    assert_eq!(cs.len(), 1);
    assert_eq!(k.witness_counts(), (0, 0));
    assert_eq!(k.quote_clause(&cs[0]), v);
    assert_eq!(k.proof_condition(&v).unwrap(), cs);
    assert_eq!(k.value_to_exact_term(&v).unwrap(), cs[0].literals[0].left);
    assert_eq!(k.value_to_exact_clause(&v).unwrap(), cs[0]);
}

#[test]
fn inline_one_ground_connective_and_recheck_both_branches() {
    let mut k = KernelContext::new();
    let a = AcornValue::constant(ModuleId(2), "a".into(), vec![], AcornType::Bool);
    let b = AcornValue::constant(ModuleId(2), "b".into(), vec![], AcornType::Bool);
    let f = AcornValue::constant(
        ModuleId(2),
        "f".into(),
        vec![],
        AcornType::functional(vec![AcornType::Bool], AcornType::Bool),
    );
    for v in [AcornValue::and(a.clone(), b.clone()), AcornValue::or(a, b)] {
        let applied = AcornValue::apply(f.clone(), vec![v]);
        let clauses = k.normalize_value(&applied, true).unwrap();
        assert_eq!(clauses.len(), 3);
        assert_eq!(k.witness_counts(), (0, 0));
        for clause in clauses {
            let value = k.quote_clause(&clause);
            assert_eq!(k.proof_condition(&value).unwrap(), vec![clause]);
        }
    }
}

#[test]
fn ground_disjunction_keeps_both_directions_of_shared_conjunctions() {
    let atom = |s: &str| AcornValue::constant(ModuleId(2), s.into(), vec![], AcornType::Bool);
    let ab = AcornValue::and(atom("a"), atom("b"));
    let cd = AcornValue::and(atom("c"), atom("d"));
    for (right, count) in [(atom("c"), 1), (cd, 2)] {
        let mut k = KernelContext::new();
        let value = AcornValue::or(ab.clone(), right);
        let rows = k.normalize_value(&value, true).unwrap();

        assert_eq!(rows.len(), 3 * count + 1);
        assert_eq!(rows.last().unwrap().literals.len(), 2);
        assert_eq!(rows.iter().filter(|c| c.literals.len() == 3).count(), count);

        // Reading a proof must never mint an abbreviation.
        let before = k.witness_counts();
        assert_eq!(k.proof_condition(&value).unwrap().len(), 2 * count);
        assert_eq!(k.witness_counts(), before);
    }
}

#[test]
fn signed_equality_in_a_disjunction_preserves_the_other_literal() {
    let atom = |s: &str| AcornValue::constant(ModuleId(2), s.into(), vec![], AcornType::Bool);
    for positive in [true, false] {
        let mut k = KernelContext::new();
        let eq = AcornValue::equals(atom("a"), atom("b"));
        let value = AcornValue::or(atom("guard"), if positive { eq } else { eq.negate() });
        let rows = k.normalize_value(&value, true).unwrap();
        assert_eq!(rows.len(), 1);
        let row = &rows[0].literals;
        assert_eq!(row.len(), 2);
        assert!(row
            .iter()
            .any(|l| !l.is_boolean() && l.positive == positive));
        assert!(row.iter().any(|l| l.is_boolean() && l.positive));
        assert_eq!(k.proof_condition(&value).unwrap(), rows);
        assert_eq!(k.witness_counts(), (0, 0));
    }
}

#[test]
fn conditional_in_a_disjunction_stays_inline_until_the_guard_is_split() {
    let atom = |s: &str| AcornValue::constant(ModuleId(2), s.into(), vec![], AcornType::Bool);
    let branch = AcornValue::IfThenElse(
        Box::new(atom("a")),
        Box::new(atom("b")),
        Box::new(atom("c")),
    );
    let value = AcornValue::or(branch, atom("d"));
    let mut k = KernelContext::new();
    let rows = k.normalize_value(&value, true).unwrap();
    assert_eq!(rows.len(), 2);
    assert!(rows.iter().all(|r| r.literals.len() == 3));
    assert_eq!(k.proof_condition(&value).unwrap(), rows);
    assert_eq!(k.witness_counts(), (0, 0));
}

#[test]
fn constant_guards_and_equal_arms_reduce_before_splitting() {
    let atom = |s: &str| AcornValue::constant(ModuleId(2), s.into(), vec![], AcornType::Bool);
    let a = atom("a");
    let b = atom("b");
    for (guard, x, y) in [
        (AcornValue::Bool(true), a.clone(), b.clone()),
        (AcornValue::Bool(false), b.clone(), a.clone()),
        (b, a.clone(), a.clone()),
    ] {
        let mut k = KernelContext::new();
        let branch = AcornValue::IfThenElse(Box::new(guard), Box::new(x), Box::new(y));
        for wrap in [false, true] {
            let apply = |v| {
                if wrap {
                    AcornValue::apply(
                        AcornValue::constant(
                            ModuleId(2),
                            "f".into(),
                            vec![],
                            AcornType::functional(vec![AcornType::Bool], AcornType::Bool),
                        ),
                        vec![v],
                    )
                } else {
                    v
                }
            };
            let value = apply(branch.clone());
            let rows = k.normalize_value(&value, true).unwrap();
            assert_eq!(rows, k.proof_condition(&apply(a.clone())).unwrap());
            assert_eq!(rows, k.proof_condition(&value).unwrap());
        }
    }
}

#[test]
fn a_constant_function_argument_is_not_a_first_order_atom() {
    let mut k = KernelContext::new();
    let b = AcornType::Bool;
    let f = AcornType::functional(vec![b.clone()], b.clone());
    let body = AcornValue::apply(
        AcornValue::Variable(0, f.clone()),
        vec![AcornValue::Variable(1, b.clone())],
    );
    let example = AcornValue::lambda(vec![b.clone()], AcornValue::Bool(true));
    let claim = AcornValue::apply(
        AcornValue::lambda(vec![f, b], body),
        vec![example.clone(), AcornValue::Bool(true)],
    );
    k.register_value(&claim, NewConstantType::Global).unwrap();
    assert!(k.value_to_exact_term(&example).is_err());
    let (premise, instance) = k.applied_premise(&claim).unwrap().unwrap();
    assert!(premise.has_any_variable());
    assert!(!instance.has_any_variable());
    assert_eq!(claim.clone().expand_lambdas(0), AcornValue::Bool(true));
    assert_eq!(k.witness_counts(), (0, 0));
}

#[test]
fn a_closed_equality_supplies_its_own_witness_in_either_order() {
    let x = AcornValue::Variable(0, AcornType::Bool);
    for (a, b) in [
        (x.clone(), AcornValue::Bool(true)),
        (AcornValue::Bool(true), x.clone()),
    ] {
        let value = AcornValue::exists(vec![AcornType::Bool], AcornValue::equals(a, b));
        let mut k = KernelContext::new();
        assert!(k.normalize_value(&value, true).unwrap().is_empty());
        assert!(k.proof_condition(&value).unwrap().is_empty());
        assert_eq!(k.witness_counts(), (0, 0));
    }
    let reflexive = AcornValue::exists(vec![AcornType::Bool], AcornValue::equals(x.clone(), x));
    assert!(KernelContext::new().proof_condition(&reflexive).is_err());
}

#[test]
fn unused_parameters_cannot_hide_an_incomplete_type_in_a_proof() {
    let k = KernelContext::new();
    for ty in [
        AcornType::Empty,
        AcornType::functional(vec![AcornType::Empty], AcornType::Bool),
    ] {
        let v = AcornValue::forall(vec![ty], AcornValue::Bool(true));
        assert!(k.value_to_exact_clause(&v).is_err());
        assert!(k.proof_condition(&v).is_err());
    }
}

#[test]
fn negated_exists_opens_a_universal_without_making_a_choice() {
    let mut k = KernelContext::new();
    let v = AcornValue::exists(
        vec![AcornType::Bool],
        AcornValue::Variable(0, AcornType::Bool),
    )
    .negate();
    let rows = k.normalize_value(&v, true).unwrap();
    assert_eq!(rows.len(), 1);
    assert!(rows[0].has_any_variable());
    assert!(!rows[0].literals[0].positive);
    assert_eq!(k.witness_counts(), (0, 0));
}

#[test]
fn a_negative_existential_keeps_its_outer_disjunct_and_fresh_inner_slot() {
    let mut k = KernelContext::new();
    let outer = AcornValue::Variable(0, AcornType::Bool);
    let inner = AcornValue::Variable(1, AcornType::Bool);
    let clause = AcornValue::forall(
        vec![AcornType::Bool],
        AcornValue::or(
            outer,
            AcornValue::exists(vec![AcornType::Bool], inner).negate(),
        ),
    );
    let rows = k.normalize_value(&clause, true).unwrap();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].literals.len(), 2);
    let a = &rows[0].literals[0];
    let b = &rows[0].literals[1];
    assert_ne!(a.positive, b.positive);
    assert_ne!(a.left, b.left);
    assert_eq!(k.witness_counts(), (0, 0));
    assert_eq!(k.proof_condition(&clause).unwrap(), rows);
}

#[test]
fn negating_a_universal_keeps_the_bound_counterexample_under_disjunction() {
    let outer = AcornValue::Variable(0, AcornType::Bool);
    let inner = AcornValue::Variable(1, AcornType::Bool);
    let all = AcornValue::forall(vec![AcornType::Bool], inner.clone());
    let expected = AcornValue::exists(vec![AcornType::Bool], inner.negate());
    assert_eq!(all.clone().pretty_negate(), expected);
    let lower = |branch| {
        KernelContext::new()
            .normalize_value(
                &AcornValue::forall(vec![AcornType::Bool], AcornValue::or(outer.clone(), branch)),
                true,
            )
            .unwrap()
    };
    let rows = lower(all.negate());
    assert_eq!(rows, lower(expected));
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].literals.len(), 2);
    assert!(rows[0]
        .literals
        .iter()
        .any(|l| !l.positive && l.left.has_synthetic()));
}

#[test]
fn a_closed_counterexample_to_disequality_needs_no_allocated_name() {
    use crate::acorn_value::BinaryOp;
    let mut k = KernelContext::new();
    let x = AcornValue::Variable(0, AcornType::Bool);
    let claim = |op| {
        AcornValue::forall(
            vec![AcornType::Bool],
            AcornValue::Binary(op, Box::new(x.clone()), Box::new(AcornValue::Bool(true))),
        )
        .negate()
    };
    let v = claim(BinaryOp::NotEquals);
    assert!(k.normalize_value(&v, true).unwrap().is_empty());
    assert!(k.proof_condition(&v).unwrap().is_empty());
    assert!(k.proof_condition(&claim(BinaryOp::Equals)).is_err());
    assert_eq!(k.witness_counts(), (0, 0));
}

#[test]
fn negated_conjunction_in_an_implication_keeps_three_alternatives() {
    let mut k = KernelContext::new();
    let x = |i| AcornValue::Variable(i, AcornType::Bool);
    let v = AcornValue::forall(
        vec![AcornType::Bool; 3],
        AcornValue::implies(AcornValue::and(x(0), x(1)), x(2)),
    );
    let rows = k.normalize_value(&v, true).unwrap();
    assert_eq!(rows.len(), 1);
    let literals = &rows[0].literals;
    assert_eq!(literals.len(), 3);
    assert_eq!(literals.iter().filter(|l| l.positive).count(), 1);
    assert_eq!(k.proof_condition(&v).unwrap(), rows);
}

#[test]
fn explicit_negations_flip_a_whole_comparison_once_per_layer() {
    let k = KernelContext::new();
    let x = |i| AcornValue::Variable(i, AcornType::Bool);
    let eq = AcornValue::equals(x(0), x(1));
    let read = |body| {
        k.value_to_exact_clause(&AcornValue::forall(vec![AcornType::Bool; 2], body))
            .unwrap()
    };
    let negative = AcornValue::Not(Box::new(eq.clone()));
    assert_eq!(read(negative.clone()), read(eq.clone().negate()));
    assert_eq!(read(AcornValue::Not(Box::new(negative))), read(eq));
}

#[test]
fn exact_signed_disjunction_preserves_positions_and_repetition() {
    let k = KernelContext::new();
    let x = |i| AcornValue::Variable(i, AcornType::Bool);
    let neg = |v| AcornValue::Not(Box::new(v));
    let read = |body| k.value_to_exact_clause(&AcornValue::forall(vec![AcornType::Bool; 2], body));
    let pair = AcornValue::and(x(1), x(0));
    let expected = AcornValue::or(neg(x(1)), neg(x(0)));
    assert_eq!(
        read(neg(pair.clone())).unwrap(),
        read(expected.clone()).unwrap()
    );
    let three = AcornValue::or(expected, neg(x(1)));
    assert_eq!(read(neg(neg(three.clone()))).unwrap(), read(three).unwrap());
    assert!(read(pair).is_err());
}

#[test]
fn a_false_existential_body_survives_an_unused_binder() {
    let mut k = KernelContext::new();
    let v = AcornValue::exists(vec![AcornType::Bool], AcornValue::Bool(false));
    assert_eq!(k.normalize_value(&v, true).unwrap(), [Clause::impossible()]);
    let x = AcornValue::Variable(0, AcornType::Bool);
    let law = AcornValue::forall(vec![AcornType::Bool], AcornValue::equals(x.clone(), x));
    assert!(k.normalize_value(&law, true).unwrap().is_empty());
    assert_eq!(k.proof_clauses(&law).unwrap()[0].len(), 1);
}

#[test]
fn a_closed_function_example_reuses_only_its_own_definition() {
    let mut k = KernelContext::new();
    let ty = AcornType::Bool;
    let f = AcornValue::lambda(vec![ty.clone()], AcornValue::Variable(0, ty.clone()));
    let provisional = k.declare_synthetic_atom(f.get_type()).unwrap();
    assert!(k.closed_lambda(provisional).is_none());
    let known = k.proof_example(f.clone()).unwrap();
    assert_eq!(k.proof_example(f.clone()).unwrap(), known);
    assert_ne!(
        known,
        k.proof_example(AcornValue::lambda(vec![ty], AcornValue::Bool(true)))
            .unwrap()
    );
    assert!(k.closed_lambda(provisional).is_none());
}

#[test]
fn lower_theorems_and_axioms_without_promoting_premises() {
    use crate::{proposition::Proposition, source::Source};
    let make = |source| {
        Proposition::new(AcornValue::Bool(false), source)
            .into_monomorphic()
            .ok()
            .unwrap()
    };
    let mut kernel = KernelContext::new();
    for axiom in [true, false] {
        let p = make(Source::theorem(
            axiom,
            ModuleId(2),
            Default::default(),
            0,
            None,
        ));
        assert_eq!(
            kernel.lower_theorem_to_clauses(&p).unwrap(),
            [Clause::impossible()]
        );
    }
    let p = make(Source::premise(ModuleId(2), Default::default(), 0));
    assert!(kernel.lower_theorem_to_clauses(&p).is_err());
}
