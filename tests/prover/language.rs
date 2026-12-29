// Modified for Venticorn.
use super::*;

#[test]
fn legacy_implication_and_keyword_produce_the_same_goal() {
    for connective in ["->", "implies"] {
        let source = format!("theorem goal(a: Bool) {{ a {connective} a }}");
        assert_eq!(prove_text(&source, "goal"), Outcome::Success);
    }
}

#[test]
fn test_proof_inside_theorem_block() {
    let text = r#"
            type Thing: axiom
            let t: Thing = axiom
            theorem reflexivity(x: Thing) {
                x = x
            } by {
                reflexivity(t)
            }
            "#;

    expect_proof(text, "reflexivity(t)", &[]);
}

#[test]
fn test_proof_inside_forall_block() {
    let text = r#"
            type Thing: axiom
            let t: Thing = axiom
            let foo: Thing -> Bool = axiom
            axiom foo_t { foo(t) }
            forall(x: Thing) {
                x = t implies foo(x)
            }
            "#;

    expect_proof(text, "x = t implies foo(x)", &[]);
}

#[test]
fn test_proof_inside_if_block() {
    let text = r#"
            type Thing: axiom
            forall(x: Thing, y: Thing) {
                if x = y {
                    x = y
                }
            }
            "#;
    expect_proof(text, "x = y", &[]);
}

#[test]
fn test_structure_new_equation() {
    let text = r#"
            structure Pair {
                first: Bool
                second: Bool
            }
            theorem goal(p: Pair) { p = Pair.new(Pair.first(p), Pair.second(p)) }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_structure_first_member_equation() {
    let text = r#"
            structure Pair {
                first: Bool
                second: Bool
            }
            theorem goal(a: Bool, b: Bool) { Pair.first(Pair.new(a, b)) = a }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_structure_second_member_equation() {
    let text = r#"
            structure Pair {
                first: Bool
                second: Bool
            }
            theorem goal(a: Bool, b: Bool) { Pair.second(Pair.new(a, b)) = b }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_inductive_no_confusion_property() {
    let text = r#"
            inductive Nat {
                zero
                suc(Nat)
            }
            theorem goal(a: Nat) { Nat.suc(a) != Nat.zero }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_inductive_canonical_form_principle() {
    let text = r#"
            inductive Nat {
                zero
                suc(Nat)
            }
            theorem goal(a: Nat) { a = Nat.zero or exists(b: Nat) { a = Nat.suc(b) } }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_inductive_constructors_injective() {
    let text = r#"
            inductive Nat {
                zero
                suc(Nat)
            }
            theorem goal(a: Nat, b: Nat) { Nat.suc(a) = Nat.suc(b) implies a = b }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_prover_gets_structural_induction() {
    let text = r#"
            inductive Nat {
                zero
                suc(Nat)
            }
            let f: Nat -> Bool = axiom
            axiom base {
                f(Nat.zero)
            }
            axiom step(k: Nat) {
                f(k) implies f(k.suc)
            }
            theorem goal(n: Nat) {
                f(n)
            }
        "#;
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", text);
    check_proof_and_certificate(&mut project, "main", "goal");
}

#[test]
fn test_proving_parametric_theorem() {
    let text = r#"
            theorem goal<T>(a: T, b: T, c: T) {
                a = b and b = c implies a = c
            } by {
                if (a = b and b = c) {
                    a = c
                }
            }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_proving_parametric_theorem_no_block() {
    let text = r#"
            theorem goal<T>(a: T, b: T, c: T) { a = b and b = c implies a = c }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_citing_parametric_theorem() {
    verify_succeeds(
        r#"
            type Nat: axiom
            let zero: Nat = axiom
            theorem foo<T>(a: T) { a = a }
            theorem goal { foo(zero) }
        "#,
    );
}

#[test]
fn test_applying_parametric_function() {
    let text = r#"
            type Nat: axiom
            define foo<T>(a: T) -> Bool { (a = a) }
            let zero: Nat = axiom
            theorem goal { foo(zero) }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_parametric_definition_and_theorem() {
    let text = r#"
            define foo<T>(a: T) -> Bool { axiom }
            axiom foo_true<T>(a: T) { foo(a) }
            type Nat: axiom
            let zero: Nat = axiom
            theorem goal { foo(zero) }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_parameter_name_can_change() {
    let text = r#"
            define foo<T>(a: T) -> Bool { axiom }
            axiom foo_true<U>(a: U) { foo(a) }
            type Nat: axiom
            let zero: Nat = axiom
            theorem goal { foo(zero) }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_using_imported_axiom() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/bar.ac",
        r#"
            type Bar: axiom
            let bar: Bar = axiom
            let morph: Bar -> Bar = axiom
            axiom meq(b: Bar) { morph(b) = morph(bar) }
        "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
            import bar
            theorem goal(a: bar.Bar, b: bar.Bar) { bar.morph(a) = bar.morph(b) }
        "#,
    );
    let (outcome, _) = prove_with_concrete(&mut p, "main", "goal");
    assert_eq!(outcome, Outcome::Success);
}

#[test]
fn test_proof_using_else() {
    let text = r#"
        let a: Bool = axiom
        let b: Bool = axiom
        let c: Bool = axiom
        if a {
            b
        } else {
            c
        }
        theorem goal { not a implies c }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_using_else_when_missing_if_block() {
    let text = r#"
        let a: Bool = axiom
        let b: Bool = axiom
        if a {
        } else {
            b
        }
        theorem goal { not a implies b }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_nested_if_else() {
    let text = r#"
        let a: Bool = axiom
        let b: Bool = axiom
        let c: Bool = axiom
        if a {
            if b {
                c
            } else {
                c
            }
        }
        theorem goal { a implies c }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_verify_function_satisfy() {
    let text = r#"
        type Nat: axiom
        let zero: Nat = axiom
        let one: Nat = axiom
        axiom zero_neq_one { zero != one }
        let flip(a: Nat) -> b: Nat satisfy {
            a != b
        }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_verify_if_else_theorem() {
    let text = r#"
        type Nat: axiom
        let f: Nat -> Bool = axiom
        let g: Nat -> Bool = axiom
        let h: Nat -> Bool = axiom
        axiom fgh(a: Nat) {
            if f(a) {
                g(a)
            } else {
                h(a)
            }
        }
        theorem goal(a: Nat) {
            g(a) or h(a)
        }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_verify_function_satisfy_with_if_else() {
    let text = r#"
        type Nat: axiom
        let suc: Nat -> Nat = axiom
        let zero: Nat = axiom
        axiom base(a: Nat) {
            a = zero or exists(b: Nat) { a = suc(b) }
        }
        let pred(a: Nat) -> b: Nat satisfy {
            if a = zero {
                b = zero
            } else {
                suc(b) = a
            }
        } by {
            if a != zero {
                exists(b: Nat) { a = suc(b) }
            }
        }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_prove_with_match_in_define() {
    let text = r#"
            inductive Foo {
                bar
                baz
            }
            define foo(f: Foo) -> Bool {
                match f {
                    Foo.bar { true }
                    Foo.baz { true }
                }
            }
            theorem goal(f: Foo) { foo(f) }
        "#;
    assert_eq!(
        verify(text).expect("normalization failed"),
        Outcome::Success
    );
}
#[test]
fn test_prove_with_match_in_let() {
    verify_succeeds(
        r#"
            inductive Foo {
                bar
                baz
            }
            let foo: Bool = match Foo.bar {
                Foo.bar { true }
                Foo.baz { false }
            }
            theorem goal { foo }
        "#,
    );
}

#[test]
fn test_prove_easy_constraint() {
    let text = r#"
        structure Foo {
            first: Bool
            second: Bool
        } constraint {
            first = second
        }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_prove_impossible_constraint() {
    let text = r#"
        structure Foo {
            first: Bool
            second: Bool
            third: Bool
        } constraint {
            first != second and first != third and second != third
        }
        "#;
    verify_fails(text);
}
#[test]
fn test_prove_constraint_equation_with_distinct_witnesses() {
    let text = r#"
        let left: Bool = axiom
        let right: Bool = axiom
        axiom { left != right }
        structure Foo {
            first: Bool
            second: Bool
        } constraint {
            first != second
        }
        theorem goal(f: Foo) {
            f.first != f.second
        }
        "#;
    verify_succeeds(text);
}
#[test]
fn test_boolean_inequality_nonemptiness_without_witnesses_is_not_yet_proved() {
    verify_fails("structure Foo {\n first: Bool\n second: Bool\n} constraint { first != second }");
}

#[test]
fn test_prove_disjunctive_constraint_equation() {
    verify_succeeds("structure Foo {\n first: Bool\n second: Bool\n} constraint { first or second }\ntheorem goal(f: Foo) { f.first or f.second }");
}
#[test]
fn test_prove_constrained_member_equation() {
    let text = r#"
        type Foo: axiom
        let foo: Foo = axiom
        let foof: Foo -> Bool = axiom
        axiom {
            foof(foo)
        }

        structure Bar {
            f: Foo
        } constraint {
            foof(f)
        }
        theorem goal(f: Foo) {
            foof(f) implies Bar.new(f).f = f
        }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_prove_member_equation_requires_constraint() {
    // This shouldn't work, because f may fail the constraint, so projecting Bar.new(f) need not recover f.
    let text = r#"
        type Foo: axiom
        let foo: Foo = axiom
        let foof: Foo -> Bool = axiom
        axiom {
            foof(foo)
        }

        structure Bar {
            f: Foo
        } constraint {
            foof(f)
        }
        theorem goal(f: Foo) {
            Bar.new(f).f = f
        }
        "#;
    verify_fails(text);
}
#[test]
fn test_boolean_equality_from_both_implications() {
    verify_succeeds(
        r#"
            let a: Bool = axiom
            let b: Bool = axiom
            axiom { a implies b }
            axiom { b implies a }
            theorem { a = b }
        "#,
    );
}

#[test]
fn test_one_implication_does_not_establish_boolean_equality() {
    verify_fails(
        r#"
            let a: Bool = axiom
            let b: Bool = axiom
            axiom { a implies b }
            theorem { a = b }
        "#,
    );
}

#[test]
fn documentation_cannot_supply_or_remove_a_proof_premise() {
    let true_claim = "/// Documentation\ntheorem goal(p: Bool) { p implies p }";
    assert_eq!(prove_text(true_claim, "goal"), Outcome::Success);
    let false_claim = "/// axiom assume_all(p: Bool) { p }\ntheorem goal(p: Bool) { p }";
    assert_eq!(prove_text(false_claim, "goal"), Outcome::Exhausted);
}

#[test]
fn a_pattern_cannot_assume_its_own_existence() {
    verify_fails("define constant(b: Bool) -> Bool { false }\nlet constant(x) = true");
}

#[test]
fn test_proving_with_destructuring() {
    let text = r#"
    inductive Nat {
        zero
        suc(Nat)
    }

    let one = Nat.suc(Nat.zero)
    let two = Nat.suc(one)
    let Nat.suc(one_again) = two

    theorem goal {
        one_again = one
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn destructuring_with_a_proof() {
    verify_succeeds("define id(b: Bool) -> Bool { b }\nlet id(a) = true by {\n id(true) = true\n}\ntheorem goal { a }");
}

#[test]
fn test_proving_can_fail_with_destructuring() {
    let text = r#"
    inductive Nat {
        zero
        suc(Nat)
    }

    let Nat.suc(negative_one) = Nat.zero
    "#;
    verify_fails(text);
}

#[test]
fn instance_proof_is_available_only_to_later_goals() {
    let setup = r#"
    typeclass F: Foo {
        property: Bool
    }

    typeclass B: Bar extends Foo {
        vacuous_condition(b: B) {
            b = b
        }
    }

    type MyType: axiom

    let b: Bool = axiom

    instance MyType: Foo {
        let property: Bool = b
    }

    axiom ax[B: Bar] {
        B.property
    }
    "#;
    let instance = "instance MyType: Bar";
    let goal = "theorem goal { MyType.property }";
    verify_succeeds(&format!("{setup}\n{instance}\n{goal}"));
    verify_fails(&format!("{setup}\n{goal}\n{instance}"));
}

#[test]
fn instantiate_both_sides_of_a_function_equality_at_the_same_argument() {
    verify_succeeds(
        r#"
    type Item: axiom
    let f: Item -> Item = axiom
    let g: Item -> Item = axiom
    axiom functions_agree { f = g }
    theorem applied(x: Item) { f(x) = g(x) }
    "#,
    );
}

#[test]
fn different_arguments_cannot_instantiate_a_common_equality() {
    verify_fails(
        r#"
    type Item: axiom
    let f: Item -> Item = axiom
    let g: Item -> Item = axiom
    axiom functions_agree { f = g }
    theorem different(x: Item, y: Item) { f(x) = g(y) }
    "#,
    );
}

#[test]
fn a_reexported_law_does_not_require_the_class_name_in_scope() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/monoid.ac",
        r#"
    typeclass M: Monoid {
        zero: M
        add: (M, M) -> M
    }

    theorem monoid_thm[T: Monoid](f: T -> T, x: T) {
        (forall(y: T) { f(y) = y }) implies f(x) = x
    }
    "#,
    );
    p.mock(
        "/mock/ring.ac",
        r#"
    from monoid import Monoid

    typeclass R: Ring extends Monoid {
        one: R
        mul: (R, R) -> R
    }
    "#,
    );
    p.mock(
        "/mock/wrapper.ac",
        r#"
    from monoid import monoid_thm
    "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
    from ring import Ring
    from wrapper import monoid_thm

    theorem goal[R: Ring](f: R -> R, x: R) {
        (forall(y: R) { f(y) = y }) implies f(x) = x
    } by {
        monoid_thm(f, x)
    }
    "#,
    );

    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert!(env.bindings.get_typeclass_for_name("Monoid").is_none());
    let node = env.iter_goals().next().unwrap();
    let name = node.goal().unwrap().name.clone();
    check_proof_and_certificate(&mut p, "main", &name);
}

#[test]
fn mapping_to_an_identity_keeps_source_and_target_classes_distinct() {
    verify_succeeds(
        r#"
    typeclass M: Monoid {
        1: M
        mul: (M, M) -> M

        mul_one_left(a: M) {
            M.mul(M.1, a) = a
        }

        mul_one_right(a: M) {
            M.mul(a, M.1) = a
        }
    }

    define is_hom[G: Monoid, H: Monoid](f: G -> H) -> Bool {
        forall(a: G, b: G) {
            f(G.mul(a, b)) = H.mul(f(a), f(b))
        }
    }

    let trivial_hom[G: Monoid, H: Monoid]: G -> H = function(a: G) { H.1 }

    theorem trivial_hom_is_hom[G: Monoid, H: Monoid](a: G, b: G) {
        is_hom[G, H](trivial_hom[G, H])
    }
    "#,
    );
}

#[test]
fn an_induction_capture_is_a_value_not_a_type_application() {
    verify_succeeds(
        r#"
    inductive MyList[T] {
        nil
        cons(T, MyList[T])
    }

    define contains[T](list: MyList[T], item: T) -> Bool {
        match list {
            MyList.nil[T] { false }
            MyList.cons(head, tail) { head = item or contains(tail, item) }
        }
    }

    define dedup[T](list: MyList[T]) -> MyList[T] {
        match list {
            MyList.nil[T] { MyList.nil[T] }
            MyList.cons(head, tail) {
                if contains(tail, head) {
                    dedup(tail)
                } else {
                    MyList.cons(head, dedup(tail))
                }
            }
        }
    }

    theorem test[T](list: MyList[T], item: T) {
        contains(dedup(list), item) = contains(list, item)
    } by {
        define p(l: MyList[T], x: T) -> Bool {
            contains(dedup(l), x) = contains(l, x)
        }

        forall(head: T, tail: MyList[T]) {
            if p(tail, item) {
                if contains(tail, head) {
                    contains(tail, item) implies contains(MyList.cons(head, tail), item)
                    contains(MyList.cons(head, tail), item) = contains(tail, item)
                } else {
                    contains(MyList.cons(head, tail), item) implies contains(MyList.cons(head, dedup(tail)), item)
                    contains(MyList.cons(head, tail), item) = contains(MyList.cons(head, dedup(tail)), item)
                    p(MyList.cons(head, tail), item)
                }
                p(MyList.cons(head, tail), item)
            }
        }

        MyList.induction(function(l: MyList[T]) {
            p(l, item)
        })
    }
    "#,
    );
}

#[test]
fn reconstruct_a_filter_induction_with_a_captured_predicate() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
    inductive MyList[T] {
        nil
        cons(T, MyList[T])
    }

    define contains[T](list: MyList[T], item: T) -> Bool {
        match list {
            MyList.nil[T] { false }
            MyList.cons(head, tail) { head = item or contains(tail, item) }
        }
    }

    define filter[T](list: MyList[T], f: T -> Bool) -> MyList[T] {
        match list {
            MyList.nil[T] { MyList.nil[T] }
            MyList.cons(head, tail) {
                if f(head) {
                    MyList.cons(head, filter(tail, f))
                } else {
                    filter(tail, f)
                }
            }
        }
    }

    theorem test[T](list: MyList[T], f: T -> Bool, item: T) {
        contains(filter(list, f), item) implies (contains(list, item) and f(item))
    } by {
        define p(l: MyList[T], x: T) -> Bool {
            contains(filter(l, f), x) implies (contains(l, x) and f(x))
        }

        forall(head: T, tail: MyList[T]) {
            if p(tail, item) {
                if contains(filter(MyList.cons(head, tail), f), item) {
                    if contains(filter(tail, f), item) {
                    } else {
                        f(head)
                        head = item
                        f(item) and contains(MyList.cons(head, tail), item)
                    }
                }
                p(MyList.cons(head, tail), item)
            }
        }

        MyList.induction(function(l: MyList[T]) {
            p(l, item)
        })
    }
    "#,
    );
    check_proof_and_certificate(&mut p, "main", "p(MyList.cons(head, tail), item)");
}

#[test]
fn conditional_function_field_keeps_its_enclosing_parameter() {
    verify_succeeds(
        r#"
    inductive Nat {
        zero
        suc(Nat)
    }

    structure Wrapper[T] {
        func: T -> Nat
    }

    attributes Wrapper[T] {
        define modify(self, item: T) -> Wrapper[T] {
            Wrapper.new(function(x: T) {
                if x = item {
                    self.func(x).suc
                } else {
                    self.func(x)
                }
            })
        }
    }

    theorem goal[T](w: Wrapper[T], item: T) {
        w.modify(item) = w.modify(item)
    }
    "#,
    );
}

#[test]
fn specialize_the_hidden_type_between_two_boolean_endpoints() {
    verify_succeeds(
        r#"
    let foo: Bool = axiom
    let baz: Bool = axiom

    define bar[T](x: T) -> Bool {
        axiom
    }

    axiom foo_imp_bar[T](x: T) {
        foo implies bar[T](x)
    }

    axiom bar_imp_baz[T](x: T) {
        bar[T](x) implies baz
    }

    theorem goal {
        foo implies baz
    }
    "#,
    );
}

#[test]
fn infer_a_generic_value_from_either_side_of_comparison() {
    verify_succeeds(
        r#"
    let point[T]: T = axiom
    theorem goal {
        point = point[Bool] and not (point != point[Bool]) and point[Bool] = point
    }
    "#,
    );
}

#[test]
fn replay_a_witness_under_the_original_class_bound() {
    verify_succeeds(
        r#"
    typeclass T: Grp {
        1: T
    }
    define has_finite_order[T: Grp](x: T) -> Bool { axiom }
    let is_torsion_free[T: Grp] = forall(x: T) { not has_finite_order(x) or x = T.1 }
    theorem goal[G: Grp] {
        not is_torsion_free[G] implies exists(y: G) { has_finite_order(y) and y != G.1 }
    }
    "#,
    );
}

#[test]
fn keep_distinct_parameters_in_explicit_predicate_calls() {
    verify_succeeds(
        r#"
    typeclass T: Grp {
        1: T
    }
    define has_finite_order[T: Grp](x: T) -> Bool { axiom }
    let is_torsion_free[T: Grp] = forall(x: T) { not has_finite_order(x) or x = T.1 }
    theorem goal[G: Grp, H: Grp](x: G, y: H) {
        is_torsion_free[G] and is_torsion_free[H] and has_finite_order[G](x) and has_finite_order[H](y)
        implies x = G.1 and y = H.1
    }
    "#,
    );
}

#[test]
fn specialize_a_hidden_parameter_at_a_visible_class_instance() {
    let source = r#"
    type Nat: axiom

    typeclass N: Neg {
        neg: N -> N
    }

    let nat_neg: Nat -> Nat = axiom

    instance Nat: Neg {
        let neg: Nat -> Nat = nat_neg
    }

    let foo: Bool = axiom
    let baz: Bool = axiom

    define bar[T: Neg](x: T) -> Bool {
        axiom
    }

    axiom foo_imp_bar[T: Neg](x: T) {
        foo implies bar[T](x)
    }

    axiom bar_imp_baz[T: Neg](x: T) {
        bar[T](x) implies baz
    }

    theorem goal {
        foo implies baz
    }
    "#;
    verify_fails(source);
    verify_succeeds(&source.replace("type Nat: axiom", "type Nat: axiom\nlet point: Nat = axiom"));
}

#[test]
fn a_hidden_parameter_cannot_assume_a_missing_instance() {
    verify_fails(
        r#"
    type Nat: axiom

    typeclass N: Neg {
        neg: N -> N
    }

    let nat_neg: Nat -> Nat = axiom

    let foo: Bool = axiom
    let baz: Bool = axiom

    define bar[T: Neg](x: T) -> Bool {
        axiom
    }

    axiom foo_imp_bar[T: Neg](x: T) {
        foo implies bar[T](x)
    }

    axiom bar_imp_baz[T: Neg](x: T) {
        bar[T](x) implies baz
    }

    theorem goal {
        foo implies baz
    }
    "#,
    );
}

#[test]
fn share_an_arbitrary_witness_across_successive_implications() {
    let source = r#"
    type Thing: axiom
    let f: Thing -> Bool = axiom
    let g: Thing -> Bool = axiom
    let done: Bool = axiom
    axiom start(x: Thing) { f(x) }
    axiom next(x: Thing) { f(x) implies g(x) }
    axiom finish(x: Thing) { g(x) implies done }
    theorem goal { done }
    "#;
    verify_fails(source);
    verify_succeeds(&source.replace(
        "type Thing: axiom",
        "type Thing: axiom\nlet point: Thing = axiom",
    ));
}

#[test]
fn strip_an_independent_suffix_from_two_applications_of_one_function() {
    verify_succeeds(
        r#"
    type Item: axiom
    let a: Item = axiom
    let b: Item = axiom
    let f: (Item, Item) -> Item = axiom
    axiom agree(x: Item) { f(a, x) = f(b, x) }
    theorem goal { f(a) = f(b) }
    "#,
    );
}

#[test]
fn recover_a_function_field_without_manufacturing_an_argument() {
    verify_succeeds(
        r#"
    type Elem: axiom

    structure Wrapper {
        value: Elem -> Elem
    }

    let a: Wrapper = axiom
    let b: Wrapper = axiom

    axiom values_equal {
        a.value = b.value
    }

    theorem goal {
        a = b
    }
    "#,
    );
}

#[test]
fn test_prover_typical_induction_pattern() {
    // This is how you'd typically expect induction proofs to be written.
    let text = r#"
    inductive Nat {
        zero
        suc(Nat)
    }
    let f: Nat -> Bool = axiom
    let g: Nat -> Bool = axiom
    axiom base {
        f(Nat.zero)
    }
    axiom step_first_half(k: Nat) {
        f(k) implies g(k)
    }
    axiom step_second_half(k: Nat) {
        g(k) implies f(k.suc)
    }
    theorem goal(n: Nat) {
        f(n)
    } by {
        forall(k: Nat) {
            if f(k) {
                f(k.suc)
            }
        }
    }
    "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}
