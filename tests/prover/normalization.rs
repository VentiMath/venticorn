// Modified for Venticorn.
use super::*;

#[test]
fn test_proving_with_boxed_bool() {
    let text = r#"
    structure BoxedBool {
        value: Bool
    }

    define boxed_and(a: BoxedBool, b: BoxedBool) -> BoxedBool {
        BoxedBool.new(a.value and b.value)
    }

    theorem goal(b: BoxedBool) {
        not b.value implies not boxed_and(b, b).value
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_anonymous_function_as_argument() {
    let text = r#"
    type Thing: axiom
    let u: Thing = axiom
    define foo(f: Thing -> Bool) -> Bool {
        true
    }
    theorem goal {
        foo(function(t: Thing) { t = u })
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn a_lambda_argument_keeps_its_outer_parameter() {
    verify_succeeds(
        r#"
        type Elem: axiom
        define apply(f: Elem -> Elem, a: Elem) -> Elem { f(a) }
        theorem goal(a: Elem, b: Elem) { apply(function(x: Elem) { a }, b) = a }
    "#,
    );
}

#[test]
fn test_anonymous_function_equality() {
    let text = r#"
    type Thing: axiom
    let u: Thing = axiom
    let f: (Thing -> Bool) -> Thing = axiom

    theorem goal {
        f(function(t: Thing) { t = u }) = f(function(t: Thing) { t = u })
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn different_lambda_bodies_stay_distinct() {
    verify_fails(
        r#"
        type Elem: axiom
        let a: Elem = axiom
        let b: Elem = axiom
        let f: (Elem -> Bool) -> Elem = axiom
        theorem goal { f(function(x: Elem) { x = a }) = f(function(x: Elem) { x = b }) }
    "#,
    );
}

#[test]
fn test_anonymous_const_false() {
    let text = r#"
    type Thing: axiom
    let u: Thing = axiom
    define not_apply_u(t: Thing -> Bool) -> Bool {
        not t(u)
    }

    theorem goal {
        not_apply_u(function(t: Thing) { false })
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_anonymous_const_true() {
    let text = r#"
    type Thing: axiom
    let u: Thing = axiom
    define not_apply_u(t: Thing -> Bool) -> Bool {
        not t(u)
    }

    theorem goal {
        not not_apply_u(function(t: Thing) { true })
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn generic_empty_set_with_a_constant_membership_function() {
    let text = r#"
    structure Set[T] {
        contains: T -> Bool
    }

    attributes Set[K] {
        let empty = Set[K].new(function(x: K) { false })
    }

    theorem goal[K] {
        exists(d: Set[K]) {
            d = Set[K].empty
        }
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_proving_with_anonymous_function() {
    let text = r#"
    type Nat: axiom
    let z: Nat = axiom
    let f1: (Nat -> Nat) -> Bool = axiom
    let f2: (Nat -> Nat) -> Bool = axiom
    let f3: (Nat -> Nat) -> Bool = axiom

    axiom a1 {
        not f1(function(x: Nat) { z })
    }

    axiom a2(h: Nat -> Nat) {
        f1(h) or f2(h) or f3(h)
    }

    axiom a3(h: Nat -> Nat) {
        f2(h) implies f3(h)
    }

    theorem goal {
        f3(function(x: Nat) { z })
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn direct_implication_preserves_anonymous_function_identity() {
    let text = r#"
    type Nat: axiom
    let z: Nat = axiom
    let f1: (Nat -> Nat) -> Bool = axiom
    let f2: (Nat -> Nat) -> Bool = axiom

    axiom a1 {
        f1(function(x: Nat) { z })
    }

    axiom a2(h: Nat -> Nat) {
        f1(h) implies f2(h)
    }

    theorem goal {
        f2(function(x: Nat) { z })
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn use_true_as_a_predicate_argument() {
    verify_succeeds(
        r#"
        let holds: Bool -> Bool = axiom
        axiom holds_true { holds(true) }
        theorem goal { holds(true) }
    "#,
    );
}

#[test]
fn prove_conjunction_inside_a_constructor_argument() {
    verify_succeeds(
        r#"
        structure BoxedBool {
            value: Bool
        }
        define boxed_and(a: BoxedBool, b: BoxedBool) -> BoxedBool {
            BoxedBool.new(a.value and b.value)
        }
        theorem boxed_and_true_true {
            boxed_and(BoxedBool.new(true), BoxedBool.new(true)) = BoxedBool.new(true)
        }
    "#,
    );
}

#[test]
fn verify_reflexivity_of_a_partially_applied_relation() {
    verify_succeeds(
        r#"
        define is_reflexive[T](f: (T, T) -> Bool) -> Bool {
            forall(t: T) { f(t, t) }
        }
        define lte_from[T](lt: (T, T) -> Bool, x: T, y: T) -> Bool {
            lt(x, y) or x = y
        }
        theorem lte_is_reflexive[T](lt: (T, T) -> Bool) {
            is_reflexive(lte_from(lt))
        } by {
            forall(x: T) {
                x = x
                lte_from(lt)(x, x)
            }
        }
    "#,
    );
}

#[test]
fn test_long_if_condition() {
    let text = r#"
    type Nat: axiom
    let f: Nat -> Bool = axiom

    define or_switch(a: Nat, b: Nat, c: Nat, d: Nat) -> Nat {
        if f(a) or f(b) {
            c
        } else {
            d
        }
    }

    theorem goal(a: Nat) {
        or_switch(a, a, a, a) = a
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn a_compound_guard_selects_the_correct_distinct_branch() {
    let source = r#"
        type Item: axiom
        let p: Bool = axiom
        let q: Bool = axiom
        let a: Item = axiom
        let b: Item = axiom
        let selected: Item = if p or q { a } else { b }
        theorem right_disjunct { q implies selected = a }
        theorem neither { not p and not q implies selected = b }
    "#;
    verify_succeeds(source);
}

#[test]
fn a_curried_signature_accepts_repeated_application() {
    verify_succeeds(
        r#"
        type Nat: axiom
        define foo(n: Nat, f: Nat -> Nat -> Nat) -> Nat {
            f(n)(n)
        }
        theorem goal(n: Nat, f: (Nat, Nat) -> Nat) { foo(n, f) = f(n, n) }
    "#,
    );
}

#[test]
fn test_nested_lambdas() {
    let text = r#"
    type Nat: axiom
    type ListNat: axiom
    let range: Nat -> ListNat = axiom
    let sum: ListNat -> Nat = axiom
    let map: (ListNat, Nat -> Nat) -> ListNat = axiom

    define double_sum_1(n: Nat, m: Nat, f: (Nat, Nat) -> Nat) -> Nat {
        sum(map(range(n), function(i: Nat) {
            sum(map(range(m), function(j: Nat) { f(i, j) }))
        }))
    }

    define double_sum_2(n: Nat, m: Nat, f: (Nat, Nat) -> Nat) -> Nat {
        sum(map(range(n), function(i: Nat) {
            sum(map(range(m), function(j: Nat) { f(i, j) }))
        }))
    }

    theorem goal(a: Nat, b: Nat, f: (Nat, Nat) -> Nat) {
        double_sum_1(a, b, f) = double_sum_2(a, b, f)
    }
    "#;
    verify_succeeds(text);
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", text);
    check_proof_and_certificate(&mut project, "main", "goal");
}

#[test]
fn test_nested_lambdas_at_a_concrete_use() {
    let text = r#"
    type Nat: axiom
    type ListNat: axiom
    let range: Nat -> ListNat = axiom
    let sum: ListNat -> Nat = axiom
    let map: (ListNat, Nat -> Nat) -> ListNat = axiom

    define double_sum(n: Nat, m: Nat, f: (Nat, Nat) -> Nat) -> Nat {
        sum(map(range(n), function(i: Nat) {
            sum(map(range(m), function(j: Nat) { f(i, j) }))
        }))
    }

    theorem goal(a: Nat, b: Nat, f: (Nat, Nat) -> Nat) {
        double_sum(a, b, f) = sum(map(range(a), function(i: Nat) {
            sum(map(range(b), function(j: Nat) { f(i, j) }))
        }))
    }
    "#;
    verify_succeeds(text);
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", text);
    check_proof_and_certificate(&mut project, "main", "goal");
}

#[test]
fn different_closure_bodies_do_not_share_an_assumption() {
    let source = r#"
        type Nat: axiom
        let foo: (Nat -> Nat) -> Bool = axiom
        let bar: (Nat, Nat) -> Nat = axiom
        axiom ax(x: Nat) { foo(function(y: Nat) { bar(y,x) }) }
        theorem goal(a: Nat) { foo(function(b: Nat) { bar(a,b) }) }
    "#;
    assert_eq!(prove_text(source, "goal"), Outcome::Exhausted);
}

#[test]
fn test_proof_with_unifying_closures() {
    let text = r#"
    type Nat: axiom
    type ListNat: axiom
    let range: Nat -> ListNat = axiom
    let sum: ListNat -> Nat = axiom
    let map: (ListNat, Nat -> Nat) -> ListNat = axiom
    let foo: ListNat -> Bool = axiom

    axiom double_sum(n: Nat, m: Nat, f: (Nat, Nat) -> Nat) {
        foo(map(range(n), function(i: Nat) {
            sum(map(range(m), f(i)))
        }))
    }

    theorem goal(a: Nat, b: Nat, f: (Nat, Nat) -> Nat) {
        foo(map(range(a), function(i: Nat) {
            sum(map(range(b), f(i)))
        }))
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn specialize_a_single_captured_argument() {
    let text = r#"
    type Nat: axiom
    let foo: (Nat -> Nat) -> Bool = axiom
    let bar: (Nat, Nat) -> Nat = axiom

    axiom ax(x: Nat) {
        foo(function(y: Nat) {
            bar(y, x)
        })
    }

    theorem goal(x: Nat) {
        foo(function(y: Nat) {
            bar(y, x)
        })
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn apply_a_closure_lemma_explicitly() {
    let text = r#"
    type Nat: axiom
    let foo: (Nat -> Nat) -> Bool = axiom
    let bar: (Nat, Nat) -> Nat = axiom

    axiom ax(a: Nat) {
        foo(function(b: Nat) {
            bar(b, a)
        })
    }

    theorem goal(a: Nat) {
        foo(function(b: Nat) {
            bar(b, a)
        })
    } by {
        ax(a)
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_nested_ifs() {
    let text = r#"
    type Nat: axiom
    let f: Nat -> Bool = axiom

    define foo(a: Nat, b: Nat, c: Nat, d: Nat, e: Nat) -> Nat {
        if f(a) {
            b
        } else {
            if f(c) {
                d
            } else {
                e
            }
        }
    }

    theorem goal(a: Nat) {
        foo(a, a, a, a, a) = a
    }

    "#;
    verify_succeeds(text);
    let definitions = text.split_once("theorem goal").unwrap().0;
    let split = r#"
    theorem split(a: Nat) {
        foo(a, a, a, a, a) = a
    } by {
        if f(a) {
            foo(a, a, a, a, a) = a
        } else {
            foo(a, a, a, a, a) = a
        }
    }
    "#;
    verify_succeeds(&format!("{definitions}{split}"));
}

#[test]
fn derive_all_three_conjuncts_from_a_shared_premise() {
    let text = r#"
    type Color: axiom
    let a: Color = axiom
    let b: Color = axiom
    let c: Color = axiom
    let d: Color = axiom
    let e: Color = axiom

    let f: (Color, Color) -> Bool = axiom

    axiom a1(x: Color) {
        f(a, x) implies f(b, x)
    }

    axiom a2(x: Color) {
        f(a, x) implies f(c, x)
    }

    axiom a3(x: Color) {
        f(a, x) implies f(d, x)
    }

    theorem goal {
        f(a, e) implies (f(b, e) and f(c, e) and f(d, e))
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn replay_composition_returning_a_function() {
    verify_succeeds(
        r#"
    type Nat: axiom
    let one: Nat = axiom

    let mul: Nat -> (Nat -> Nat) = axiom

    let from_nat: Nat -> Nat = axiom

    define compose[T, U, V](f: U -> V, g: T -> U) -> T -> V {
        function(x: T) {
            f(g(x))
        }
    }

    theorem goal {
        compose[Nat, Nat, Nat -> Nat](mul, from_nat)(one) = mul(from_nat(one))
    }
    "#,
    );
}

#[test]
fn keep_declaration_order_when_a_witness_uses_the_second_slot_first() {
    verify_succeeds(
        r#"
    structure Container[T] {
        member: T -> Bool
    }

    define all_contain[K, I](f: I -> Container[K], x: K) -> Bool {
        forall(i: I) {
            f(i).member(x)
        }
    }

    type Nat: axiom
    type Item: axiom

    axiom all_contain_witness[K, I](f: I -> Container[K], x: K) {
        not all_contain[K, I](f, x) implies exists(i: I) { not f(i).member(x) }
    }

    let f: Nat -> Container[Item] = axiom
    let x: Item = axiom

    theorem goal {
        not all_contain[Item, Nat](f, x) implies exists(n: Nat) { not f(n).member(x) }
    }
    "#,
    );
}

#[test]
fn conditional_witness_cannot_inhabit_an_empty_structure() {
    let text = r#"

    inductive Option[T] {
        some(T)
        none
    }

    structure Foo[T] {
        item: T
    }

    let bar[T]: T -> Bool = axiom
    let baz[T]: Foo[T] -> Bool = axiom

    // This axiom doesn't mean much, for example it's trivially true if bar is always false.
    // The bug is that normalizing it can accidentally introduce a Foo[T] inhabitant.
    axiom ax1[T] {
        exists(t: T) {
            bar(t)
        } implies exists(f: Foo[T]) {
            baz(f)
        }
    }

    // This should not be provable. It is not true that a Foo[T] exists for all T.
    theorem goal[T] {
        exists(f: Foo[T]) {
            true
        }
    }
    "#;
    verify_fails(text);
}

#[test]
fn a_conditional_existential_does_not_provide_an_unconditional_witness() {
    let text = r#"
    structure Foo[T] {
        item: T
    }

    let bar[T]: T -> Bool = axiom
    let baz[T]: Foo[T] -> Bool = axiom

    axiom ax1[T] {
        exists(t: T) {
            bar(t)
        } implies exists(f: Foo[T]) {
            baz(f)
        }
    }

    theorem goal[T] {
        exists(f: Foo[T]) {
            true
        }
    }
    "#;
    verify_fails(text);
}

#[test]
fn combine_forall_citations_inside_a_conditional() {
    verify_succeeds(
        r#"
        type Foo: axiom

        axiom fwd(f: Foo -> Foo, g: Foo -> Foo, p: Foo -> Bool) {
            forall(t: Foo) { p(f(t)) } and forall(t: Foo) { p(g(t)) }
            implies
            forall(t: Foo) { p(f(g(t))) }
        }

        theorem combined(f: Foo -> Foo, g: Foo -> Foo, p: Foo -> Bool) {
            forall(t: Foo) { p(f(t)) }
            and forall(t: Foo) { p(g(t)) }
            implies
            (
                forall(t: Foo) { p(f(g(t))) }
                and
                forall(t: Foo) { p(g(f(t))) }
            )
        } by {
            if forall(t: Foo) { p(f(t)) }
               and forall(t: Foo) { p(g(t)) } {
                fwd(f, g, p)
                fwd(g, f, p)
            }
        }
        "#,
    );
}

#[test]
fn combine_forall_citations_in_the_theorem_scope() {
    verify_succeeds(
        r#"
        type Foo: axiom

        axiom fwd(f: Foo -> Foo, g: Foo -> Foo, p: Foo -> Bool) {
            forall(t: Foo) { p(f(t)) } and forall(t: Foo) { p(g(t)) }
            implies
            forall(t: Foo) { p(f(g(t))) }
        }

        theorem combined(f: Foo -> Foo, g: Foo -> Foo, p: Foo -> Bool) {
            forall(t: Foo) { p(f(t)) }
            and forall(t: Foo) { p(g(t)) }
            implies
            (
                forall(t: Foo) { p(f(g(t))) }
                and
                forall(t: Foo) { p(g(f(t))) }
            )
        } by {
            fwd(f, g, p)
            fwd(g, f, p)
        }
        "#,
    );
}

#[test]
fn compose_quantified_citations_from_named_axioms() {
    verify_succeeds(
        r#"
        type Foo: axiom

        axiom fwd(f: Foo -> Foo, g: Foo -> Foo, p: Foo -> Bool) {
            forall(t: Foo) { p(f(t)) } and forall(t: Foo) { p(g(t)) }
            implies
            forall(t: Foo) { p(f(g(t))) }
        }

        let f: Foo -> Foo = axiom
        let g: Foo -> Foo = axiom
        let p: Foo -> Bool = axiom

        axiom a1(t: Foo) {
            p(f(t))
        }

        axiom a2(t: Foo) {
            p(g(t))
        }

        theorem combined {
            forall(t: Foo) { p(f(g(t))) }
            and
            forall(t: Foo) { p(g(f(t))) }
        } by {
            fwd(f, g, p)
            fwd(g, f, p)
        }
        "#,
    );
}

#[test]
fn conjoin_two_universal_conclusions_from_one_boolean() {
    verify_succeeds(
        r#"
        type Foo: axiom

        let b: Bool = axiom
        let p: Foo -> Bool = axiom
        let q: Foo -> Bool = axiom

        axiom a1 {
            b implies forall(t: Foo) { p(t) }
        }

        axiom a2 {
            b implies forall(t: Foo) { q(t) }
        }

        theorem combined {
            b implies
            forall(t: Foo) { p(t) }
            and
            forall(t: Foo) { q(t) }
        }
        "#,
    );
}

#[test]
fn compose_explicit_inverses() {
    verify_succeeds(
        r#"
        define compose[X, Y, Z](f: Y -> Z, g: X -> Y) -> X -> Z {
            function(x: X) {
                f(g(x))
            }
        }

        define are_two_sided_inverses[X, Y](f: X -> Y, g: Y -> X) -> Bool {
            forall(y: Y) { f(g(y)) = y } and forall(x: X) { g(f(x)) = x }
        }

        theorem fwd[X, Y, Z](f: X -> Y, g: Y -> Z, invf: Y -> X, invg: Z -> Y) {
            are_two_sided_inverses(f, invf)
            and are_two_sided_inverses(g, invg)
            implies
            forall(z: Z) { compose(g, f)(compose(invf, invg)(z)) = z }
        } by {
            forall(z: Z) {
                compose(g, f)(compose(invf, invg)(z)) = g(f(invf(invg(z))))
                f(invf(invg(z))) = invg(z)
                g(invg(z)) = z
            }
        }

        theorem bwd[X, Y, Z](f: X -> Y, g: Y -> Z, invf: Y -> X, invg: Z -> Y) {
            are_two_sided_inverses(f, invf)
            and are_two_sided_inverses(g, invg)
            implies
            forall(x: X) { compose(invf, invg)(compose(g, f)(x)) = x }
        } by {
            forall(x: X) {
                compose(invf, invg)(compose(g, f)(x)) = invf(invg(g(f(x))))
                invg(g(f(x))) = f(x)
                invf(f(x)) = x
            }
        }

        theorem combined[X, Y, Z](f: X -> Y, g: Y -> Z, invf: Y -> X, invg: Z -> Y) {
            are_two_sided_inverses(f, invf)
            and are_two_sided_inverses(g, invg)
            implies
            are_two_sided_inverses(compose(g, f), compose(invf, invg))
        } by {
            fwd(f, g, invf, invg)
            bwd(f, g, invf, invg)
        }
        "#,
    );
}

#[test]
fn combine_conditional_inverse_equations() {
    verify_succeeds(
        r#"
        define compose[X, Y, Z](f: Y -> Z, g: X -> Y) -> X -> Z {
            function(x: X) {
                f(g(x))
            }
        }

        define are_two_sided_inverses[X, Y](f: X -> Y, g: Y -> X) -> Bool {
            forall(y: Y) { f(g(y)) = y } and forall(x: X) { g(f(x)) = x }
        }

        let b: Bool = axiom

        axiom fwd[X, Y, Z](f: X -> Y, g: Y -> Z, invf: Y -> X, invg: Z -> Y) {
            b implies forall(z: Z) { compose(g, f)(compose(invf, invg)(z)) = z }
        }

        axiom bwd[X, Y, Z](f: X -> Y, g: Y -> Z, invf: Y -> X, invg: Z -> Y) {
            b implies forall(x: X) { compose(invf, invg)(compose(g, f)(x)) = x }
        }

        theorem combined[X, Y, Z](f: X -> Y, g: Y -> Z, invf: Y -> X, invg: Z -> Y) {
            b implies
            are_two_sided_inverses(compose(g, f), compose(invf, invg))
        } by {
            fwd(f, g, invf, invg)
            bwd(f, g, invf, invg)
        }
        "#,
    );
}

#[test]
fn reject_specialization_to_bound_variable() {
    let text = r#"
    type Elem: axiom

    define app_equal(f: Elem -> Elem, a: Elem, b: Elem) -> Bool {
        f(a) = f(b)
    }

    define is_constant(f: Elem -> Elem) -> Bool {
        forall(a: Elem, b: Elem) {
            app_equal(f, a, b)
        }
    }

    theorem const_fn_is_const(c: Elem) {
        is_constant(function(x: Elem) { c })
    }

    theorem should_fail {
        is_constant(function(x: Elem) { x })
    }
    "#;

    verify_fails(text);
}

#[test]
fn reject_specialization_to_term_containing_bound_variable() {
    let text = r#"
    type Elem: axiom

    define app_equal(f: Elem -> Elem, a: Elem, b: Elem) -> Bool {
        f(a) = f(b)
    }

    define is_constant(f: Elem -> Elem) -> Bool {
        forall(a: Elem, b: Elem) {
            app_equal(f, a, b)
        }
    }

    theorem const_fn_is_const(c: Elem) {
        is_constant(function(x: Elem) { c })
    }

    let g: Elem -> Elem = axiom

    theorem should_fail {
        is_constant(function(x: Elem) { g(x) })
    }
    "#;

    verify_fails(text);
}
