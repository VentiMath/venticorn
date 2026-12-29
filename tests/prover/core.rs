// Modified for Venticorn.
use super::*;

#[test]
fn test_specialization() {
    let text = r#"
            axiom f_all(x: Thing) { f(x) }
            theorem goal { f(t) }
            "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Success);
}

#[test]
fn test_backward_specialization_fails() {
    let text = r#"
            axiom f_one { f(t) }
            theorem goal(x: Thing) { f(x) }
            "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Exhausted);
}

#[test]
fn test_axiomatic_values_distinct() {
    let text = "theorem goal { t = t2 }";
    assert_eq!(prove_thing(text, "goal"), Outcome::Exhausted);
}

#[test]
fn test_finds_example() {
    let text = r#"
            axiom f_one { f(t) }
            theorem goal { exists(x: Thing) { f(x) } }
            "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Success);
}

#[test]
fn test_finds_negative_example() {
    let text = r#"
            axiom not_f(x: Thing) { not f(x) }
            theorem goal { not f(t) }
            "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Success);
}

#[test]
fn test_extends_equality() {
    let text = r#"
            axiom t_eq_t2 { t = t2 }
            theorem goal { f(t) = f(t2)  }
            "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Success);
}

#[test]
fn test_composition() {
    let text = r#"
            axiom g_id(x: Thing) { g(x, x) = x }
            axiom f_t { f(t) }
            theorem goal { f(g(t, t)) }
            "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Success);
}

// #[test]
// fn test_composition_can_fail() {
//     let text = r#"
//         axiom f_t: f(t)
//         axiom g_id(x: Thing): g(x, x) = x
//         theorem goal { f(g(t, t2)) }
//         "#;
//     assert_eq!(prove_thing(text, "goal"), Outcome::Exhausted);
// }

#[test]
fn test_negative_rewriting() {
    let text = r#"
            axiom not_f_t { not f(t) }
            axiom g_id(x: Thing) { g(x, x) = x }
            theorem goal { not f(g(t, t)) }
            "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Success);
}

#[test]
fn test_extends_ne() {
    let text = r#"
            axiom f_t_ne_f_t2 { f(t) != f(t2) }
            theorem goal { t != t2 }
            "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Success);
}

#[test]
fn test_equality_resolution() {
    let text = r#"
            axiom foo(x: Thing) { x != t or f(t) }
            theorem goal { f(t) }
            "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Success);
}

#[test]
fn test_equality_factoring() {
    let text = r#"
            axiom foo(x: Thing, y: Thing) { x = t or y = t }
            theorem goal(x: Thing) { x = t2 }
            "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Success);
}

#[test]
fn test_existence_of_nonequality() {
    // After normalization, this is the same problem as the equality
    // factoring test above. So if one of them works and one doesn't,
    // it's likely to be a prioritization dependency problem.
    let text = r#"
            axiom foo { exists(x: Thing) { x != t2 } }
            theorem goal { exists(x: Thing) { x != t } }
            "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Success);
}

#[test]
fn test_prover_avoids_loops() {
    let text = r#"
            axiom trivial(x: Thing) { not f(h(x)) or f(h(x)) }
            axiom arbitrary(x: Thing) { f(h(x)) or f(x) }
            theorem goal { f(t) }
            "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Exhausted);
}

#[test]
fn test_synthesis_avoids_loops() {
    let text = r#"
            axiom foo(x: Thing -> Bool) { x(t) or f(h(t)) }
            theorem goal { f(t2) }
            "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Exhausted);
}

#[test]
fn test_higher_order_unification() {
    let text = r#"
            axiom foo(x: Thing -> Bool) { x(t) }
            theorem goal { f(t) }
            "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Success);
}

#[test]
fn test_extracting_narrow_proof() {
    let text = r#"
            let b: Bool = axiom
            let f1: Bool -> Bool = axiom
            let f2: Bool -> Bool = axiom
            let f3: Bool -> Bool = axiom
            let f4: Bool -> Bool = axiom
            axiom a1 { f1(b) }
            axiom a12(x: Bool) { f1(x) implies f2(x) }
            axiom a23(x: Bool) { f2(x) implies f3(x) }
            axiom a34(x: Bool) { f3(x) implies f4(x) }
            theorem goal(x: Bool) { f4(b) }
        "#;
    expect_proof(text, "goal", &["f2(b)", "f3(b)"]);
}

#[test]
fn test_rewriting_confluence_indirectly() {
    // The facts given by "axiom recursion_base" and "define add" are
    // each rewrite rules.
    // To prove add_zero_right, the naive way applies one backward and one
    // forward rewrite.
    // We need to be able to handle this somehow.
    let text = r#"
            type Nat: axiom
            let zero: Nat = axiom
            let suc: Nat -> Nat = axiom
            define recursion(f: Nat -> Nat, a: Nat, n: Nat) -> Nat { axiom }
            axiom recursion_base(f: Nat -> Nat, a: Nat) { recursion(f, a, zero) = a }
            define add(a: Nat, b: Nat) -> Nat { recursion(suc, a, b) }
            theorem add_zero_right(a: Nat) { add(a, zero) = a }
        "#;

    let expected = &[&[][..], &["recursion(suc, a, zero) = a"][..]];
    expect_proof_in(text, "add_zero_right", expected);
}

#[test]
fn test_second_literal_matches_goal() {
    let text = r#"
            axiom axiom1 { f(g(t, t)) or f(t2) }
            axiom axiom2 { not f(g(t, t)) or f(t2) }
            theorem goal { f(t2) }
        "#;
    assert_eq!(prove_thing(text, "goal"), Outcome::Success);
}

#[test]
fn test_closure_proof() {
    let text = r#"
            type Nat: axiom
            let addx: (Nat, Nat) -> Nat = axiom
            define adder(a: Nat) -> (Nat -> Nat) { function(b: Nat) { addx(a, b) } }
            theorem goal(a: Nat, b: Nat) { addx(a, b) = adder(a)(b) }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn predicate_definition_with_conjoined_disequality_is_irreflexive() {
    let text = r#"
            type Nat: axiom
            let addx: (Nat, Nat) -> Nat = axiom
            define ltex(a: Nat, b: Nat) -> Bool { exists(c: Nat) { addx(a, c) = b } }
            define ltx(a: Nat, b: Nat) -> Bool { ltex(a, b) and a != b }
            theorem goal(a: Nat) { not ltx(a, a) }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_using_conditional_existence_theorem() {
    let text = r#"
            type Nat: axiom
            let zero: Nat = axiom
            let one: Nat = axiom
            let suc: Nat -> Nat = axiom
            axiom zero_or_suc(a: Nat) { a = zero or exists(b: Nat) { a = suc(b) } }
            axiom one_neq_zero { one != zero }
            theorem goal { exists(x: Nat) { one = suc(x) } }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_instance_of_conditional_existence_theorem() {
    let text = r#"
            type Nat: axiom
            let zero: Nat = axiom
            let suc: Nat -> Nat = axiom
            let y: Nat = axiom
            axiom zero_or_suc(a: Nat) { a = zero or exists(b: Nat) { a = suc(b) } }
            theorem goal { y = zero or exists(b: Nat) { y = suc(b) } }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_another_instance_of_conditional_existence_theorem() {
    let text = r#"
            type Nat: axiom
            let zero: Nat = axiom
            let suc: Nat -> Nat = axiom
            let y: Nat = axiom
            axiom zero_or_suc(a: Nat) { a = zero or exists(b: Nat) { a = suc(b) } }
            axiom y_not_zero { y != zero }
            theorem goal { y = zero or exists(b: Nat) { y = suc(b) } }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_finding_inconsistency() {
    let text = r#"
            type Nat: axiom
            let zero: Nat = axiom
            let foo: Nat -> Bool = axiom
            let bar: Nat -> Bool = axiom
            axiom foo_true { foo(zero) }
            axiom foo_false { not foo(zero) }
            theorem goal { bar(zero) }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Inconsistent);
}

#[test]
fn test_using_true_and_false_in_a_proof() {
    let text = r#"
        theorem goal(b: Bool) { b = true or b = false }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_finding_mildly_nontrivial_inconsistency() {
    let text = r#"
            axiom bad { true = false }
            let b: Bool = axiom
            theorem goal { b }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Inconsistent);
}

#[test]
fn test_proving_explicit_false_okay() {
    verify_succeeds(
        r#"
            let b: Bool = axiom
            if b != b {
                false
            }
        "#,
    );
}

#[test]
fn test_subsequent_explicit_false_ok() {
    verify_succeeds(
        r#"
            let b: Bool = axiom
            if b != b {
                b or not b
                false
            }
        "#,
    );
}

#[test]
fn test_explicit_false_mandatory() {
    let text = r#"
            let b: Bool = axiom
            let c: Bool = axiom
            if b != b {
                c
            }
        "#;
    assert_eq!(
        verify(text).expect("normalization failed"),
        Outcome::Inconsistent
    );
}

#[test]
fn test_verify_if_else_function() {
    verify_succeeds(
        r#"
            type Nat: axiom
            let zero: Nat = axiom
            let one: Nat = axiom
            define sign(a: Nat) -> Nat {
                if a = zero {
                    zero
                } else {
                    one
                }
            }
            theorem goal(a: Nat) {
                sign(a) = zero or sign(a) = one
            }
        "#,
    );
}

#[test]
fn test_verify_complicated_theorem_application() {
    verify_succeeds(
        r#"
            type Nat: axiom
            let a: Nat = axiom
            let b: Nat = axiom
            let c: Nat = axiom
            let f: (Nat, Nat) -> Bool = axiom
            axiom trans(x: Nat, y: Nat, z: Nat) {
                f(x, y) and f(y, z) implies f(x, z)
            }
            axiom fab { f(a, b) }
            axiom fbc { f(b, c) }
            theorem goal {
                f(a, c)
            }
            "#,
    );
}

#[test]
fn test_verify_existence_theorem() {
    verify_succeeds(
        r#"
            type Nat: axiom
            let a: Nat = axiom
            let f: Nat -> Bool = axiom
            let g: (Nat, Nat) -> Bool = axiom
            axiom foo(x: Nat) {
                f(x) implies exists(y: Nat) { g(x, y) and g(y, x) }
            }
            theorem goal {
                f(a) implies exists(y: Nat) { g(a, y) and g(y, a) }
            }
            "#,
    );
}

#[test]
fn test_rewrite_consistency() {
    // In practice this caught an inconsistency that came from bad rewrite logic.
    verify_succeeds(
        r#"
            type Nat: axiom
            let zero: Nat = axiom
            let suc: Nat -> Nat = axiom
            let addx: (Nat, Nat) -> Nat = axiom
            let mulx: (Nat, Nat) -> Nat = axiom
            axiom add_suc(a: Nat, b: Nat) { addx(suc(a), b) = suc(addx(a, b)) }
            axiom suc_ne(a: Nat) { suc(a) != a }
            axiom mul_suc(a: Nat, b: Nat) { addx(a, mulx(a, b)) = mulx(a, suc(b)) }
            theorem goal(a: Nat) { suc(a) != a }
        "#,
    );
}

#[test]
fn identity_lambda_as_an_argument() {
    verify_succeeds(
        r#"
            type Nat: axiom
            let zero: Nat = axiom
            define apply(f: Nat -> Nat, a: Nat) -> Nat { f(a) }
            theorem goal { apply(function(x: Nat) { x }, zero) = zero }
        "#,
    );
}

#[test]
fn test_functional_equality_definition() {
    verify_succeeds(
        r#"
            type Nat: axiom
            let f: Nat -> Nat = axiom
            let g: Nat -> Nat = axiom
            theorem goal { forall(x: Nat) { f(x) = g(x) } implies f = g }
        "#,
    );
}

// Functional definition and substitution regressions are active in source_provenance_test.
// Keep this separate extensionality example for its own follow-up coverage.
// #[test]
// fn test_functional_equality_implication() {
//     prove_all_succeeds(
//         r#"
//         type Nat: axiom
//         let f: Nat -> Nat = axiom
//         let g: Nat -> Nat = axiom
//         let p: (Nat -> Nat) -> Nat = axiom
//         theorem goal { forall(x: Nat) { f(x) = g(x) } -> p(f) = p(g) }
//         "#,
//     );
// }

#[test]
fn test_proving_with_partial_application() {
    verify_succeeds(
        r#"
            type Nat: axiom
            let zero: Nat = axiom
            let addx: (Nat, Nat) -> Nat = axiom
            theorem goal(f: Nat -> Nat) { f = addx(zero) implies f(zero) = addx(zero, zero) }
        "#,
    );
}

#[test]
fn test_backward_nonbranching_reasoning() {
    verify_succeeds(
        r#"
            type Nat: axiom
            let suc: Nat -> Nat = axiom
            axiom suc_injective(x: Nat, y: Nat) { suc(x) = suc(y) implies x = y }
            let n: Nat = axiom
            axiom hyp { suc(n) != n }
            theorem goal { suc(suc(n)) != suc(n) }
        "#,
    )
}

#[test]
fn test_basic_unification() {
    verify_succeeds(
        r#"
            type Nat: axiom
            let zero: Nat = axiom
            let f: (Nat, Nat) -> Bool = axiom
            axiom f_zero_right(x: Nat) { f(x, zero) }
            theorem goal { exists(x: Nat) { f(zero, x) } }
        "#,
    );
}

#[test]
fn test_indirect_proof_collapses() {
    let text = r#"
            let a: Bool = axiom
            let b: Bool = axiom
            axiom bimpa { b implies a }
            axiom bimpna { b implies not a }
            theorem goal { not b }
        "#;
    expect_proof(text, "goal", &[]);
}

#[test]
fn test_proof_generation_with_forall_goal() {
    let text = r#"
            type Nat: axiom
            let f: Nat -> Bool = axiom
            let g: Nat -> Bool = axiom
            let h: Nat -> Bool = axiom
            axiom fimpg { forall(x: Nat) { f(x) implies g(x) } }
            axiom gimph { forall(x: Nat) { g(x) implies h(x) } }
            theorem goal { forall(x: Nat) { f(x) implies h(x) } }
        "#;
    expect_proof(text, "goal", &[]);
}

#[test]
fn test_proof_generation_with_intermediate_skolem() {
    let text = r#"
        type Nat: axiom
        let b: Bool = axiom
        let f: Nat -> Bool = axiom
        let g: Nat -> Bool = axiom
        axiom forg(x: Nat) { f(x) or g(x) }
        axiom fgimpb { forall(x: Nat) { f(x) or g(x) } implies b }
        theorem goal { b }
        "#;
    expect_proof(text, "goal", &[]);
}

#[test]
fn test_assuming_lhs_of_implication() {
    verify_succeeds(
        r#"
            let a: Bool = axiom
            let b: Bool = axiom
            let c: Bool = axiom
            axiom aimpb { a implies b }
            axiom bimpc { b implies c }
            theorem goal { a implies c } by {
                b
            }
        "#,
    );
}

#[test]
fn test_templated_proof() {
    let text = r#"
            type Thing: axiom
            let t1: Thing = axiom
            let t2: Thing = axiom
            let t3: Thing = axiom

            define foo<T>(x: T) -> Bool { axiom }

            axiom a12 { foo(t1) implies foo(t2) }
            axiom a23 { foo(t2) implies foo(t3) }
            theorem goal { foo(t1) implies foo(t3) }
            "#;

    expect_proof(text, "goal", &[]);
}

#[test]
fn test_proof_condensing_induction() {
    let text = r#"
        type Nat: axiom
        let zero: Nat = axiom
        let suc: Nat -> Nat = axiom
        axiom induction(f: Nat -> Bool) {
            f(zero) and forall(k: Nat) { f(k) implies f(suc(k)) } implies forall(n: Nat) { f(n) }
        }
        let foo: Nat -> Bool = axiom
        theorem goal { foo(zero) and forall(k: Nat) { foo(k) implies foo(suc(k)) } implies forall(n: Nat) { foo(n) } }
        "#;
    expect_proof(text, "goal", &[]);
}

#[test]
fn test_proof_condensing_false() {
    let text = r#"
        let a: Bool = axiom
        axiom a_true { a }
        if not a {
            false
        }
        "#;
    expect_proof(text, "false", &[]);
}

#[test]
fn test_proof_condensing_combining_two_theorems() {
    let text = r#"
        type Nat: axiom
        let a: Nat = axiom
        let f: Nat -> Bool = axiom
        let g: Nat -> Bool = axiom
        axiom fimpg(x: Nat) { f(x) implies g(x) }
        axiom fa { f(a) }
        theorem goal { g(a) }
        "#;
    expect_proof(text, "goal", &[]);
}

#[test]
fn test_proof_indirect_from_goal() {
    let text = r#"
            type Nat: axiom
            let f: Nat -> Bool = axiom
            let g: Nat -> Bool = axiom
            let h: Nat -> Bool = axiom
            axiom fimpg(x: Nat) { f(x) implies g(x) }
            axiom gimph(x: Nat) { g(x) implies h(x) }
            axiom fimpnh(x: Nat) { f(x) implies not h(x) }
            theorem goal(x: Nat) { not f(x) }
        "#;

    let expected = &[
        &["if f(x) {", "\tg(x)", "\tfalse", "}"][..],
        &["if f(x) {", "\tnot h(x)", "\tfalse", "}"][..],
    ];
    expect_proof_in(text, "goal", expected);
}

#[test]
fn test_no_verify_boolean_soup() {
    // A counterexample is a=true, b=false, c=true. A busy search may time out.
    let text = r#"
        theorem goal(a: Bool, b: Bool, c: Bool) {
            a = b or a = not c
        }
        "#;
    let outcome = verify(text).expect("boolean search failed internally");
    assert!(
        matches!(outcome, Outcome::Exhausted | Outcome::Timeout),
        "unexpected outcome: {outcome}"
    );
}

#[test]
fn test_resolution_trap() {
    // This is a trap for the resolution algorithm, because repeated resolution
    // against the negated goal will give longer and longer formulas.
    let text = r#"
        type Nat: axiom
        let f: Nat -> Nat = axiom
        let g: Nat -> Bool = axiom
        let a: Nat = axiom
        axiom ga { g(a) }
        theorem goal {
            not forall(x: Nat) { g(x) implies g(f(x)) }
        }
        "#;
    verify_fails(text);
}

#[test]
fn test_verify_or_contraction() {
    let text = r#"
        type Nat: axiom
        let a: Nat = axiom
        let f: Nat -> Bool = axiom
        let g: Nat -> Bool = axiom
        let h: Nat -> Bool = axiom
        define some(x: Nat) -> Bool { f(x) or g(x) or h(x) }
        axiom somea { f(a) or g(a) or h(a) }
        theorem goal { some(a) }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_verify_fimp_expansion() {
    let text = r#"
        type Nat: axiom
        let a: Nat = axiom
        let f: Nat -> Bool = axiom
        let g: Nat -> Bool = axiom
        let h: Nat -> Bool = axiom
        define fimp(x: Nat) -> Bool { f(x) implies (g(x) and h(x)) }
        axiom fimpa { fimp(a) }
        theorem goal { f(a) implies (g(a) and h(a)) }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_verify_fimp_contraction() {
    let text = r#"
        type Nat: axiom
        let a: Nat = axiom
        let f: Nat -> Bool = axiom
        let g: Nat -> Bool = axiom
        let h: Nat -> Bool = axiom
        define fimp(x: Nat) -> Bool { f(x) implies (g(x) and h(x)) }
        axiom fimpa { f(a) implies (g(a) and h(a)) }
        theorem goal { fimp(a) }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_definition_trap() {
    // This will infinite loop if you allow free resolutions against definition.
    let text = r#"
        type Nat: axiom
        let z: Nat = axiom
        let f: Nat -> Bool = axiom
        let suc: Nat -> Nat = axiom
        define decr(x: Nat) -> Bool { f(x) and not f(suc(x))}
        axiom fz { f(z) }
        theorem goal { exists(x: Nat) { decr(x) } }
        "#;
    verify_fails(text);
}

#[test]
fn test_verify_functional_existence() {
    // There are two tricky things about this resolution.
    // In one of the directions, you have to resolve x0(x1) against foo(a, b).
    // In the other direction, in the final literal-literal resolution, both sides
    // still have a free variable. So we don't find it via simplification.
    // Nevertheless, intuitively it is just one step.
    let text = r#"
        type Nat: axiom
        let is_min: (Nat -> Bool, Nat) -> Bool = axiom
        let foo: Nat -> (Nat -> Bool) = axiom
        axiom has_min(f: Nat -> Bool, n: Nat) {
            f(n) implies exists(m: Nat) { is_min(f, m) }
        }
        axiom foo_is_true_somewhere(a: Nat) {
            exists(b: Nat) { foo(a, b) }
        }
        let min_foo(a: Nat) -> b: Nat satisfy {
            is_min(foo(a), b)
        }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_verify_free_simplification_trap() {
    // This will infinite loop if you let a 3-to-2 resolution plus a 2-to-1 simplification
    // be zero depth.
    let text = r#"
        type Nat: axiom
        let foo: Nat -> Nat = axiom
        let bar: Nat -> Bool = axiom
        let zap: Nat -> Bool = axiom
        axiom expander(x: Nat) {
            not zap(x) or not bar(x) or zap(foo(x))
        }
        axiom simplifier(x: Nat) {
            bar(foo(x))
        }
        theorem goal(a: Nat) {
            not zap(foo(a))
        }
        "#;
    verify_fails(text);
}

#[test]
fn test_verify_rewrite_trap() {
    // This will infinite loop if you allow complexifying rewrites.
    let text = r#"
        type Nat: axiom
        let f: (Nat, Nat) -> Nat = axiom
        let g: Nat -> Bool = axiom
        axiom fxx(x: Nat) { f(x, x) = x }
        theorem goal(a: Nat) { g(a) }
        "#;
    verify_fails(text);
}

#[test]
fn test_prove_with_imported_skolem() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/foo.ac",
        r#"
            type Nat: axiom

            let f: Nat -> Bool = axiom

            axiom exists_a_fa {
                exists(a: Nat) { f(a) }
            }
        "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
            from foo import Nat, f

            theorem goal {
                exists(a: Nat) { f(a) }
            }
        "#,
    );
    let (outcome, _) = prove_with_concrete(&mut p, "main", "goal");
    assert_eq!(outcome, Outcome::Success);
}
#[test]
fn test_binary_resolution_requires_the_shared_conclusion() {
    verify_succeeds(
        r#"
            let a: Bool = axiom
            let b: Bool = axiom
            axiom { a or b }
            axiom { not a or b }
            theorem { b }
        "#,
    );
    verify_fails(
        r#"
            let a: Bool = axiom
            let b: Bool = axiom
            let c: Bool = axiom
            axiom { a or b }
            axiom { not a or c }
            theorem { b }
        "#,
    );
}
#[test]
fn generated_direct_conclusion_replays_as_a_valid_proof() {
    // A final equality-resolution step has a single source. Reversing it
    // must not turn the derived conclusion into an assumed premise.
    let text = r#"
            type Foo: axiom
            let zero: Foo = axiom
            let three: Foo = axiom
            let mul: (Foo, Foo) -> Foo = axiom
            define threeven(n: Foo) -> Bool {
                exists(d: Foo) { mul(three, d) = n }
            }
            axiom mul_zero_right(a: Foo, b: Foo) {
                b = zero implies mul(a, b) = zero
            }
            theorem goal { threeven(zero) }
        "#;
    let (outcome, generated) = render_proof(text, "goal");
    assert_eq!(outcome, Outcome::Success);
    let generated = generated.expect("proof generation failed");
    // Different scorers can choose either valid route to this conclusion.
    // Keep the output contract narrow: an empty or unrelated proof is not enough.
    let expected = [
        ["exists(k0: Foo) { zero = k0 }"],
        ["exists(k0: Foo) { mul(three, k0) = zero }"],
    ];
    assert!(
        expected.iter().any(|proof| generated == *proof),
        "unexpected generated proof: {generated:?}"
    );

    // Parse and verify the emitted proof in its original theorem context.
    // A deliberately false emitted line must also be checked as an obligation.
    let replayed = format!("{} by {{\n{}\n}}", text.trim_end(), generated.join("\n"));
    verify_succeeds(&replayed);
    let invalid = format!(
        "{} by {{ exists(k0: Foo) {{ zero != zero }} }}",
        text.trim_end()
    );
    verify_fails(&invalid);
}

#[test]
fn concrete_proof_lines_replay_without_the_target_theorem() {
    for (facts, target) in [
        ("let a: Bool = axiom\naxiom fact { a }", "a"),
        ("type Thing: axiom\nlet t: Thing = axiom\nlet f: Thing -> Bool = axiom\naxiom f_all(x: Thing) { f(x) }", "f(t)"),
    ] {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", &format!("{facts}\ntheorem goal {{ {target} }}\n"));
        let (outcome, result) = prove_with_concrete(&mut project, "main", "goal");
        assert_eq!(outcome, Outcome::Success);
        let proof = result.unwrap();
        if target=="a" { assert!(proof.direct.is_empty(),"{proof:?}"); }
        else { assert_eq!(proof.direct, [target]); }
        assert!(proof.indirect.is_empty());
        for line in proof.direct {
            verify_succeeds(&format!("{facts}\ntheorem replay {{ {line} }}\n"));
        }
    }
}

#[test]
fn concrete_generation_requires_a_completed_search() {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "let a: Bool = axiom\ntheorem goal { a }\n");
    let (outcome, result) = prove_with_concrete(&mut project, "main", "goal");
    assert_ne!(outcome, Outcome::Success);
    assert!(matches!(
        result,
        Err(venticorn::code_gen_error::CodeGenError::NoProof)
    ));
}

#[test]
fn generate_a_ground_implication() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
          foo
        }

        let f: Foo -> Bool = axiom
        let g: Foo -> Bool = axiom
        let h: Foo -> Bool = axiom

        axiom rule(x: Foo) {
          f(x) and g(x) implies h(x)
        }

        theorem goal(y: Foo) {
          f(y) and g(y) implies h(y)
        }
        "#,
    );

    let proof = checked_concrete_proof(&mut p, "main", "goal");
    // In single-conclusion mode the hypotheses are projections of a
    // defined conjunction. Both projections and the rule must replay.
    if cfg!(feature = "nocnf") {
        let mut lines = proof.direct.clone();
        lines.sort();
        assert_eq!(lines, ["f(y)", "g(y)", "not g(y) or not f(y) or h(y)"]);
    } else {
        assert_eq!(proof.direct, ["not g(y) or not f(y) or h(y)"]);
    }
    assert!(proof.indirect.is_empty());
}

#[test]
fn test_concrete_proof_with_passive_resolution() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
        }

        let f: Foo -> Bool = axiom
        let g: Foo -> Bool = axiom
        let h: Foo -> Bool = axiom

        axiom rule1(x: Foo) {
            g(x)
        }

        axiom rule2(x: Foo) {
            f(x) implies not g(x)
        }

        axiom rule3(x: Foo) {
            h(x) implies f(x)
        }

        theorem goal(y: Foo) {
            not h(y)
        }
        "#,
    );

    let proof = checked_concrete_proof(&mut p, "main", "goal");
    // The scorers may activate the rules in different orders.
    let mut lines = proof.direct;
    lines.sort();
    assert_eq!(
        lines,
        [
            "g(y)",
            "not f(y)",
            "not f(y) or not g(y)",
            "not h(y) or f(y)"
        ]
    );
    assert!(proof.indirect.is_empty());
}

#[test]
fn test_concrete_proof_removes_duplicates() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
          foo
        }

        let f: Foo -> Bool = axiom
        let g: Foo -> Bool = axiom

        axiom rule1(x: Foo) {
          f(x) implies g(x)
        }

        axiom rule2(x: Foo) {
          f(x)
        }

        theorem goal(y: Foo) {
          g(y)
        }
        "#,
    );

    let mut c = checked_concrete_proof(&mut p, "main", "goal");
    c.direct.sort();
    assert_eq!(c.direct, ["f(y)", "not f(y) or g(y)"]);
    assert_eq!(c.indirect, Vec::<String>::new());
}

#[test]
fn test_concrete_proof_activating_rewrite_pattern() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Foo = axiom
        let g: Foo -> Foo = axiom
        let h: Foo -> Bool = axiom

        axiom rule1(x: Foo) {
            f(x) = g(x)
        }

        theorem goal(y: Foo) {
            h(f(y)) implies h(g(y))
        }
        "#,
    );

    let c = checked_concrete_proof(&mut p, "main", "goal");
    assert_eq!(c.direct, vec!["g(y) = f(y)"]);
    assert_eq!(c.indirect, Vec::<String>::new());
}

#[test]
fn test_concrete_proof_with_passive_contradiction() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Foo = axiom
        let g: Foo -> Foo = axiom
        let h: Foo -> Bool = axiom

        axiom rule1(x: Foo) {
            h(f(Foo.foo))
        }

        theorem goal(y: Foo) {
            forall(x: Foo) { f(x) = g(x) } implies h(g(Foo.foo))
        }
        "#,
    );

    let c = checked_concrete_proof(&mut p, "main", "goal");
    assert_eq!(c.direct, vec!["f(Foo.foo) = g(Foo.foo)"]);
    assert_eq!(c.indirect, Vec::<String>::new());
}

#[test]
fn test_concrete_proof_with_multiple_rewrite() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Foo = axiom
        let g: Foo -> Foo = axiom

        axiom rule1(x: Foo) {
            f(x) = g(x)
        }

        theorem goal(y: Foo) {
            f(f(f(y))) = g(g(g(y)))
        }
        "#,
    );

    let c = checked_concrete_proof(&mut p, "main", "goal");
    // The heuristic search closes all three rewrites with a single
    // extensional equality. Both traces must replay in the checker.
    let expected = if cfg!(feature = "onnx") {
        vec![
            "g(y) = f(y)",
            "g(g(y)) = f(g(y))",
            "g(g(g(y))) = f(g(g(y)))",
        ]
    } else {
        vec!["g = f"]
    };
    assert_eq!(c.direct, expected);
    assert_eq!(c.indirect, Vec::<String>::new());
}

#[test]
fn reconstruct_reversed_equalities_in_a_disjunction() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Foo = axiom
        let g: Foo -> Foo = axiom
        let h: Foo -> Foo = axiom
        let z: Foo = axiom

        axiom rule1(x: Foo) {
            f(x) = g(x) or f(x) = h(x) or f(x) = z
        }

        theorem goal(y: Foo) {
            g(y) = h(y) implies f(y) = h(y) or f(y) = z
        }
        "#,
    );

    let proof = checked_concrete_proof(&mut p, "main", "goal");
    assert_eq!(proof.direct, ["f(y) = z or h(y) = f(y) or g(y) = f(y)"]);
    // Search can derive both sides of the contradiction passively or
    // activate the positive equality first.
    assert!(
        proof.indirect == ["g(y) != f(y)"] || proof.indirect == ["g(y) = f(y)", "g(y) != f(y)"],
        "{proof:?}"
    );
}

#[test]
fn test_concrete_proof_with_equality_factoring() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Foo = axiom
        let g: Foo -> Foo = axiom
        let h: Foo -> Foo = axiom

        axiom rule1(x: Foo) {
            f(x) != h(x)
        }

        axiom rule2(x: Foo) {
            g(x) = h(x)
        }

        theorem goal(y: Foo) {
            not (f(y) = g(y) or f(y) = h(y))
        }
        "#,
    );

    let c = checked_concrete_proof(&mut p, "main", "goal");
    // The heuristic search rewrites the function itself by extensionality.
    let equality = if cfg!(feature = "onnx") {
        "g(y) = h(y)"
    } else {
        "g = h"
    };
    assert_eq!(c.direct, [equality, "h(y) != f(y)"]);
    assert_eq!(c.indirect, Vec::<String>::new());
}

#[test]
fn test_concrete_proof_with_equality_factoring_mixed_forwards() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Foo = axiom
        let g: Foo -> Foo = axiom
        let h: Foo -> Foo = axiom

        axiom rule1(x: Foo) {
            h(x) != f(x)
        }

        axiom rule2(x: Foo) {
            g(x) = h(x)
        }

        theorem goal(y: Foo) {
            not (g(y) = f(y) or h(y) = f(y))
        }
        "#,
    );

    let (c, cert) = check_proof_and_certificate(&mut p, "main", "goal");
    let lines = cert.proof.expect("successful replay requires proof lines");
    let expected = if cfg!(feature = "onnx") {
        vec![
            "g(y) != h(y) or f(y) = h(y)",
            "function(x0: Foo) { g(x0) = h(x0) }(y)",
            "function(x0: Foo) { f(x0) != h(x0) }(y)",
        ]
    } else {
        // Congruence already supplies the pointwise equality during replay.
        vec!["function(x0: Foo) { f(x0) != h(x0) }(y)"]
    };
    assert_eq!(lines, expected);
    let equality = if cfg!(feature = "onnx") {
        "g(y) = h(y)"
    } else {
        "g = h"
    };
    assert_eq!(c.direct, [equality, "f(y) != h(y)"]);
    assert_eq!(c.indirect, Vec::<String>::new());
}

#[test]
fn test_concrete_proof_with_equality_resolution() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: (Foo, Foo) -> Bool = axiom
        let g: Foo -> Foo = axiom

        axiom rule1(x: Foo, y: Foo) {
            g(x) = g(y) implies f(x, y)
        }

        axiom rule2(x: Foo, y: Foo) {
            f(x, y) implies f(g(x), y)
        }

        theorem goal(x: Foo) {
            f(g(g(x)), x)
        }
        "#,
    );

    let c = checked_concrete_proof(&mut p, "main", "goal");
    assert_eq!(
        c.direct,
        vec![
            "not f(x, x) or f(g(x), x)",
            "not f(g(x), x) or f(g(g(x)), x)",
            "g(x) != g(x) or f(x, x)",
            "f(x, x)",
            "f(g(x), x)"
        ]
    );
    assert_eq!(c.indirect, Vec::<String>::new());
}

#[test]
fn test_concrete_proof_with_injectivity() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Foo = axiom
        let g: Foo -> Foo = axiom

        axiom rule1(x: Foo, y: Foo) {
            f(g(Foo.foo)) != f(g(Foo.bar))
        }

        theorem distinct {
            g(Foo.foo) != g(Foo.bar)
        }
        "#,
    );

    let proof = checked_concrete_proof(&mut p, "main", "distinct");
    assert!(proof.direct.is_empty(), "{proof:?}");
    assert!(proof.indirect.is_empty(), "{proof:?}");
}

#[test]
fn eliminating_a_function_needs_no_intermediate_line() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        type Item: axiom
        let a: Item = axiom
        let b: Item = axiom
        let f: Item -> Item = axiom
        axiom separate { f(a) != f(b) }
        theorem different { a != b }
    "#,
    );
    let proof = checked_concrete_proof(&mut p, "main", "different");
    assert!(proof.direct.is_empty(), "{proof:?}");
    assert!(proof.indirect.is_empty(), "{proof:?}");
}

#[test]
fn test_concrete_proof_with_skolem() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Bool = axiom
        let g: (Foo, Foo) -> Bool = axiom

        axiom rule1(x: Foo) {
            f(x) implies exists(y: Foo) {
                g(x, y)
            }
        }

        theorem goal(x: Foo) {
            f(x) implies exists(y: Foo) {
                g(x, y)
            }
        }
        "#,
    );

    let (proof, cert) = check_proof_and_certificate(&mut p, "main", "goal");
    let lines = cert.proof.expect("successful replay requires proof lines");
    assert_eq!(
        lines.first().map(String::as_str),
        Some("let s0: Foo -> Foo satisfy { forall(x0: Foo) { not f(x0) or g(x0, s0(x0)) } }")
    );
    assert_eq!(
        lines.iter().filter(|line| line.starts_with("let ")).count(),
        1
    );
    assert_eq!(
        proof.direct,
        [
            "let s0: Foo -> Foo satisfy { forall(x0: Foo) { not f(x0) or g(x0, s0(x0)) } }",
            "not f(x) or g(x, s0(x))",
            "g(x, s0(x))",
        ]
    );
    assert_eq!(proof.indirect, ["not g(x, s0(x))"]);
}

#[test]
fn test_concrete_proof_with_free_variable() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Bool = axiom
        let g: Bool = axiom

        axiom rule1(x: Foo) {
            f(x)
        }

        axiom rule2(x: Foo) {
            f(x) implies g
        }

        theorem goal {
            g
        }
        "#,
    );

    let (proof, cert) = check_proof_and_certificate(&mut p, "main", "goal");
    let lines = cert.proof.expect("successful replay requires proof lines");
    assert_eq!(
        lines,
        [
            "function(x0: Foo) { f(x0) }(Foo.bar)",
            "function(x0: Foo) { not f(x0) or g }(Foo.bar)"
        ]
    );
    assert!(proof.indirect.is_empty(), "{proof:?}");
    assert_eq!(proof.direct, ["f(Foo.bar)", "not f(Foo.bar) or g"]);
}

#[test]
fn explicit_proof_values_reuse_an_existing_source_name() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        type Foo: axiom
        let s0: Foo = axiom
        let f: Foo -> Bool = axiom
        let g: Bool = axiom
        axiom rule1(x: Foo){ f(x) }
        axiom rule2(x: Foo){ f(x) implies g }
        theorem goal { g }
    "#,
    );
    let proof = checked_concrete_proof(&mut p, "main", "goal");
    assert_eq!(proof.direct, ["f(s0)", "not f(s0) or g"]);
    assert!(proof.indirect.is_empty());
}

#[test]
fn test_concrete_proof_rewrite_only() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
          foo
          bar
          baz
        }

        let f: Foo -> Foo = axiom

        axiom rule1 {
          f(Foo.foo) = f(Foo.bar)
        }

        axiom rule2 {
          f(Foo.bar) = f(Foo.baz)
        }

        theorem goal {
          f(Foo.foo) = f(Foo.baz)
        }
        "#,
    );

    let c = checked_concrete_proof(&mut p, "main", "goal");
    assert_eq!(c.direct, Vec::<String>::new());
    assert_eq!(c.indirect, Vec::<String>::new());
}

#[test]
fn test_concrete_proof_modus_ponens_only() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
          foo
          bar
          baz
        }

        let f: Foo -> Bool = axiom

        axiom rule1 {
          f(Foo.foo) implies f(Foo.bar)
        }

        axiom rule2 {
          f(Foo.bar) implies f(Foo.baz)
        }

        theorem goal {
          f(Foo.foo) implies f(Foo.baz)
        }
        "#,
    );

    let c = checked_concrete_proof(&mut p, "main", "goal");
    assert_eq!(c.direct, ["f(Foo.bar)"]);
    assert!(c.indirect.is_empty());

    // The graph can also close this goal without the generated intermediate fact.
    let id = p.expect_ok("main");
    let node = p.get_env_by_id(id).unwrap().get_node_by_name("goal");
    venticorn::prover::Prover::check_proof(
        &p,
        &node,
        &venticorn::proof::ConcreteProof {
            direct: vec![],
            indirect: vec![],
        },
    )
    .unwrap();
}

#[test]
fn test_concrete_proof_exact_clause_match() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
          foo
        }

        let f: Foo -> Bool = axiom
        let g: Foo -> Bool = axiom
        let h: Foo -> Bool = axiom

        axiom rule {
          f(Foo.foo) or g(Foo.foo) or h(Foo.foo)
        }

        theorem goal {
          f(Foo.foo) or g(Foo.foo) or h(Foo.foo)
        }
        "#,
    );

    let c = checked_concrete_proof(&mut p, "main", "goal");
    assert_eq!(c.direct, Vec::<String>::new());
    assert_eq!(c.indirect, Vec::<String>::new());
}

#[test]
fn test_concrete_proof_proving_an_or() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
          foo
        }

        let f: Foo -> Bool = axiom
        let g: Foo -> Bool = axiom
        let h: Foo -> Bool = axiom

        axiom rule1 {
          f(Foo.foo) or g(Foo.foo) or h(Foo.foo)
        }

        axiom rule2 {
          not f(Foo.foo)
        }

        theorem goal {
          g(Foo.foo) or h(Foo.foo)
        }
        "#,
    );

    let c = checked_concrete_proof(&mut p, "main", "goal");
    assert_eq!(c.direct, Vec::<String>::new());
    assert_eq!(c.indirect, Vec::<String>::new());
}

#[test]
fn test_concrete_proof_of_existence() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Bool = axiom

        axiom rule {
            exists(x: Foo) {
                f(x)
            }
        }

        theorem goal {
            exists(x: Foo) {
                f(x)
            }
        }
        "#,
    );

    let (c, cert) = check_proof_and_certificate(&mut p, "main", "goal");
    let lines = cert.proof.expect("successful replay requires proof lines");
    assert_eq!(
        lines,
        [
            "let s0: Foo satisfy { f(s0) }",
            "function(x0: Foo) { not f(x0) }(s0)"
        ]
    );
    assert_eq!(c.direct, Vec::<String>::new());
    assert_eq!(c.indirect, ["let s0: Foo satisfy { f(s0) }", "not f(s0)"]);
}

#[test]
fn test_concrete_proof_of_conjunction_existence() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Bool = axiom
        let g: Foo -> Bool = axiom

        axiom rule {
            exists(x: Foo) {
                f(x) and g(x)
            }
        }

        theorem goal {
            exists(x: Foo) {
                f(x) and g(x)
            }
        }
        "#,
    );

    let (c, cert) = check_proof_and_certificate(&mut p, "main", "goal");
    let lines = cert.proof.expect("successful replay requires proof lines");
    assert_eq!(
        lines,
        [
            "let s0: Foo satisfy { f(s0) and g(s0) }",
            "function(x0: Foo) { not g(x0) or not f(x0) }(s0)"
        ]
    );
    assert_eq!(c.direct, Vec::<String>::new());
    assert_eq!(
        c.indirect,
        [
            "let s0: Foo satisfy { f(s0) and g(s0) }",
            "not g(s0) or not f(s0)"
        ]
    );
}

#[test]
fn test_concrete_proof_multiple_simplifying() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Bool = axiom
        let g: Foo -> Bool = axiom

        axiom rule1(x: Foo) {
            f(x)
        }

        axiom rule2 {
            f(Foo.foo) and f(Foo.bar) implies g(Foo.foo)
        }

        theorem goal {
            g(Foo.foo)
        }
        "#,
    );

    let c = checked_concrete_proof(&mut p, "main", "goal");

    let mut uses = c.direct;
    uses.sort();
    assert_eq!(uses, ["f(Foo.bar)", "f(Foo.foo)"]);
    assert!(c.indirect.is_empty());
}

#[test]
fn test_concrete_proof_plain_true() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        theorem goal {
            true
        }
        "#,
    );

    let (_, cert) = check_proof_and_certificate(&mut p, "main", "goal");
    let c = cert.proof.expect("successful replay requires proof lines");
    assert_eq!(c, Vec::<String>::new());
}

#[test]
fn test_concrete_proof_cannot_assume_an_unrelated_inherited_property() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        typeclass F: Foo {
            foo_property: Bool
        }

        typeclass B: Bar extends Foo {
            bar_property: Bool
        }

        axiom bar_has_foo_property<B: Bar> {
            B.foo_property
        }

        typeclass Z: Baz extends Bar {
            baz_property: Bool
        }

        theorem goal<B: Baz> {
            B.bar_property
        }
        "#,
    );

    let node = p.load_module_by_name("main").unwrap();
    let node = p.get_env_by_id(node).unwrap().get_node_by_name("goal");
    assert!(venticorn::checker::Checker::check_refutation(&p, &node, &[]).is_err());
}

#[test]
fn test_concrete_proof_with_inheritance() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        typeclass F: Foo {
            foo_property: Bool
        }

        typeclass B: Bar extends Foo {
            bar_property: Bool
        }

        axiom bar_has_foo_property<B: Bar> {
            B.foo_property
        }

        typeclass Z: Baz extends Bar {
            baz_property: Bool
        }

        theorem goal<B: Baz> {
            B.foo_property
        }
        "#,
    );

    let (_, cert) = check_proof_and_certificate(&mut p, "main", "goal");
    let lines = cert.proof.expect("successful replay requires proof lines");
    assert!(lines.is_empty());
}

#[test]
fn test_concrete_proof_with_theorem_arg() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        typeclass T: Thing {
            add: (T, T) -> T

            add_comm(x: T, y: T) {
                x + y = y + x
            }

            add_assoc(x: T, y: T, z: T) {
                x + y + z = x + (y + z)
            }
        }

        theorem goal<T: Thing>(a: T, b: T, c: T) {
            a + b + c = b + c + a
        }
        "#,
    );

    let (_, cert) = check_proof_and_certificate(&mut p, "main", "goal");
    let lines = cert.proof.expect("successful replay requires proof lines");
    assert!(!lines.is_empty());
}

#[test]
fn test_concrete_proof_with_type_param() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive List<T> {
            nil
            cons(T, List<T>)
        }

        attributes List<T> {
            define add(self, other: List<T>) -> List<T> {
                match self {
                    List.nil {
                        other
                    }
                    List.cons(head, tail) {
                        List.cons(head, tail.add(other))
                    }
                }
            }
        }

        theorem goal<T>(list: List<T>) {
            list + List.nil<T> = list
        }
        "#,
    );

    check_proof_and_certificate(&mut p, "main", "goal");
}

#[test]
fn test_concrete_proof_rewrite_into_obvious_falsehood() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Foo = axiom
        let g: Foo -> Foo = axiom

        axiom rule1(x: Foo, y: Foo) {
            f(f(g(Foo.foo))) != f(f(g(Foo.bar)))
        }

        theorem goal {
            g(Foo.foo) != g(Foo.bar)
        }
        "#,
    );

    let (_, cert) = check_proof_and_certificate(&mut p, "main", "goal");
    let c = cert.proof.expect("successful replay requires proof lines");
    assert_eq!(c, Vec::<String>::new());
}

#[test]
fn two_function_disequalities_force_the_remaining_alternative() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
            baz
        }

        let f: Foo -> Foo = axiom
        let g: Foo -> Foo = axiom
        let h: Bool = axiom

        axiom rule1(x: Foo, y: Foo) {
            f(g(Foo.foo)) != f(g(Foo.bar))
        }

        axiom rule2(x: Foo, y: Foo) {
            f(g(Foo.foo)) != f(g(Foo.baz))
        }

        axiom rule3(x: Foo, y: Foo) {
            g(Foo.foo) = g(Foo.bar) or g(Foo.foo) = g(Foo.baz) or h
        }

        theorem goal {
            h
        }
        "#,
    );

    check_proof_and_certificate(&mut p, "main", "goal");
}

#[test]
fn test_concrete_proof_with_duplicate_literals() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: (Foo, Foo) -> Bool = axiom

        axiom rule1(x: Foo, y: Foo) {
            not f(x, y) or not f(y, x)
        }

        theorem goal {
            not f(Foo.foo, Foo.foo)
        }
        "#,
    );

    let (_, cert) = check_proof_and_certificate(&mut p, "main", "goal");
    let lines = cert.proof.expect("successful replay requires proof lines");
    assert_eq!(
        lines,
        ["function(x0: Foo, x1: Foo) { not f(x0, x1) or not f(x1, x0) }(Foo.foo, Foo.foo)"]
    );
}

#[test]
fn test_concrete_proof_with_long_skolem_definition() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Bool = axiom
        let g: Foo -> Bool = axiom
        let h: Foo -> Bool = axiom

        axiom rule {
            exists(y: Foo) {
                f(y) implies g(y) and h(y)
            }
        }

        theorem goal(x: Foo) {
            exists(y: Foo) {
                f(y) implies g(y) and h(y)
            }
        }
        "#,
    );

    let (_, cert) = check_proof_and_certificate(&mut p, "main", "goal");
    let lines = cert.proof.expect("successful replay requires proof lines");
    let witness = lines
        .iter()
        .find(|s| s.starts_with("let "))
        .expect("missing witness");
    assert!(
        witness.contains(") and (") && witness.matches(" or ").count() == 2,
        "{witness}"
    );
}

#[test]
fn reflexive_order_replays_without_a_spurious_self_disequality() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/nat.ac",
        include_str!("../../vscode/extension/acornlib/nat.ac"),
    );
    let module = p.expect_ok("nat");
    let node = p.get_env_by_id(module).unwrap().get_node_by_name("lte_ref");
    let mut prover = p.prover_for_node(&node, false);
    prover.set_goal(&node.goal_context().unwrap());
    assert_eq!(prover.verification_search(), Outcome::Success);
    let mut lines = prover.check_concrete(&p, &node).unwrap();
    // Even a valid refutation does not justify a trailing false assertion.
    lines.push("0 != 0".into());
    assert!(matches!(
        venticorn::checker::Checker::check_refutation(&p, &node, &lines),
        Err(venticorn::checker::CheckError::Unproved(_))
    ));
}

#[test]
fn test_concrete_proof_using_unimported_function() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/foo.ac",
        r#"
        inductive Foo {
            foo
            bar
        }

        let f: Foo -> Bool = axiom
        let g: Foo -> Bool = axiom
        let h: Foo -> Bool = axiom

        axiom rule1(x: Foo) {
            f(x) implies g(x)
        }

        axiom rule2(x: Foo) {
            g(x) implies h(x)
        }
        "#,
    );

    p.mock(
        "/mock/bar.ac",
        r#"
        from foo import Foo, f, h
        "#,
    );

    p.mock(
        "/mock/main.ac",
        r#"
        from bar import Foo, f, h

        theorem goal {
            f(Foo.foo) implies h(Foo.foo)
        }
        "#,
    );

    let (_, cert) = check_proof_and_certificate(&mut p, "main", "goal");
    let lines = cert.proof.expect("successful replay requires proof lines");
    let first = "function(x0: Foo) { not lib(foo).g(x0) or h(x0) }(Foo.foo)";
    let second = "function(x0: Foo) { not f(x0) or lib(foo).g(x0) }(Foo.foo)";
    let expected = if cfg!(feature = "onnx") {
        vec![first, "not lib(foo).g(Foo.foo)", second]
    } else {
        vec![first, second]
    };
    assert_eq!(lines, expected);
}

#[test]
fn test_lib_keyword() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/foo.ac",
        r#"
            type Foo: axiom
            let bar: Foo = axiom
        "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
            from foo import bar

            theorem goal {
                bar = lib(foo).bar
            }
        "#,
    );

    let (_, cert) = check_proof_and_certificate(&mut p, "main", "goal");
    let c = cert.proof.expect("successful replay requires proof lines");
    assert_eq!(c, Vec::<String>::new());
}

#[test]
fn deep_library_qualifiers_survive_a_local_name_collision() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/a/b/leaf.ac",
        "type Item: axiom\nlet value: Item = axiom",
    );
    p.mock("/mock/bridge.ac", "import a.b.leaf");
    p.mock("/mock/leaf.ac", "let value: Bool = false");
    p.mock(
        "/mock/main.ac",
        r#"
        import bridge
        import leaf
        let item: lib(a.b.leaf).Item = lib(a.b.leaf).value
        theorem goal {item = lib(a.b.leaf).value}
    "#,
    );
    check_proof_and_certificate(&mut p, "main", "goal");
}

fn list_constraint_project(separate: bool) -> Project {
    let mut p = Project::new_mock();
    let list = r#"
        inductive List<T> {
            nil
            cons(T, List<T>)
        }

        attributes List<T> {
            define contains(self, elem: T) -> Bool {
                match self {
                    List.nil {
                        false
                    }
                    List.cons(head, tail) {
                        if head = elem {
                            true
                        } else {
                            tail.contains(elem)
                        }
                    }
                }
            }
        }
        "#;
    let constraint = r#"

        define finite_constraint<T>(contains: T -> Bool) -> Bool {
            exists(superset: List<T>) {
                forall(x: T) {
                    contains(x) implies superset.contains(x)
                }
            }
        }

        theorem goal<T>(ts: List<T>) {
            finite_constraint(ts.contains)
        }
        "#;
    if separate {
        p.mock("/mock/list.ac", list);
        p.mock(
            "/mock/main.ac",
            &format!("from list import List\n{constraint}"),
        );
    } else {
        p.mock("/mock/main.ac", &format!("{list}\n{constraint}"));
    }
    p
}

#[test]
fn list_membership_as_a_predicate() {
    for separate in [true, false] {
        let mut p = list_constraint_project(separate);
        check_proof_and_certificate(&mut p, "main", "goal");
    }
}

#[test]
fn test_concrete_proof_needing_templates() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        typeclass P: Pointed {
            origin: P
        }

        define foo<P: Pointed, Q: Pointed>(x: P) -> Q {
            Q.origin
        }

        define is_const<T, U>(f: T -> U) -> Bool {
            forall(x: T, y: T) {
                f(x) = f(y)
            }
        }

        theorem goal<P: Pointed, Q: Pointed> {
            is_const(foo<P, Q>)
        }
        "#,
    );

    check_proof_and_certificate(&mut p, "main", "goal");
}

#[test]
fn test_concrete_proof_boolean_equality() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        let a: Bool = axiom
        let b: Bool = axiom

        axiom rule1 {
            a implies b
        }

        axiom rule2 {
            b implies a
        }

        theorem goal {
            a = b
        }
        "#,
    );

    check_proof_and_certificate(&mut p, "main", "goal");
}

#[test]
fn refutation_preserves_rewritten_disequality_for_argument_elimination() {
    use venticorn::checker::{CheckError, Checker};
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        type Elem: axiom
        let power: Elem -> Elem = axiom
        let minus: (Elem, Elem) -> Elem = axiom
        let plus: (Elem, Elem) -> Elem = axiom
        let product: (Elem, Elem) -> Elem = axiom
        let lt: (Elem, Elem) -> Bool = axiom
        let le: (Elem, Elem) -> Bool = axiom
        let gt: (Elem, Elem) -> Bool = axiom
        axiom combine(x: Elem, y: Elem) { product(power(x), power(y)) = power(plus(x, y)) }
        axiom cancel(x: Elem, y: Elem) { le(y, x) implies plus(minus(x, y), y) = x }
        axiom reverse(x: Elem, y: Elem) { gt(x, y) = lt(y, x) }
        axiom weaken(x: Elem, y: Elem) { lt(x, y) implies le(x, y) }
        theorem goal(x: Elem, y: Elem) { gt(x, y) implies power(x) = product(power(minus(x, y)), power(y)) }
        "#,
    );
    let module = p.expect_ok("main");
    let node = p.get_env_by_id(module).unwrap().get_node_by_name("goal");
    let mut prover = p.prover_for_node(&node, false);
    prover.set_goal(&node.goal_context().unwrap());
    assert_eq!(prover.verification_search(), Outcome::Success);
    let lines = prover.check_concrete(&p, &node).unwrap();
    Checker::check_refutation(&p, &node, &lines).unwrap();

    // The conditional equality alone does not justify rejecting its guard.
    let incomplete = [
        "product(power(minus(x, y)), power(y)) = power(plus(minus(x, y), y))".into(),
        "not le(y, x) or plus(minus(x, y), y) = x".into(),
        "not le(y, x)".into(),
    ];
    assert!(matches!(
        Checker::check_refutation(&p, &node, &incomplete),
        Err(CheckError::Unproved(reason)) if reason.contains("indirect line 3")
    ));
}

#[test]
fn generated_refutation_ends_at_the_first_checked_contradiction() {
    use venticorn::checker::{CheckError, Checker};
    let mut p = Project::new_mock();
    p.mock(
        "/mock/nat.ac",
        include_str!("../../vscode/extension/acornlib/nat.ac"),
    );
    let module = p.expect_ok("nat");
    let env = p.get_env_by_id(module).unwrap();
    let node = env
        .iter_goals()
        .find(|n| n.goal_context().unwrap().first_line + 1 == 1369)
        .unwrap();
    let goal = node.goal_context().unwrap();
    assert_eq!(goal.description(), "f(0)");
    let mut prover = p.prover_for_node(&node, false);
    prover.set_goal(&goal);
    assert_eq!(prover.verification_search(), Outcome::Success);
    let mut lines = prover.check_concrete(&p, &node).unwrap();
    Checker::check_refutation(&p, &node, &lines).unwrap();
    assert!(!lines.is_empty());
    assert!(Checker::check_refutation(&p, &node, &lines[..lines.len() - 1]).is_err());
    lines.push("1 < 1".into());
    assert!(matches!(
        Checker::check_refutation(&p, &node, &lines),
        Err(CheckError::Unproved(_))
    ));
}

#[test]
fn certificate_generation_rejects_a_different_named_goal() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        "theorem first { true }\ntheorem second { true }",
    );
    let id = p.load_module_by_name("main").unwrap();
    let env = p.get_env_by_id(id).unwrap();
    let first = env.get_node_by_goal_name("first");
    let second = env.get_node_by_goal_name("second");
    let mut prover = p.prover_for_node(&first, false);
    prover.set_goal(&first.goal_context().unwrap());
    assert_eq!(prover.verification_search(), Outcome::Success);
    assert_eq!(prover.make_cert(&p, &first).unwrap().goal, "first");
    assert!(prover.make_cert(&p, &second).is_err());
    let mut cert = prover.make_cert(&p, &first).unwrap();
    use venticorn::checker::Checker;
    Checker::check_cert(&p, &first, &cert).unwrap();
    assert!(Checker::check_cert(&p, &second, &cert).is_err());
    assert_eq!(cert.proof.as_deref(), Some([].as_slice()));
    let unproved = venticorn::certificate::Certificate::placeholder(cert.goal.clone());
    assert!(Checker::check_cert(&p, &first, &unproved).is_err());
    cert.proof.as_mut().unwrap().push("false".into());
    assert!(Checker::check_cert(&p, &first, &cert).is_err());
}

#[test]
fn refutation_does_not_admit_the_negated_goal_as_an_ordinary_premise() {
    use venticorn::checker::Checker;
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        "let b: Bool = axiom\ntheorem unknown { b }\ntheorem later { true }",
    );
    let id = p.load_module_by_name("main").unwrap();
    let env = p.get_env_by_id(id).unwrap();
    let unknown = env.get_node_by_goal_name("unknown");
    let later = env.get_node_by_goal_name("later");
    assert!(Checker::check_refutation(&p, &unknown, &[]).is_err());
    Checker::check_refutation(&p, &later, &[]).unwrap();
    assert!(Checker::check_refutation(&p, &unknown, &["b".into()]).is_err());
    assert!(Checker::check_refutation(&p, &unknown, &[]).is_err());
}

#[test]
fn unproved_goals_produce_placeholders_but_cannot_pass_replay() {
    use venticorn::checker::Checker;
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        "let a: Bool = axiom\ntheorem undecided { a }",
    );
    let id = p.load_module_by_name("main").unwrap();
    let node = p
        .get_env_by_id(id)
        .unwrap()
        .get_node_by_goal_name("undecided");
    let mut prover = p.prover_for_node(&node, false);
    assert!(prover.make_cert(&p, &node).is_err());
    prover.set_goal(&node.goal_context().unwrap());
    assert!(matches!(
        prover.verification_search(),
        Outcome::Exhausted | Outcome::Timeout
    ));
    let cert = prover.make_cert(&p, &node).unwrap();
    assert_eq!(cert.goal, "undecided");
    assert!(!cert.has_proof());
    assert!(Checker::check_cert(&p, &node, &cert).is_err());
    assert!(prover.check_concrete(&p, &node).is_err());
}

#[test]
fn exported_witness_certificate_replays_after_reloading_the_project() {
    use venticorn::checker::Checker;
    let load = || {
        let mut p = Project::new_mock();
        p.mock(
            "/mock/nat.ac",
            include_str!("../../vscode/extension/acornlib/nat.ac"),
        );
        let module = p.expect_ok("nat");
        (p, module)
    };
    let (p, module) = load();
    let env = p.get_env_by_id(module).unwrap();
    let node = env
        .iter_goals()
        .find(|n| n.goal_context().unwrap().first_line + 1 == 1061)
        .unwrap();
    let mut prover = p.prover_for_node(&node, false);
    prover.set_goal(&node.goal_context().unwrap());
    assert_eq!(prover.verification_search(), Outcome::Success);
    let cert = prover.make_cert(&p, &node).unwrap();
    let lines = cert.proof.as_ref().unwrap();
    assert!(lines
        .iter()
        .any(|line| line.starts_with("let (") && line.contains("satisfy")));
    let (fresh, module) = load();
    let fresh_env = fresh.get_env_by_id(module).unwrap();
    let fresh_node = fresh_env
        .iter_goals()
        .find(|n| n.goal_context().unwrap().first_line + 1 == 1061)
        .unwrap();
    Checker::check_cert(&fresh, &fresh_node, &cert).unwrap();
}

#[test]
fn conjunction_inside_a_constructor_is_a_well_formed_proof_goal() {
    let result = verify(
        r#"
        structure BoxedBool {
            value: Bool
        }

        define boxed_and(a: BoxedBool, b: BoxedBool) -> BoxedBool {
           BoxedBool.new(a.value and b.value)
        }

        theorem boxed_and_comm(a: BoxedBool, b: BoxedBool) {
            boxed_and(a, b) = boxed_and(b, a)
        } by {
            if a.value {
                if b.value {
                    boxed_and(a, b).value
                    boxed_and(b, a).value
                    boxed_and(a, b).value = boxed_and(b, a).value
                } else {
                    not boxed_and(a, b).value
                    not boxed_and(b, a).value
                    boxed_and(a, b).value = boxed_and(b, a).value
                }
                boxed_and(a, b).value = boxed_and(b, a).value
            } else {
                not boxed_and(a, b).value
                not boxed_and(b, a).value
                boxed_and(a, b).value = boxed_and(b, a).value
            }
            boxed_and(a, b).value = boxed_and(b, a).value
        }
    "#,
    )
    .expect("a Boolean constructor argument must normalize");
    assert_eq!(result, Outcome::Success);
}

#[test]
fn pointwise_equality_substitutes_function_arguments() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        type Foo: axiom

        let f: Foo -> Foo = axiom
        let g: Foo -> Foo = axiom
        let h: (Foo -> Foo, Foo -> Foo) -> Foo = axiom

        axiom rule1(x: Foo) {
            f(x) = g(x)
        }

        theorem goal {
            h(f, g) = h(g, f)
        }
        "#,
    );

    check_proof_and_certificate(&mut p, "main", "goal");
}

#[test]
fn extensionality_preserves_a_fixed_partial_application() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        type Foo: axiom

        let f: (Foo, Foo) -> Foo = axiom
        let g: Foo = axiom
        let h: Foo -> Foo = axiom
        let p: (Foo -> Foo, Foo -> Foo) -> Foo = axiom

        axiom rule1(x: Foo) {
            f(g, x) = h(x)
        }

        theorem goal {
            p(f(g), h) = p(h, f(g))
        }
        "#,
    );

    check_proof_and_certificate(&mut p, "main", "goal");
}

#[test]
fn a_structure_is_determined_by_its_function_field() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        type Foo: axiom

        structure Bar {
            value: Foo -> Foo
        }

        let a: Bar = axiom
        let b: Bar = axiom

        axiom rule1 {
            a.value = b.value
        }

        theorem goal {
            a = b
        }
        "#,
    );

    check_proof_and_certificate(&mut p, "main", "goal");
}

#[test]
fn a_guarded_equality_cannot_be_used_without_its_guard() {
    let text = r#"
        let a: Bool = axiom
        let b: Bool = axiom
        let c: Bool = axiom
        let f: Bool -> Bool = axiom
        axiom rule { a implies (b = c) }
        theorem goal { f(b) = f(c) }
    "#;
    assert!(matches!(
        prove_text(text, "goal"),
        Outcome::Exhausted | Outcome::Timeout
    ));
}

#[test]
fn implied_boolean_equality_supports_substitution() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        let a: Bool = axiom
        let b: Bool = axiom
        let c: Bool = axiom
        let f: Bool -> Bool = axiom

        axiom rule1 {
            a implies (b = c)
        }

        axiom rule2 {
            a
        }

        theorem goal {
            f(b) = f(c)
        }
        "#,
    );

    check_proof_and_certificate(&mut p, "main", "goal");
}

#[test]
fn a_shared_argument_eliminated_from_a_disequality_has_a_concrete_instance() {
    verify_succeeds(
        r#"
        type Elem: axiom
        let a: Elem = axiom
        let b: Elem = axiom
        let f: (Elem, Elem) -> Elem = axiom
        axiom separated(x: Elem) { f(x, a) != f(x, b) }
        theorem distinct { a != b }
    "#,
    );
}

#[test]
fn backward_addition_rewrite_replays_the_specialized_group_law() {
    let mut project = Project::new("vscode/extension/acornlib");
    let id = project.load_module_by_name("add_group").unwrap();
    let node = project
        .get_env_by_id(id)
        .unwrap()
        .get_node_by_goal_name("inverse_add");
    let mut processor = project.try_prover_for_node(&node, false).unwrap();
    processor.try_set_goal(&node.goal().unwrap()).unwrap();
    assert_eq!(processor.verification_search(), Outcome::Success);
    let certificate = processor.make_cert(&project, &node).unwrap();
    venticorn::checker::Checker::check_cert(&project, &node, &certificate).unwrap();
}

#[test]
fn a_later_explicit_false_applies_only_to_the_same_proof_block() {
    let assumptions = "let a: Bool = axiom\nlet b: Bool = axiom\naxiom equal { a = b }\n";
    let body = "if a != b {\n a = b implies a = a\n false\n}\n";
    verify_succeeds(&format!("{assumptions}{body}"));
    let sibling = "if a != b {\n a = b implies a = a\n}\n";
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", &format!("{assumptions}{body}{sibling}"));
    let id = project.expect_ok("main");
    let env = project.get_env_by_id(id).unwrap();
    let claims = env
        .iter_goals()
        .filter(|node| node.goal().unwrap().name == "a = b implies a = a")
        .collect::<Vec<_>>();
    assert_eq!(claims.len(), 2);
    assert!(claims[0].goal().unwrap().inconsistency_okay);
    assert!(!claims[1].goal().unwrap().inconsistency_okay);
    let error =
        venticorn::checker::Checker::check_refutation(&project, &claims[1], &[]).unwrap_err();
    assert!(
        matches!(error, venticorn::checker::CheckError::Unsupported(ref reason) if reason=="inconsistent starting premises"),
        "{error:?}"
    );
}

#[test]
fn explicit_certificate_replays_a_universal_instance() {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "type Thing: axiom\nlet t: Thing = axiom\ndefine f(x: Thing) -> Bool { axiom }\naxiom all(x: Thing) { f(x) }\ntheorem goal { f(t) }");
    let id = project.expect_ok("main");
    let node = project.get_env_by_id(id).unwrap().get_node_by_name("goal");
    let mut processor = project.try_prover_for_node(&node, false).unwrap();
    processor.try_set_goal(&node.goal().unwrap()).unwrap();
    assert_eq!(processor.verification_search(), Outcome::Success);
    let cert = processor.make_cert(&project, &node).unwrap();
    assert!(
        cert.proof
            .as_ref()
            .unwrap()
            .iter()
            .any(|s| s.contains("function(")),
        "{cert:?}"
    );
    venticorn::checker::Checker::check_cert(&project, &node, &cert).unwrap();
}

#[test]
fn explicit_certificate_rejects_a_forged_universal_premise() {
    use venticorn::checker::Checker;
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "type Thing: axiom\nlet t: Thing = axiom\ndefine f(x: Thing) -> Bool { axiom }\naxiom one { f(t) }\nlet flag: Bool = axiom\ntheorem goal { flag }");
    let id = project.expect_ok("main");
    let node = project.get_env_by_id(id).unwrap().get_node_by_name("goal");
    let error = Checker::check_refutation(
        &project,
        &node,
        &["function(x: Thing) { f(x) }(t)".to_string()],
    )
    .unwrap_err();
    assert!(
        format!("{error:?}").contains("unknown universal premise"),
        "{error:?}"
    );
}

#[test]
fn explicit_certificate_declares_a_witness_before_using_it() {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac","type Thing: axiom\ndefine f(x: Thing) -> Bool { axiom }\nlet ok: Bool = axiom\naxiom some { exists(x: Thing) { f(x) } }\naxiom lift(x: Thing) { f(x) implies ok }\ntheorem goal { ok }");
    let id = project.expect_ok("main");
    let node = project.get_env_by_id(id).unwrap().get_node_by_name("goal");
    let mut processor = project.try_prover_for_node(&node, false).unwrap();
    processor.try_set_goal(&node.goal().unwrap()).unwrap();
    assert_eq!(processor.verification_search(), Outcome::Success);
    let cert = processor.make_cert(&project, &node).unwrap();
    let lines = cert.proof.as_ref().unwrap();
    let declaration = lines.iter().position(|s| s.starts_with("let ")).unwrap();
    let application = lines.iter().position(|s| s.contains("function(")).unwrap();
    assert!(declaration < application);
    venticorn::checker::Checker::check_cert(&project, &node, &cert).unwrap();
}

#[test]
fn explicit_premise_distinguishes_repeated_and_independent_binders() {
    use venticorn::checker::Checker;
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "type Thing: axiom\nlet t: Thing = axiom\ndefine f(x: Thing, y: Thing) -> Bool { axiom }\naxiom diagonal(x: Thing) { f(x, x) }\ntheorem goal { f(t, t) }");
    let id = project.expect_ok("main");
    let node = project.get_env_by_id(id).unwrap().get_node_by_name("goal");
    let replay = |line: &str| Checker::check_refutation(&project, &node, &[line.to_string()]);
    let err = replay("function(x: Thing, y: Thing) { f(x, y) }(t, t)").unwrap_err();
    assert!(
        format!("{err:?}").contains("unknown universal premise"),
        "{err:?}"
    );
    replay("function(z: Thing) { f(z, z) }(t)").unwrap();
}

#[test]
fn imported_existential_uses_a_local_witness_for_the_goal() {
    let mut project = Project::new_mock();
    project.mock("/mock/facts.ac", "type Thing: axiom\ndefine f(x: Thing) -> Bool { axiom }\nlet ok: Bool = axiom\naxiom some { exists(x: Thing) { f(x) } }\naxiom lift(x: Thing) { f(x) implies ok }");
    project.mock(
        "/mock/main.ac",
        "import facts\nlet s0: Bool = axiom\ntheorem goal { facts.ok }",
    );
    let id = project.expect_ok("main");
    let node = project.get_env_by_id(id).unwrap().get_node_by_name("goal");
    let mut processor = project.try_prover_for_node(&node, false).unwrap();
    processor.try_set_goal(&node.goal().unwrap()).unwrap();
    assert_eq!(processor.verification_search(), Outcome::Success);
    let cert = processor.make_cert(&project, &node).unwrap();
    let lines = cert.proof.as_ref().unwrap();
    assert!(
        lines
            .iter()
            .any(|line| line.starts_with("let s1: facts.Thing")),
        "{cert:?}"
    );
    assert!(
        !lines.iter().any(|line| line.contains("facts.s1")),
        "{cert:?}"
    );
    venticorn::checker::Checker::check_cert(&project, &node, &cert).unwrap();
}

#[test]
fn test_prove_constrained_new_option_equations() {
    let text = r#"
    inductive Option[T] {
        none
        some(T)
    }

    structure Foo {
        value: Bool
    } constraint {
        value
    }

    theorem constraint_equation(b: Bool) { Foo.constraint(b) = b }
    theorem goal_some(b: Bool) {
        b implies exists(f: Foo) { Foo.new_option(b) = Option.some(f) }
    }
    theorem goal_some_value(b: Bool,f: Foo) {
        Foo.new_option(b) = Option.some(f) implies f.value = b
    }

    theorem goal_none(b: Bool) {
        not b implies Foo.new_option(b) = Option.none[Foo]
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_proving_with_polymorphic_destructuring() {
    let text = r#"
    type Int: axiom

    structure Rat {
        value: Int
    }

    inductive Option[T] {
        some(T)
        none
    }

    let i: Int = axiom
    let Option.some(rat_zero) = Option.some(Rat.new(i))

    theorem goal {
        rat_zero = Rat.new(i)
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_destructuring_constrained_new_option_retains_the_witness() {
    let text = r#"
    type Int: axiom

    let zero: Int = axiom
    let one: Int = axiom
    let is_reduced: (Int, Int) -> Bool = axiom

    axiom zero_one_is_reduced {
        is_reduced(zero, one)
    }

    inductive Option[T] {
        none
        some(T)
    }

    structure Rat {
        num: Int
        denom: Int
    } constraint {
        is_reduced(num, denom)
    }

    let Option.some(alt_zero) = Rat.new_option(zero, one)

    theorem alt_zero_num { alt_zero.num = zero }
    theorem alt_zero_is_selected {
        Option.some(alt_zero) = Rat.new_option(zero, one)
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_constrained_new_option_round_trips_valid_inputs() {
    let text = r#"
    type Int: axiom

    let zero: Int = axiom
    let one: Int = axiom
    let is_reduced: (Int, Int) -> Bool = axiom

    axiom zero_one_is_reduced {
        is_reduced(zero, one)
    }

    inductive Option[T] {
        none
        some(T)
    }

    structure Rat {
        num: Int
        denom: Int
    } constraint {
        is_reduced(num, denom)
    }

    theorem goal(r1: Rat) {
        Rat.new(r1.num, r1.denom) = r1 and is_reduced(r1.num, r1.denom)
    }
    theorem round_trip(r1: Rat) {
        Rat.new_option(r1.num, r1.denom) = Option.some(r1)
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_cannot_avoid_inhabitedness_through_resolution_with_concrete_uninhabited_type() {
    // This should be rejected: FiniteSet might be empty, so we cannot derive a
    // contradiction by instantiating forall(x: FiniteSet) clauses with an arbitrary witness.
    let text = r#"
    inductive Set {
        empty
    }

    let is_finite: Set -> Bool = axiom

    type FiniteSet: axiom
    let underlying_set: FiniteSet -> Set = axiom

    axiom finite_underlying(s: FiniteSet) {
        is_finite(underlying_set(s))
    }

    axiom all_equal(x: Set, y: Set) {
        x = y
    }

    theorem goal {
        is_finite(Set.empty)
    }
    "#;

    assert_eq!(prove_text(text, "goal"), Outcome::Exhausted);
    let inhabited = text.replace(
        "type FiniteSet: axiom",
        "type FiniteSet: axiom\nlet point: FiniteSet = axiom",
    );
    verify_succeeds(&inhabited);
}

#[test]
fn subgroup_witness_uses_the_goals_rigid_type() {
    verify_succeeds(
        r#"
        inductive Option[T] {
            none
            some(T)
        }

        typeclass G: Group {
            1: G
        }

        define subgroup_constraint[G: Group](contains: G -> Bool) -> Bool {
            contains(G.1)
        }

        define is_identity[G: Group](g: G) -> Bool {
            g = G.1
        }

        theorem identity_subgroup_constraint[G: Group] {
            subgroup_constraint(is_identity[G])
        }

        structure Subgroup[G: Group] {
            contains: G -> Bool
        } constraint {
            subgroup_constraint(contains)
        }

        let identity_subgroup[G: Group]: Subgroup[G] satisfy {
            Subgroup.new_option(is_identity[G]) = Option.some(identity_subgroup)
        }
        "#,
    );
}

#[test]
fn test_proving_with_let_satisfy_attribute() {
    let text = r#"
    inductive One {
        one
    }
    attributes One {
        let witness: One satisfy {
            witness = One.one
        }
    }
    theorem goal {
        One.witness = One.one
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_proving_with_function_satisfy_attribute() {
    let text = r#"
    inductive One {
        one
    }
    attributes One {
        let identity(a: Bool) -> b: Bool satisfy {
            b = a
        }
    }
    theorem goal(a: Bool) {
        One.identity(a) = a
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_semantics_of_let_satisfy_syntax() {
    let text = r#"
    type Nat: axiom
    let zero: Nat = axiom
    let one: Nat = axiom
    axiom zero_neq_one {
        zero != one
    }

    let witness: Nat satisfy {
        witness != one
    }

    theorem goal {
        witness != one
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_semantics_of_destructuring_unwrap_syntax() {
    let text = r#"
    type Nat: axiom

    inductive Option[T] {
        some(T)
        none
    }

    let n: Nat = axiom
    let wrapped = Option.some(n)
    let Option.some(unwrapped) = wrapped

    theorem goal {
        unwrapped = n
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_semantics_of_function_satisfy_syntax() {
    let text = r#"
    type Nat: axiom
    let zero: Nat = axiom
    let one: Nat = axiom
    axiom zero_neq_one {
        zero != one
    }

    let flip(a: Nat) -> b: Nat satisfy {
        a != b
    }

    theorem goal(a: Nat) {
        a != flip(a)
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_semantics_of_multivar_let_satisfy_syntax() {
    let text = r#"
    type Nat: axiom
    let zero: Nat = axiom
    let one: Nat = axiom
    axiom zero_neq_one {
        zero != one
    }

    let (x: Nat, y: Nat) satisfy {
        x != y
    }

    theorem goal {
        x != y
    }
    "#;
    verify_succeeds(text);
}

fn check_disjunction(text: &str, expected: bool) {
    use venticorn::builder::BuildStatus;
    let mut project = Project::new_mock();
    project.use_certs = true;
    project.mock("/mock/main.ac", text);
    let mut report = project.builder(|_| {});
    project.build(&mut report);
    assert_eq!(report.goals_done, 1);
    assert_eq!(report.certs_created, i32::from(expected));
    assert_eq!(
        report.status,
        if expected {
            BuildStatus::Good
        } else {
            BuildStatus::Warning
        }
    );
}

#[test]
fn test_complex_boolean() {
    let text = r#"
    let a: Bool = axiom
    let b: Bool = axiom
    let c: Bool = axiom
    let d: Bool = axiom

    axiom ax {
        (a and b) or (c and d)
    }

    theorem goal {
        (a and b) or (c and d)
    }
    "#;
    check_disjunction(text, true);
    let altered = text.replacen("(a and b) or (c and d)", "(a and b) or c", 1);
    check_disjunction(&altered, false);
}

#[test]
fn test_exists_disjunction_same_as_axiom() {
    let text = r#"
    type Nat: axiom
    let f: Nat -> Bool = axiom
    let g: Nat -> Bool = axiom
    let h: Nat -> Bool = axiom
    let i: Nat -> Bool = axiom

    axiom ax {
        exists(x: Nat) {
            (f(x) and g(x)) or (h(x) and i(x))
        }
    }

    theorem goal {
        exists(x: Nat) {
            (f(x) and g(x)) or (h(x) and i(x))
        }
    }
    "#;
    check_disjunction(text, true);
}

#[test]
fn a_later_axiom_cannot_discharge_an_earlier_constraint() {
    let text = r#"
    type Nat: axiom
    let zero: Nat = axiom
    let foo: Nat -> Bool = axiom

    inductive Option[T] {
        some(T)
        none
    }

    structure FooNat {
        n: Nat
    } constraint {
        foo(n)
    }

    axiom foo_zero {
        foo(zero)
    }

    let Option.some(bar) = FooNat.new_option(zero)
    "#;
    verify_fails(text);
}

#[test]
fn test_unwrapping_new_option() {
    let text = r#"
    type Nat: axiom
    let zero: Nat = axiom
    let foo: Nat -> Bool = axiom

    inductive Option[T] {
        some(T)
        none
    }

    axiom foo_zero { foo(zero) }

    structure FooNat {
        n: Nat
    } constraint {
        foo(n)
    }

    let Option.some(bar) = FooNat.new_option(zero)
    theorem projected { bar.n = zero }
    "#;
    verify_succeeds(text);
}

#[test]
fn a_possibly_empty_list_does_not_supply_an_element() {
    let source = r#"
        inductive Chain[T] {
            nil
            cons(T, Chain[T])
        }

        theorem extract[T](list: Chain[T]) {
            exists(head: T, tail: Chain[T]) {
                Chain.cons(head, tail) = list or Chain.nil[T] = list
            }
        }
    "#;
    // For empty T, nil exists but the pair of witnesses does not.
    verify_fails(source);
    verify_succeeds(&source.replace("(list: Chain[T])", "(list: Chain[T], item: T)"));
    verify_succeeds(&source.replace("exists(head:", "list != Chain.nil[T] implies exists(head:"));
}

#[test]
fn denying_an_inhabitant_of_an_abstract_type_does_not_prove_false() {
    verify_fails(
        r#"
        type Thing: axiom
        axiom empty { not exists(x: Thing) { true } }
        theorem goal { false }
    "#,
    );
    verify_succeeds(
        r#"
        type Thing: axiom
        let item: Thing = axiom
        let p: Thing -> Bool = axiom
        axiom none { not exists(x: Thing) { p(x) } }
        theorem goal { not p(item) }
    "#,
    );
}

#[test]
fn chained_implication_into_exists_conjunction() {
    assert_eq!(prove_text(CHAINED_WITNESSES, "goal"), Outcome::Success);
}

const CHAINED_WITNESSES: &str = r#"
            type Foo: axiom
            let f: Foo -> Bool = axiom
            let g: Foo -> Bool = axiom
            let h1: (Foo, Foo) -> Bool = axiom
            let h2: (Foo, Foo) -> Bool = axiom

            axiom axiom1(x: Foo) {
                f(x) implies g(x)
            }

            axiom axiom2(x: Foo) {
                g(x) implies exists(y: Foo, z: Foo) { h1(x, y) and h2(y, z) }
            }

            theorem goal(a: Foo) {
                f(a) implies exists(y: Foo, z: Foo) { h1(a, y) and h2(y, z) }
            }
        "#;

#[test]
fn chained_witnesses_survive_concrete_and_serialized_replay() {
    let mut p = Project::new_mock();
    p.mock("/mock/main.ac", CHAINED_WITNESSES);
    check_proof_and_certificate(&mut p, "main", "goal");
}

#[test]
fn test_finding_implied_exists() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
            type Foo: axiom
            let b: Foo = axiom
            let foo: Foo -> Bool = axiom
            let bar: (Foo, Foo) -> Bool = axiom
            let qux: Foo -> Foo = axiom

            axiom foo_implies_exists(a: Foo) {
                foo(a) implies exists(i: Foo, j: Foo) {
                    bar(i, j) and bar(j, a) and qux(i) = qux(j)
                }
            }

            axiom foo_b {
                foo(b)
            }

            theorem goal {
                exists (i: Foo, j: Foo) {
                    bar(i, j) and bar(j, b) and qux(i) = qux(j)
                }
            }
            "#,
    );
    check_proof_and_certificate(&mut p, "main", "goal");
}

#[test]
fn a_constant_function_with_an_explicit_example_replays() {
    let text = r#"
    define is_constant[T, U](f: T -> U) -> Bool {
        exists(y: U) { forall(x: T) { f(x) = y } }
    }
    type Foo: axiom
    type Bar: axiom
    let g: Foo -> Bar = axiom
    let y: Bar = axiom
    axiom g_is_y(x: Foo) { g(x) = y }
    theorem goal { is_constant(g) } by {
        forall(x: Foo) { g(x) = y }
        exists(y0: Bar) { forall(x: Foo) { g(x) = y0 } }
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn pointwise_equality_of_binary_functions_replays() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        r#"
        type Nat: axiom
        let f: (Nat, Nat) -> Nat = axiom
        let g: (Nat, Nat) -> Nat = axiom

        axiom results_equal(a: Nat, b: Nat) {
            f(a, b) = g(a, b)
        }

        theorem goal {
            f = g
        }
        "#,
    );

    check_proof_and_certificate(&mut p, "main", "goal");
}
