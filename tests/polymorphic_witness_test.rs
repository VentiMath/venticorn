// Modified for Venticorn. Verify existence and subsequent concrete use together.
use venticorn::builder::BuildStatus;
use venticorn::project::Project;

fn check(source: &str) -> BuildStatus {
    let mut p = Project::new_mock();
    p.mock("/mock/main.ac", source);
    p.expect_ok("main");
    p.sync_build_report().status
}

#[test]
fn chooses_an_empty_list_at_each_type() {
    assert_eq!(
        check(
            r#"
        inductive List[T] {
            nil
            cons(T, List[T])
        }
        let witness[T]: List[T] satisfy { witness = List.nil[T] }
        let bool_witness: List[Bool] = witness[Bool]
        theorem test_witness { bool_witness = List.nil[Bool] }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn chooses_the_input_in_a_rigid_scope() {
    assert_eq!(
        check(
            r#"
        let identity[T](x: T) -> r: T satisfy { r = x }
        let bool_id: Bool = identity[Bool](true)
        theorem test_identity { bool_id = true }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn a_witness_cannot_prove_its_own_existence() {
    assert_eq!(
        check("let impossible[T](x: T) -> r: T satisfy { r != r }"),
        BuildStatus::Warning
    );
    assert_eq!(
        check("let impossible[T]: T satisfy { impossible != impossible }"),
        BuildStatus::Warning
    );
}

#[test]
fn cannot_choose_an_element_of_an_arbitrary_type() {
    assert_eq!(
        check(
            r#"
        let inhabitant[T]: T satisfy {
            true
        }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn a_bound_argument_can_supply_an_element() {
    assert_eq!(
        check(
            r#"
        let choose[T](x: T) -> r: T satisfy { true }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn reflexivity_does_not_supply_a_value() {
    assert_eq!(
        check(
            r#"
        let inhabitant[T]: T satisfy {
            inhabitant = inhabitant
        }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn a_constant_predicate_does_not_supply_a_value() {
    assert_eq!(
        check(
            r#"
        define const_true[T](x: T) -> Bool {
            true
        }

        let inhabitant[T]: T satisfy {
            const_true(inhabitant)
        }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn opposing_universals_do_not_imply_existence() {
    assert_eq!(
        check(
            r#"
        define pred[T](x: T) -> Bool { axiom }
        axiom positive[T](x: T) { pred(x) }
        axiom negative[T](x: T) { not pred(x) }
        let impossible[T]: T satisfy { pred(impossible) }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn a_class_constant_supplies_a_value() {
    assert_eq!(
        check(
            r#"
        typeclass P: Pointed {
            point: P
        }

        let inhabitant[P: Pointed]: P satisfy {
            true
        }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn a_method_requiring_an_input_does_not_supply_a_value() {
    assert_eq!(
        check(
            r#"
        typeclass P: Pointed {
            point: P -> P
        }

        let inhabitant[P: Pointed]: P satisfy {
            true
        }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn a_derived_class_inherits_a_point() {
    assert_eq!(
        check(
            r#"
        typeclass P: Pointed {
            point: P
        }

        typeclass Q: Qux extends Pointed {
            foo: Q -> Bool
        }

        let inhabitant[Q: Qux]: Q satisfy {
            true
        }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn an_unrelated_bound_cannot_borrow_a_point() {
    assert_eq!(
        check(
            r#"
        typeclass P: Pointed {
            point: P
        }

        typeclass Q: Qux {
            foo: Q -> Bool
        }

        let inhabitant[Q: Qux]: Q satisfy {
            true
        }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn a_constant_function_needs_no_domain_element() {
    assert_eq!(
        check(
            r#"
        typeclass P: Pointed {
            point: P
        }

        let inhabitant[P: Pointed, Q]: Q -> P satisfy {
            true
        }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn a_point_in_the_domain_does_not_supply_the_result() {
    assert_eq!(
        check(
            r#"
        typeclass P: Pointed {
            point: P
        }

        let inhabitant[P: Pointed, Q]: P -> Q satisfy {
            true
        }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn a_boolean_result_is_always_available() {
    assert_eq!(
        check(
            r#"
        let witness[T]: T -> Bool satisfy { true }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn identity_supplies_a_function_without_a_point() {
    assert_eq!(
        check(
            r#"
        let inhabitant[T]: T -> T satisfy {
            true
        }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn projection_can_select_a_later_argument() {
    assert_eq!(
        check(
            r#"
        let project[T, U]: (T, U) -> U satisfy { true }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn projection_cannot_change_the_result_type() {
    assert_eq!(
        check(
            r#"
        let project[T, U, V]: (T, U) -> V satisfy { true }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn a_nullary_constructor_works_without_specializing_the_family() {
    assert_eq!(
        check(
            r#"
        inductive List[T] {
            cons(List[T])
            nil
        }
        let inhabitant[T]: List[T] satisfy {
            true
        }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn a_constructor_requiring_a_value_is_not_a_default() {
    assert_eq!(
        check(
            r#"
        inductive Boxed[T] {
            wrap(T)
        }
        let witness[T]: Boxed[T] satisfy { true }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn a_named_existence_test_does_not_inhabit_all_types() {
    assert_eq!(
        check(
            r#"
        let inhabited[T]: Bool = exists(x: T) { true }
        theorem all_inhabited[T] { inhabited[T] }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn a_named_existence_test_can_use_a_parameter() {
    assert_eq!(
        check(
            r#"
        let inhabited[T]: Bool = exists(x: T) { true }
        theorem inhabited_here[T](a: T) { inhabited[T] }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn an_outer_binder_supplies_a_local_value() {
    assert_eq!(
        check(
            r#"
        theorem choose[T] { forall(x: T) { exists(y: T) { x = y } } }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn a_local_value_cannot_inhabit_an_unrelated_type() {
    assert_eq!(
        check(
            r#"
        theorem choose[T, U] { forall(x: T) { exists(y: U) { true } } }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn specialize_a_predicate_in_a_rigid_scope() {
    assert_eq!(
        check(
            r#"
        define foo[T](x: T) -> Bool {
            axiom
        }

        axiom always_foo[T](x: T) {
            foo(x)
        }

        theorem goal[T](a: T) {
            foo(a)
        }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn specialize_a_class_member_under_a_differently_named_bound() {
    assert_eq!(
        check(
            r#"
        typeclass F: Foo {
            foo: F -> Bool
        }

        axiom always_foo[F: Foo](x: F) {
            x.foo
        }

        theorem goal[G: Foo](a: G) {
            a.foo
        }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn a_universal_can_still_be_used_at_a_specific_value() {
    assert_eq!(
        check(
            r#"
        define pred[T](x: T) -> Bool { axiom }
        axiom all[T](x: T) { pred(x) }
        theorem goal[T](a: T) { exists(y: T) { pred(y) } }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn a_universal_predicate_cannot_establish_its_own_domain() {
    assert_eq!(
        check(
            r#"
        define pred[T](x: T) -> Bool { axiom }
        axiom all[T](x: T) { pred(x) }
        theorem goal[T] { exists(y: T) { pred(y) } }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn inconsistent_universals_cannot_witness_an_empty_type() {
    assert_eq!(
        check(
            r#"
        define pred[T](x: T) -> Bool { axiom }
        axiom neg[T](x: T) { not pred(x) }
        theorem goal[T] { exists(y: T) { not pred(y) } }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn equality_of_two_unspecialized_identity_functions() {
    assert_eq!(
        check(
            r#"
        define left_id[T](x: T) -> T { x }
        define right_id[T](x: T) -> T { x }
        theorem goal[T] { left_id[T] = right_id[T] }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn conditional_lambda_captures_a_counter_and_its_key() {
    assert_eq!(
        check(
            r#"
        type Nat: axiom
        let zero: Nat = axiom
        let suc: Nat -> Nat = axiom

        structure Counter {
            count: Bool -> Nat
        }

        define increment(counter: Counter, item: Bool) -> Counter {
            Counter.new(function(x: Bool) {
                if x = item {
                    suc(counter.count(x))
                } else {
                    counter.count(x)
                }
            })
        }

        let c: Counter = axiom

        // Verify the increment function can be used
        theorem goal {
            increment(c, true).count(true) = suc(c.count(true))
        }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn a_type_parameter_is_not_a_value_for_a_witness() {
    assert_eq!(
        check(
            r#"
        theorem missing[T] { exists(x: T) { x = x } }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn a_witness_can_use_a_value_from_its_own_parameter() {
    assert_eq!(
        check(
            r#"
        theorem supplied[T, U](a: T, b: U) { exists(x: U) { x = b } }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn a_local_existence_proof_does_not_escape_its_type_scope() {
    assert_eq!(
        check(
            r#"
    let inhabited[T]: Bool = exists(x: T) { true }
    theorem local[T](a: T) { inhabited[T] }
    theorem independent[T] { inhabited[T] }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn complementary_predicates_cannot_discharge_an_empty_domain() {
    assert_eq!(
        check(
            r#"
    let foo[T]: Bool = axiom
    let bar[T]: T -> Bool = axiom

    axiom ax1[T](x: T) {
        bar(x) implies foo[T]
    }

    axiom ax2[T](x: T) {
        not bar(x) implies foo[T]
    }

    theorem goal[T] {
        foo[T]
    }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn excluded_middle_inside_an_existential_still_needs_an_element() {
    assert_eq!(
        check(
            r#"
    theorem bar_or_not_bar[T](bar: T -> Bool) {
        exists(x: T) {
            bar(x) or not bar(x)
        }
    }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn a_function_input_is_not_an_inhabitant_of_its_domain() {
    assert_eq!(
        check(
            r#"
    theorem goal[T](test: T -> Bool) { exists(x: T) { true } }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn a_function_result_supplies_a_witness_given_its_input() {
    assert_eq!(
        check(
            r#"
    theorem goal[T](f: Bool -> T) { exists(x: T) { x = f(true) } }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn a_resolution_can_eliminate_a_supplied_domain() {
    assert_eq!(
        check(
            r#"
    let foo[T]: Bool = axiom
    let bar[T]: T -> Bool = axiom

    axiom ax1[T](x: T) {
        bar(x) implies foo[T]
    }

    axiom ax2[T](x: T) {
        not bar(x) implies foo[T]
    }

    theorem goal[T](a: T) {
        foo[T]
    }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn an_unrelated_witness_cannot_discharge_resolution() {
    assert_eq!(
        check(
            r#"
    let foo[T]: Bool = axiom
    let bar[T]: T -> Bool = axiom

    axiom ax1[T](x: T) {
        bar(x) implies foo[T]
    }

    axiom ax2[T](x: T) {
        not bar(x) implies foo[T]
    }

    theorem goal[T, U](u: U) {
        foo[T]
    }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn equality_resolution_cannot_drop_two_uninhabited_arguments() {
    assert_eq!(
        check(
            r#"
    let done[T]: Bool = axiom
    let pair[T]: (T, T) -> Bool = axiom
    axiom premise[T](x: T, y: T) { pair(x, y) != pair(y, x) or done[T] }
    theorem goal[T] { done[T] }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn one_live_witness_cannot_cover_an_unused_quantifier_of_another_type() {
    assert_eq!(
        check(
            r#"
    theorem goal[T, U](a: T) { exists(x: T, y: U) { x = a } }
    "#
        ),
        BuildStatus::Warning
    );
}

#[test]
fn both_quantified_types_have_values_in_the_current_scope() {
    assert_eq!(
        check(
            r#"
    theorem goal[T, U](a: T, b: U) { exists(x: T, y: U) { x = a } }
    "#
        ),
        BuildStatus::Good
    );
}

#[test]
fn generic_witness_obligations_are_concrete_before_search() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        r#"
 typeclass G: GroupLike {
     unit: G
 }
 let identity[G: GroupLike]: G satisfy { identity = G.unit }
 "#,
    );
    let id = project.expect_ok("main");
    let env = project.get_env_by_id(id).unwrap();
    let goals = env.iter_goals().collect::<Vec<_>>();
    assert_eq!(goals.len(), 1);
    let goal = goals[0].goal_context().unwrap();
    assert!(!goal.has_generic());
    assert!(goal.proposition.params.is_empty());
    assert_eq!(project.sync_build_report().status, BuildStatus::Good);
}

#[test]
fn source_witnesses_in_a_universal_block_keep_their_parameter() {
    assert_eq!(
        check(
            r#"
        type Nat: axiom
        let p: (Nat, Nat) -> Bool = axiom

        theorem goal {
            forall(big_n: Nat) {
                exists(m: Nat) {
                    p(big_n, m)
                }
            }
            implies
            forall(big_n: Nat) {
                exists(m: Nat) {
                    p(big_n, m)
                }
            }
        } by {
            forall(big_n: Nat) {
                let m: Nat satisfy {
                    p(big_n, m)
                }

                p(big_n, m)
            }
        }
    "#
        ),
        BuildStatus::Good
    );
}
