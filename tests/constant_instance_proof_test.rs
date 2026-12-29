// Modified for Venticorn: retain type and binder identity when generic constants are instantiated.
use venticorn::project::Project;
use venticorn::prover::{Outcome, Prover};

fn prove_all(source: &str) -> Vec<Outcome> {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", source);
    let id = project.expect_ok("main");
    let env = project.get_env_by_id(id).unwrap();
    let mut outcomes = Vec::new();
    for node in env.iter_goals() {
        let context = node.goal_context().unwrap();
        context.value().validate().unwrap();
        let mut prover = Prover::new(&project, false);
        for fact in node.usable_facts(&project) {
            fact.as_proposition().unwrap().value.validate().unwrap();
            prover.add_fact(fact);
        }
        prover.set_goal(&context);
        let outcome = prover.quick_verification_search();
        assert!(
            !matches!(outcome, Outcome::Error(_)),
            "{:?}\n{}",
            prover.error(),
            source
        );
        outcomes.push(outcome);
    }
    outcomes
}

#[test]
fn nested_generic_calls_preserve_argument_types_across_instances() {
    let declarations = r#"
        inductive Nat {
            zero
            suc(Nat)
        }
        define first<T>(left: T, right: Bool) -> T { left }
        define swapped<T>(left: Bool, right: T) -> T { first(right, left) }
        define nested<T>(left: Bool, right: T) -> T { swapped(left, right) }
    "#;
    for goal in [
        "theorem goal { nested(true, Nat.zero) = Nat.zero }",
        "theorem goal { nested(true, true) = true }",
    ] {
        let outcomes = prove_all(&format!("{declarations}\n{goal}"));
        assert!(!outcomes.is_empty());
        assert!(outcomes.iter().all(|outcome| *outcome == Outcome::Success));
    }
    assert_eq!(
        prove_all(&format!(
            "{declarations}\ntheorem goal {{ nested(true, Nat.zero) = Nat.zero.suc }}"
        )),
        vec![Outcome::Exhausted]
    );
}

#[test]
fn generic_citations_keep_nested_quantifier_bindings() {
    let declarations = r#"
        theorem reflexive<T>(value: T) { value = value }
        theorem lifted<T>(outer: T, other: Bool) {
            forall(inner: Bool) { inner = inner and outer = outer }
        } by {
            forall(inner: Bool) {
                reflexive(inner)
                reflexive(outer)
            }
        }
    "#;
    let proof = "by { forall(flag: Bool) { lifted(flag, false) } }";
    let outcomes = prove_all(&format!("{declarations}\ntheorem goal {{ true }} {proof}"));
    assert!(!outcomes.is_empty());
    assert!(outcomes.iter().all(|outcome| *outcome == Outcome::Success));
    let outcomes = prove_all(&format!(
        "{declarations}\ntheorem goal {{ true = false }} {proof}"
    ));
    assert_eq!(outcomes.last(), Some(&Outcome::Exhausted));
    assert!(outcomes[..outcomes.len() - 1]
        .iter()
        .all(|outcome| *outcome == Outcome::Success));
}

#[test]
fn embedded_theorem_calls_are_not_implicit_evidence() {
    let outcomes = prove_all(
        r#"
        theorem reflexive<T>(value: T) { value = value }
        theorem goal<T>(outer: T) { outer = outer } by {
            (forall(inner: Bool) { reflexive(inner) and reflexive(outer) })
        }
    "#,
    );
    assert_eq!(
        outcomes,
        [Outcome::Success, Outcome::Exhausted, Outcome::Success]
    );
}

#[test]
fn a_cited_declaration_preserves_its_outer_argument_under_a_new_binder() {
    let source = r#"
        theorem same<T>(outer: T) {
            forall(flag: Bool) { outer = outer and flag = flag }
        }
        theorem relay<T>(other: Bool, outer: T) { same(outer) }
    "#;
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", source);
    let id = project.expect_ok("main");
    let env = project.get_env_by_id(id).unwrap();
    let claim = &env.nodes.last().unwrap().proposition().unwrap().value;
    claim.validate().unwrap();
    assert_eq!(
        claim.to_string(),
        "forall(x0: Bool, x1: T) { forall(x2: Bool) { ((x1 = x1) and (x2 = x2)) } }"
    );
}
