// Modified for Venticorn.
use super::*;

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
    assert_eq!(lines.iter().filter(|s| s.starts_with("let ")).count(), 1);
    let mut reordered = lines.clone();
    reordered.swap(declaration, application);
    assert!(venticorn::checker::Checker::check_refutation(&project, &node, &reordered).is_err());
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
