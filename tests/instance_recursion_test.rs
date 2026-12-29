use venticorn::acorn_type::Typeclass;
use venticorn::environment::Environment;
use venticorn::project::Project;
use venticorn::statement::Statement;

#[test]
fn unpublished_instance_members_cannot_recurse_or_escape() {
    let setup = "typeclass T: Walk {\n walk: T -> T\n}\ninductive Nat {\n zero\n suc(Nat)\n}\ndefine apply(f: Nat -> Nat, n: Nat) -> Nat { f(n) }";
    for (body, expected) in [
        (
            "match self { Nat.zero { Nat.zero } Nat.suc(pred) { Nat.Walk.walk(pred) } }",
            "Nat has no member named 'Walk'",
        ),
        ("Nat.Walk.walk(self)", "Nat has no member named 'Walk'"),
        (
            "apply(Nat.Walk.walk, self)",
            "Nat has no member named 'Walk'",
        ),
        ("Walk.walk<Nat>(self)", "termination checker"),
        ("apply(Walk.walk[Nat], self)", "termination checker"),
    ] {
        let mut env = Environment::new_test();
        env.add(setup);
        let class = Typeclass {
            module_id: env.module_id,
            name: "Walk".into(),
        };
        let nodes = env.nodes.len();
        let line = env.last_line();
        let scope = env.bindings.proof_scope().clone();
        let statement = Statement::parse_str(&format!(
            "instance Nat: Walk {{\n define walk(self) -> Nat {{ {body} }}\n}}"
        ))
        .unwrap();
        let error = env
            .add_statement(&mut Project::new_mock(), &statement)
            .unwrap_err();
        assert!(error.message().contains(expected), "{body}: {error}");
        assert_eq!(env.nodes.len(), nodes);
        assert_eq!(env.last_line(), line);
        assert_eq!(env.bindings.proof_scope(), &scope);
        assert!(!env.bindings.name_in_use("Nat.Walk.walk"));
        assert!(!env
            .bindings
            .proof_scope()
            .has_membership(env.module_id, "Nat", &class));
        env.add("instance Nat: Walk {\n define walk(self) -> Nat { self }\n}");
        assert!(env
            .bindings
            .proof_scope()
            .has_membership(env.module_id, "Nat", &class));
        assert!(env.bindings.get_constant_value("Nat.Walk.walk").is_some());
    }
}

#[test]
fn a_decreasing_call_uses_the_instance_identity_only_within_its_body() {
    let mut env = Environment::new_test();
    env.add("typeclass T: Walk {\n walk: T -> T\n}\ninductive Nat {\n zero\n suc(Nat)\n}");
    env.bad("instance Nat: Walk {\n define walk(self) -> Nat { walk(self) }\n}");
    assert!(!env.bindings.name_in_use("walk"));
    env.add("instance Nat: Walk {\n define walk(self) -> Nat {\n match self {\n Nat.zero { Nat.zero }\n Nat.suc(pred) { Nat.suc(walk(pred)) }\n }\n }\n}");
    assert!(!env.bindings.name_in_use("walk"));
    env.add("theorem base { Nat.zero.walk = Nat.zero }");
    env.add("theorem step(n: Nat) { Nat.suc(n).walk = Nat.suc(n.walk) }");
    env.bad("theorem escaped { walk(Nat.zero) = Nat.zero }");
}

#[test]
fn explicit_class_calls_are_recursive_only_for_the_pending_member() {
    let mut env = Environment::new_test();
    env.add("typeclass T: Walk {\n walk: T -> T\n}\ninductive Nat {\n zero\n suc(Nat)\n}");
    env.add("typeclass T: Other {\n walk: T -> T\n}");
    env.bad("instance Nat: Walk {\n define walk(self) -> Nat { Other.walk[Nat](self) }\n}");
    env.add("instance Nat: Walk {\n define walk(self) -> Nat {\n match self {\n Nat.zero { Nat.zero }\n Nat.suc(pred) { Walk.walk[Nat](pred) }\n }\n }\n}");
    env.add("theorem step(n: Nat) { Walk.walk[Nat](Nat.suc(n)) = Walk.walk[Nat](n) }");
    env.bad("theorem escaped { Other.walk[Nat](Nat.zero) = Nat.zero }");
}

#[test]
fn an_explicit_call_can_use_only_an_earlier_method_of_this_instance() {
    let mut env = Environment::new_test();
    env.add(
        "inductive State {\n only\n}\ntypeclass T: Paint {\n red: T -> Bool\n blue: T -> Bool\n}",
    );
    env.add("typeclass T: Other {\n red: T -> Bool\n}");
    env.bad("instance State: Paint {\n define blue(self) -> Bool { Paint.red[State](self) }\n define red(self) -> Bool { true }\n}");
    env.bad("instance State: Paint {\n define red(self) -> Bool { true }\n define blue(self) -> Bool { Other.red[State](self) }\n}");
    env.add("instance State: Paint {\n define red(self) -> Bool { true }\n define blue(self) -> Bool { Paint.red[State](self) }\n}");
    env.add("theorem agrees(s: State) { s.red = s.blue }");
}
