use venticorn::module::ModuleId;
use venticorn::statement::Statement;

#[test]
fn generic_structure_syntax_round_trips() {
    let source = "structure Pair<T, U> {\n    first: T\n    second: U\n}";
    let formatted = Statement::parse_str(source).unwrap().to_string();
    assert_eq!(
        Statement::parse_str(&formatted).unwrap().to_string(),
        formatted
    );
    assert!(formatted.contains("Pair[T, U]"));
    for source in [
        "structure Pair<> { first: Bool }",
        "structure Pair<T,> { first: T }",
        "structure Pair<T U> { first: T }",
    ] {
        assert!(Statement::parse_str(source).is_err(), "{source}");
    }
}

#[test]
fn proof_scope_generalizes_only_its_declared_parameters() {
    use venticorn::acorn_type::AcornType;
    use venticorn::acorn_value::AcornValue;
    let outer = AcornType::Arbitrary(venticorn::acorn_type::TypeParam {
        name: "Outer".into(),
        typeclass: None,
    });
    let inner = AcornType::Arbitrary(venticorn::acorn_type::TypeParam {
        name: "Inner".into(),
        typeclass: None,
    });
    let value = AcornValue::ForAll(
        vec![outer.clone(), inner.clone()],
        Box::new(AcornValue::Bool(true)),
    );
    let exported = value.parametrize(ModuleId(10), &["Inner".into()]);
    assert_eq!(
        exported,
        AcornValue::ForAll(
            vec![
                outer,
                AcornType::Variable(venticorn::acorn_type::TypeParam {
                    name: "Inner".into(),
                    typeclass: None
                })
            ],
            Box::new(AcornValue::Bool(true))
        )
    );
    let mut env = venticorn::environment::Environment::new_test();
    env.add("theorem reflexive<T>(value: T) { value = value } by { value = value }");
    assert!(!env.bindings.has_type_name("T"));
}

#[test]
fn generic_class_syntax_round_trips() {
    let source = "class Pair<T, U> {\n    define swap(self) -> Pair<U, T> { Pair.new(self.second, self.first) }\n}";
    let formatted = Statement::parse_str(source).unwrap().to_string();
    assert_eq!(
        Statement::parse_str(&formatted).unwrap().to_string(),
        formatted
    );
    assert!(formatted.contains("Pair[T, U]"));
}

#[test]
fn square_type_arguments_resolve_in_declarations_and_explicit_calls() {
    let mut env = venticorn::environment::Environment::new_test();
    env.add("define id[T](x: T) -> T { x }");
    env.add("let answer: Bool = id[Bool](true)");
    env.add("theorem refl[T](x:T) { id[T](x) = x }");
    env.bad("let bad: Bool = id[Bool, Bool](true)");
    env.bad("define bad[T>(x:T) -> T { x }");
}

#[test]
fn legacy_type_arguments_generate_unambiguous_square_specialization() {
    let mut env = venticorn::environment::Environment::new_test();
    env.add("let witness<T>: T = axiom");
    let p = venticorn::project::Project::new_mock();
    let eval = |text| {
        env.bindings
            .evaluate_value(
                &venticorn::expression::Expression::expect_value(text),
                None,
                &p,
            )
            .unwrap()
    };
    let v = eval("witness<Bool>");
    let code = env.bindings.value_to_code(&v).unwrap();
    assert_eq!(code, "witness[Bool]");
    assert_eq!(v, eval(&code));
}

#[test]
fn type_and_value_parameters_round_trip_with_their_annotations() {
    for text in [
        "structure Fin[n: Nat] {\n value: Nat\n} constraint { value < n }",
        "structure Vector[T, n: Nat] {\n data: T\n}",
        "theorem goal[T, n: Nat](x: T) { x = x }",
        "define append[T, m: Nat, n: Nat](a: T, b: T) -> T { a }",
    ] {
        let printed = Statement::parse_str(text).unwrap().to_string();
        assert!(printed.contains("n: Nat"), "{printed}");
        assert_eq!(Statement::parse_str(&printed).unwrap().to_string(), printed);
    }
}

#[test]
fn parameterized_aliases_preserve_the_binder_list() {
    for text in [
        "type Box[T]: axiom",
        "type Pred[T]: T -> Bool",
        "type Diagonal[T]: Pair[T, T]",
    ] {
        let printed = Statement::parse_str(text).unwrap().to_string();
        assert_eq!(printed, text);
    }
}

#[test]
fn multiline_parameters_may_start_after_the_opening_parenthesis() {
    let source = "theorem compose[A, B](\n x: A,\n f: A -> B\n) { f(x) = f(x) }";
    let formatted = Statement::parse_str(source).unwrap().to_string();
    assert_eq!(
        Statement::parse_str(&formatted).unwrap().to_string(),
        formatted
    );
    assert!(Statement::parse_str("theorem missing(\n) { true }").is_err());
}
