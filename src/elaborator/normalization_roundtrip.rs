use super::*;
use crate::{
    code_generator::CodeGenerator,
    elaborator::to_term::{normalize_term, to_term},
    evaluator::Evaluator,
    expression::Expression,
    project::Project,
};

fn check_round_trips(declarations: &str, names: &[&str], terms: &[&str], clauses: &[&str]) {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", declarations);
    let id = project.expect_ok("main");
    let env = project.get_env_by_id(id).unwrap();
    let evaluator = Evaluator::new(&env.bindings, &project);
    let parse = |s: &str| {
        evaluator
            .evaluate_value(&Expression::parse_value_string(s).unwrap(), None)
            .unwrap_or_else(|err| panic!("{s}: {err:?}"))
    };
    let mut n = KernelContext::new();
    for name in names {
        n.term_from_value(&parse(name), false).unwrap();
    }
    let render = |v: &AcornValue| CodeGenerator::new(&env.bindings).value_to_code(v).unwrap();
    for text in terms {
        let original = parse(text);
        let lower = |v: &AcornValue| normalize_term(&to_term(v).unwrap()).unwrap();
        let term = lower(&original);
        assert_eq!(term.get_type(), original.get_type(), "{text}");
        term.validate().unwrap();
        assert_eq!(lower(&term), term, "term changed on a second pass: {text}");
        let code = render(&term);
        assert_eq!(lower(&parse(&code)), term, "{text} -> {code}");
    }
    for text in clauses {
        let clause = n.lower_clause(&parse(text)).unwrap();
        assert!(clause.is_normalized(), "noncanonical clause: {text}");
        assert_eq!(
            clause.normalized(),
            clause,
            "clause changed on a second pass: {text}"
        );
        let value = n.quote_clause(&clause);
        value.validate().unwrap();
        let code = render(&value);
        assert_eq!(
            n.lower_clause(&parse(&code)).unwrap(),
            clause,
            "{text} -> {code}"
        );
    }
}

#[test]
fn typed_terms_and_single_clauses_round_trip_through_source() {
    check_round_trips(
        "type Item: axiom\nlet a: Item = axiom\nlet p: Item -> Bool = axiom\nlet f: (Item, Item) -> Item = axiom",
        &["a","p","f"],
        &["function(x: Item) { f(x, a) }", "p(f(a, a))", "function(x: Item) { x != a }",
          "function(x: Item) { forall(y: Item) { f(y, x) = x } }"],
        &["false", "p(a)", "not p(a) or p(f(a,a))",
          "forall(x: Item, y: Item) { f(y,x) != a or p(x) }"],
    );
}

#[test]
fn source_type_parameters_keep_their_order_across_specialization() {
    check_round_trips(
        "type Alpha: axiom\ntype Beta: axiom\nlet a: Alpha = axiom\nlet b: Beta = axiom\ndefine left[X, Y](x: X, y: Y) -> X { x }",
        &["a","b","left[Alpha, Beta]","left[Beta, Alpha]"],
        &["left[Alpha, Beta](a, b)", "left[Beta, Alpha](b, a)"],
        &["left[Alpha, Beta](a,b) = a","left[Beta, Alpha](b,a) = b"],
    );
}

#[test]
fn normalize_higher_order_terms_and_false_disjuncts() {
    check_round_trips(
        "let p: Bool = axiom\nlet q: Bool = axiom",
        &["p", "q"],
        &[
            "function(x: Bool) { (and)(x) }",
            "function(x: Bool) { (=)(x) }",
            "function(x: Bool) { if x { p } else { q } }",
            "function(x: Bool) { function(y: Bool) { x or y } }",
        ],
        &["p or false", "false or q", "false or false", "not p or q"],
    );
}
