// Modified for Venticorn.
//! Decode proof statements in the lexical scope of the selected goal.
use super::Certificate;
use crate::{
    acorn_type::AcornType, acorn_value::AcornValue, binding_map::BindingMap, checker::CheckError,
    kernel::certificate_step::ParsedStep, project::Project,
};
use std::borrow::Cow;
// Certificate code may declare a top-level existential witness. A
// nested declaration would require its own proof tree and lexical scope.
fn parse_certificate_line(code: &str) -> Result<crate::statement::Statement, CheckError> {
    use crate::token::{Token, TokenType};
    let tokens = Token::scan(code);
    let mut at_start = true;
    for t in &tokens {
        if t.token_type == TokenType::NewLine {
            continue;
        }
        if !at_start && t.token_type == TokenType::Let {
            return Err(CheckError::Unsupported(
                "nested let in a certificate".into(),
            ));
        }
        at_start = false;
    }
    Ok(crate::statement::Statement::parse_single(tokens, true)?)
}

impl Certificate {
    pub(crate) fn witness_declaration(
        declaration: &crate::statement::VariableSatisfyStatement,
        project: &Project,
        bindings: &BindingMap,
        premises: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<(Vec<(String, AcornType)>, Vec<crate::atom::AtomId>), CheckError> {
        let evaluator = crate::evaluator::Evaluator::for_scope(project, bindings, None);
        let mut stack = crate::stack::Stack::new();
        // A proof step can introduce local names, never a new type scheme.
        if !declaration.type_params.is_empty() {
            return Err(CheckError::Unsupported(
                "certificate witnesses require fixed types".into(),
            ));
        }
        let (names, types) = evaluator.bind_args(&mut stack, &declaration.declarations, None)?;
        if names.is_empty() || names.iter().any(|name| bindings.hidden_at_goal(name)) {
            return Err(CheckError::Unsupported(
                "expected fresh witness names".into(),
            ));
        }
        let condition = evaluator.evaluate_value_with_stack(
            &mut stack,
            &declaration.condition,
            Some(&AcornType::Bool),
        )?;
        if condition == AcornValue::Bool(true) {
            return Err(CheckError::Unsupported(
                "provide a concrete value instead of an arbitrary witness".into(),
            ));
        }
        let exists = AcornValue::exists(types.clone(), condition);
        let group = premises
            .find_exact_synthetic_info(&exists)
            .map_err(CheckError::Normalization)?
            .ok_or_else(|| CheckError::Unproved("no matching existential premise".into()))?;
        Ok((names.into_iter().zip(types).collect(), group.ids().to_vec()))
    }

    pub(crate) fn parse_statement(
        code: &str,
        project: &Project,
        bindings: &mut Cow<'_, BindingMap>,
        premises: Option<&crate::kernel::kernel_context::KernelContext>,
        symbols: &mut crate::kernel::kernel_context::KernelContext,
    ) -> Result<ParsedStep, CheckError> {
        use crate::statement::StatementInfo;
        let statement = parse_certificate_line(code)?;
        let claim = match statement.statement {
            StatementInfo::Claim(line) => line.claim,
            StatementInfo::VariableSatisfy(decl) => {
                let (names, ids) = Self::witness_declaration(
                    &decl,
                    project,
                    bindings,
                    premises.unwrap_or(symbols),
                )
                .map_err(|error| match error {
                    CheckError::Unproved(reason) => {
                        CheckError::Unproved(format!("{reason} for declaration {code:?}"))
                    }
                    other => other,
                })?;
                // The query matches all typed slots, including unused binders.
                // Reuse the existing symbols so later lines refer to the same
                // objects as every other clause in the existential premise.
                if ids.len() != names.len()
                    || ids
                        .iter()
                        .zip(&names)
                        .any(|(id, (_, ty))| symbols.get_synthetic_type(*id) != Some(ty))
                {
                    return Err(CheckError::Normalization(
                        "inconsistent witness group".into(),
                    ));
                }
                // A declaration is one step. Do not leak any of its aliases
                // if evaluating a later member or lowering the condition fails.
                let mut staged = bindings.as_ref().clone();
                for ((name, ty), &id) in names.into_iter().zip(&ids) {
                    let canonical = crate::names::GlobalName::synthetic(id);
                    let value = AcornValue::constant_named(canonical.clone(), vec![], ty);
                    staged.add_alias_named(
                        &crate::names::LocalName::Unqualified(name),
                        canonical,
                        crate::potential_value::PotentialValue::Resolved(value),
                    );
                }

                // The exact existential was matched before introducing the
                // names. The checker reads its clauses from the same scope.
                *bindings = Cow::Owned(staged);
                return Ok(ParsedStep::Witness { ids });
            }
            _ => return Err(CheckError::Unsupported("expected a proof claim".into())),
        };
        let evaluator = crate::evaluator::Evaluator::for_scope(project, bindings, None);
        let mut value = evaluator.evaluate_value(&claim, Some(&AcornType::Bool))?;
        crate::elaborator::to_term::normalize_claim_arguments(&mut value)
            .map_err(CheckError::Normalization)?;
        // Only the deterministic example for a slot may be absent from
        // the premise universe. Intern that value on the private replay copy
        // without introducing any facts or registering the surrounding claim.
        let mut examples = Vec::new();
        value.for_each_constant(&mut |c| {
            let name = c.global_name();
            if !name.is_internal()
                && symbols.symbol_table().read_constant(c).is_err()
                && !(name.declaring_module() == bindings.module_id()
                    && bindings.hidden_at_goal(&name.to_string()))
                && symbols.proof_scope().inhabited(&c.instance_type)
            {
                if let Some(example) = bindings.find_inhabitant(&c.instance_type) {
                    if matches!(&example, AcornValue::Constant(chosen) if chosen == c) {
                        examples.push(example);
                    }
                }
            }
        });
        for example in examples {
            symbols
                .register_value(&example, crate::symbol_table::NewConstantType::Local)
                .map_err(CheckError::Normalization)?;
        }
        // Ground substitutions may include a projection or a constant
        // function. Name only the same closed example the renderer could
        // select. A handle on the replay copy carries no defining clauses.
        if value.contains_lambda() {
            let mut functions = Vec::new();
            value.visit_until(&mut |part| {
                if part.is_lambda()
                    && part.validate().is_ok()
                    && bindings.find_inhabitant(&part.get_type()).as_ref() == Some(part)
                {
                    functions.push(part.clone());
                }
                false
            });
            for function in functions {
                symbols
                    .proof_example(function)
                    .map_err(CheckError::Normalization)?;
            }
        }
        let step = Self::reconstruct_claim(symbols, &value, code)?;
        #[cfg(feature = "validate")]
        {
            use crate::elaborator::to_term::{normalize_claim_arguments, quote, to_term};
            let mut stable = value.clone();
            normalize_claim_arguments(&mut stable).map_err(CheckError::Normalization)?;
            if stable != value {
                return Err(CheckError::Normalization(
                    "unstable certificate arguments".into(),
                ));
            }
            // Quoting splits a multi-argument binder into nested binders.
            // Compare the canonical term representation on both sides.
            let round_trip = |v: &AcornValue| -> Result<(), String> {
                let first = quote(&to_term(v)?)?;
                if first.get_type() != v.get_type() || quote(&to_term(&first)?)? != first {
                    return Err("certificate value changed on readback".into());
                }
                Ok(())
            };
            round_trip(&value).map_err(CheckError::Normalization)?;
        }
        Ok(step)
    }

    /// Reconstruct an evaluated claim without adding declarations to the proof scope.
    fn reconstruct_claim(
        symbols: &crate::kernel::kernel_context::KernelContext,
        value: &AcornValue,
        code: &str,
    ) -> Result<ParsedStep, CheckError> {
        if let Some(application) = symbols
            .checked_application(value)
            .map_err(CheckError::Normalization)?
        {
            return Ok(ParsedStep::Application(application));
        }
        let invalid = |why: String| {
            CheckError::Normalization(format!("invalid explicit claim {code:?}: {why}"))
        };
        if let Some(clause) = symbols.read_single_claim(value).map_err(invalid)? {
            return Ok(ParsedStep::Claim(clause));
        }
        let clauses = symbols.checker_clauses(value).map_err(invalid)?;
        Ok(if clauses.len() == 1 {
            ParsedStep::Claim(clauses.into_iter().next().unwrap())
        } else {
            ParsedStep::Conjunction(clauses)
        })
    }

    #[cfg(test)]
    pub(crate) fn evaluate_claim(
        expr: &crate::expression::Expression,
        project: &Project,
        bindings: &BindingMap,
    ) -> Result<AcornValue, CheckError> {
        let evaluator = crate::evaluator::Evaluator::for_scope(project, bindings, None);
        Ok(evaluator.evaluate_value(expr, Some(&AcornType::Bool))?)
    }
}

#[test]
fn a_type_only_claim_uses_its_concrete_instance() {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "let flag[T]: Bool = axiom");
    let id = project.expect_ok("main");
    let bindings = &project.get_env_by_id(id).unwrap().bindings;
    let parse = |s: &str| {
        let expr = crate::expression::Expression::parse_value_string(s).unwrap();
        Certificate::evaluate_claim(&expr, &project, bindings)
    };
    let concrete = parse("flag[Bool]").unwrap();
    let mut symbols = crate::kernel::kernel_context::KernelContext::new();
    symbols.term_from_value(&concrete, false).unwrap();
    let expected = symbols.value_to_exact_clause(&concrete).unwrap();
    let mut scope = Cow::Borrowed(bindings);
    let step = Certificate::parse_statement(
        "function[T0] { flag[T0] }[Bool]",
        &project,
        &mut scope,
        None,
        &mut symbols,
    )
    .unwrap();
    let ParsedStep::Claim(actual) = step else {
        panic!("expected a single claim")
    };
    assert_eq!(actual, expected);
    assert!(parse("function[T0] { flag[T0] }").is_err());
    // Renaming an explicit type binder must select the same instance.
    for formal in ["Local", "Element"] {
        let line = format!("function[{formal}] {{ flag[{formal}] }}[Bool]");
        let step =
            Certificate::parse_statement(&line, &project, &mut scope, None, &mut symbols).unwrap();
        assert!(matches!(step, ParsedStep::Claim(c) if c==expected));
    }
    assert!(parse("function[A] { flag[B] }[Bool]").is_err());
}

#[test]
fn a_negated_existential_preserves_both_slots_without_a_witness() {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "theorem goal { true }");
    let id = project.expect_ok("main");
    let mut scope = Cow::Borrowed(&project.get_env_by_id(id).unwrap().bindings);
    let mut symbols = crate::kernel::kernel_context::KernelContext::new();
    let step = Certificate::parse_statement(
        "not exists(k0: Bool, k1: Bool) { k0 = k1 }",
        &project,
        &mut scope,
        None,
        &mut symbols,
    )
    .unwrap();
    let ParsedStep::Claim(clause) = step else {
        panic!("expected a single claim")
    };
    assert_eq!(clause.literals.len(), 1);
    let lit = &clause.literals[0];
    assert!(!lit.positive);
    assert!(lit.left.is_variable() && lit.right.is_variable());
    assert_ne!(lit.left, lit.right);
}

#[test]
fn type_only_applications_check_the_outer_class_bound() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "typeclass F: Marked {\n flag: Bool\n}\nlet test[T]: Bool -> Bool = axiom",
    );
    let id = project.expect_ok("main");
    let mut bindings = project.get_env_by_id(id).unwrap().bindings.clone();
    let class = bindings.get_typeclass_for_name("Marked").unwrap().clone();
    bindings.add_arbitrary_type_with_class("Outer", Some(&class));
    bindings.add_arbitrary_type("Other");
    let parse = |source: &str| {
        let expr = crate::expression::Expression::parse_value_string(source).unwrap();
        Certificate::evaluate_claim(&expr, &project, &bindings)
    };
    let generic = "function[Local: Marked] { test[Local](false) }";
    assert_eq!(
        parse(&format!("{generic}[Outer]")).unwrap(),
        parse("test[Outer](false)").unwrap()
    );
    assert!(parse(&format!("{generic}[Other]")).is_err());
    assert!(parse(&format!("{generic}[Local]")).is_err());
}

#[test]
fn negating_a_conjunction_keeps_one_claim_and_both_literal_positions() {
    let flag = |name: &str| {
        AcornValue::constant(
            crate::module::ModuleId(2),
            name.into(),
            vec![],
            AcornType::Bool,
        )
    };
    let value = AcornValue::Not(Box::new(AcornValue::and(flag("a"), flag("b"))));
    let mut symbols = crate::kernel::kernel_context::KernelContext::new();
    symbols
        .register_value(&value, crate::symbol_table::NewConstantType::Local)
        .unwrap();
    let expected = symbols.value_to_exact_clause(&value).unwrap();
    let ParsedStep::Claim(clause) =
        Certificate::reconstruct_claim(&symbols, &value, "not (a and b)").unwrap()
    else {
        panic!("both disjuncts must be checked together");
    };
    assert_eq!(clause, expected);
    assert_eq!(clause.len(), 2);
    assert!(clause.literals.iter().all(|lit| !lit.positive));
}

#[test]
fn certificate_claims_cannot_open_a_nested_witness_scope() {
    for code in [
        "if true {\nlet x = true\nx\n} else { false }",
        "let y: Bool satisfy { if true {\nlet x: Bool satisfy { false }\nx\n} else { true } }",
    ] {
        assert!(matches!(
            parse_certificate_line(code),
            Err(CheckError::Unsupported(_))
        ));
    }
    assert!(parse_certificate_line("let y: Bool satisfy { y }").is_ok());
}
