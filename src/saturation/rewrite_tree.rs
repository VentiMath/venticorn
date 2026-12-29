// Modified for Venticorn.
//! Each pattern can yield several rewrites. The input term determines the
//! result type for lookup. Only output instantiation needs a fresh slot range.

use crate::atom::AtomId;
use crate::kernel::pdt::{Pdt, Task};
use crate::literal::Literal;
use crate::term::Term;
// Each term can correspond with multiple RewriteValues.
// This is the internal representation of the pattern, before it has been applied to a term.
#[derive(Clone)]
struct RewriteValue {
    // Which rule this rewrite is generated from
    pattern_id: usize,

    // For an s = t rule, "forwards" is rewriting s -> t, "backwards" is rewriting t -> s
    forwards: bool,

    // The pattern that we are rewriting into.
    // The pattern that we are rewriting *from* is kept in the key.
    output: Term,
}

// The external representation of a rewrite, after it has been applied to a particular term.
#[derive(Clone)]
pub struct Rewrite {
    // Which rule this rewrite is generated from
    pub pattern_id: usize,

    // For an s = t rule, "forwards" is rewriting s -> t, "backwards" is rewriting t -> s
    pub forwards: bool,

    // The term that we are rewriting into.
    pub term: Term,
}

#[derive(Clone)]
pub struct RewriteTree {
    tree: Pdt<Vec<RewriteValue>>,
}

impl RewriteTree {
    pub fn new() -> RewriteTree {
        RewriteTree { tree: Pdt::new() }
    }

    // The tree binds in structural order. Renumber the replacement against
    // that same order, then assign fresh slots to output-only variables.
    fn insert_terms(
        &mut self,
        pattern_id: usize,
        input_term: &Term,
        output_term: &Term,
        forwards: bool,
    ) {
        if input_term.is_true() {
            panic!("cannot rewrite true to something else");
        }
        let mut ids = Vec::new();
        for (id, _) in input_term.iter_vars() {
            if !ids.contains(&id) {
                ids.push(id);
            }
        }
        let mut output = output_term.clone();
        output.normalize_var_ids(&mut ids);
        let value = RewriteValue {
            pattern_id,
            forwards,
            output,
        };
        self.tree.insert_or_append(input_term, value);
    }

    // Insert each direction with its own structural variable order.
    pub fn insert_literal(&mut self, pattern_id: usize, literal: &Literal) {
        self.insert_terms(pattern_id, &literal.left, &literal.right, true);

        if !literal.right.is_true() {
            self.insert_terms(pattern_id, &literal.right, &literal.left, false);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::atom::Atom;

    use super::*;

    #[test]
    fn test_rewrite_tree_atoms() {
        let mut tree = RewriteTree::new();
        tree.insert_terms(0, &Term::parse("c1"), &Term::parse("c0"), true);
        let rewrites = tree.get_rewrites(&Term::parse("c1"), 0);
        assert_eq!(rewrites.len(), 1);
        assert_eq!(rewrites[0].term, Term::parse("c0"));
    }

    #[test]
    fn test_rewrite_tree_functions() {
        let mut tree = RewriteTree::new();
        tree.insert_terms(0, &Term::parse("c1(x0)"), &Term::parse("c0(x0)"), true);
        let rewrites = tree.get_rewrites(&Term::parse("c1(c2)"), 0);
        assert_eq!(rewrites.len(), 1);
        assert_eq!(rewrites[0].term, Term::parse("c0(c2)"));
    }

    #[test]
    fn test_rewrite_tree_multiple_rewrites() {
        let mut tree = RewriteTree::new();
        tree.insert_terms(0, &Term::parse("c1(x0, c2)"), &Term::parse("c3(x0)"), true);
        tree.insert_terms(1, &Term::parse("c1(c2, x0)"), &Term::parse("c4(x0)"), true);
        let rewrites = tree.get_rewrites(&Term::parse("c1(c2, c2)"), 0);
        assert_eq!(rewrites.len(), 2);
        assert_eq!(rewrites[0].term, Term::parse("c3(c2)"));
        assert_eq!(rewrites[1].term, Term::parse("c4(c2)"));
    }

    #[test]
    fn test_rewrite_tree_inserting_edge_literals() {
        let mut tree = RewriteTree::new();
        tree.insert_literal(0, &Literal::parse("x0 = c0"));
        tree.insert_literal(1, &Literal::parse("c0"));
    }

    #[test]
    fn test_new_variable_created_during_rewrite() {
        let mut tree = RewriteTree::new();
        tree.insert_literal(0, &Literal::parse("c1(x0) = c0"));
        let rewrites = tree.get_rewrites(&Term::parse("c0"), 1);
        assert_eq!(rewrites.len(), 1);
        assert_eq!(rewrites[0].term, Term::parse("c1(x1)"));
    }

    #[test]
    fn test_rewrite_tree_checks_type() {
        let mut tree = RewriteTree::new();

        // Make a rule for type 2 variables
        let var2 = Term::atom(crate::term::ClosedType::new(2), Atom::Variable(0));
        tree.insert_terms(0, &var2, &var2, true);

        // A type 2 constant should match it
        let const2 = Term::atom(
            crate::term::ClosedType::new(2),
            Atom::Symbol(crate::atom::Symbol::GlobalConstant(2)),
        );
        let rewrites = tree.get_rewrites(&const2, 0);
        assert_eq!(rewrites.len(), 1);

        // A type 3 constant should not match it
        let const3 = Term::atom(
            crate::term::ClosedType::new(3),
            Atom::Symbol(crate::atom::Symbol::GlobalConstant(3)),
        );
        let rewrites = tree.get_rewrites(&const3, 0);
        assert_eq!(rewrites.len(), 0);
    }
}

#[test]
fn fingerprint_and_rewrite_indexes_agree_on_scoped_functions() {
    use crate::{
        acorn_type::AcornType,
        kernel::fingerprint::FingerprintUnifier,
        kernel::{kernel_context::KernelContext, local_context::LocalContext},
    };
    let f = AcornType::new_functional(vec![AcornType::Bool], AcornType::Bool);
    let (k, _) = KernelContext::test_constants(&[f, AcornType::Bool], true);
    let local = LocalContext::new(vec![crate::term::BOOL]);
    let ground = LocalContext::empty();
    let rule = Literal::parse_with_context("c0(x0) = x0", &local, &k).unwrap();
    let target = Term::parse_with_context("c0(c1)", &ground, &k).unwrap();
    let mut index = FingerprintUnifier::new();
    index.insert_in(&rule.left, 9, &local, &k).unwrap();
    assert_eq!(
        index.find_unifying_in(&target, &ground, &k).unwrap(),
        vec![&9]
    );
    assert!(index.find_unifying_in(&rule.left, &ground, &k).is_err());
    let mut tree = RewriteTree::new();
    tree.insert_literal(9, &rule);
    let expected = Term::parse_with_context("c1", &ground, &k).unwrap();
    assert!(tree
        .get_rewrites(&target, 0)
        .iter()
        .any(|r| r.pattern_id == 9 && r.forwards && r.term == expected));
}

#[test]
fn backwards_rewriting_keeps_the_type_of_an_unmatched_argument() {
    use crate::{
        acorn_type::AcornType,
        kernel::{kernel_context::KernelContext, local_context::LocalContext},
        term::BOOL,
    };
    let fun = AcornType::new_functional(vec![AcornType::Bool], AcornType::Bool);
    let (k, _) = KernelContext::test_constants(&[AcornType::Bool, fun], true);
    let local = LocalContext::new(vec![BOOL]);
    let pattern = Literal::parse_with_context("c1(x0) = c0", &local, &k).unwrap();
    let mut tree = RewriteTree::new();
    tree.insert_literal(0, &pattern);
    let target = Term::parse_with_context("c0", &local, &k).unwrap();
    let rs = tree.get_rewrites(&target, 1);
    assert_eq!(rs.len(), 1);
    assert!(!rs[0].forwards);
    assert_eq!(rs[0].term.var_type(1), Some(BOOL));
    assert!(rs[0].term.get_term_type_with_context(&local, &k).is_err());
    let extended = LocalContext::new(vec![BOOL, BOOL]);
    assert_eq!(
        rs[0].term.get_term_type_with_context(&extended, &k),
        Ok(BOOL)
    );
}

#[test]
fn reversed_projection_uses_the_argument_type_instead_of_the_result_type() {
    use crate::{
        acorn_type::AcornType,
        kernel::{kernel_context::KernelContext, local_context::LocalContext},
        term::BOOL,
    };
    let input = AcornType::new_functional(vec![AcornType::Bool], AcornType::Bool);
    let fun = AcornType::new_functional(vec![input.clone(), AcornType::Bool], AcornType::Bool);
    let (mut k, _) = KernelContext::test_constants(&[fun, AcornType::Bool], true);
    let arg = k.add_type(&input);
    let local = LocalContext::new(vec![arg, BOOL]);
    let pattern = Literal::parse_with_context("c0(x0, x1) = x1", &local, &k).unwrap();
    let mut tree = RewriteTree::new();
    tree.insert_literal(0, &pattern);
    let target = Term::parse_with_context("c1", &local, &k).unwrap();
    let rs = tree.get_rewrites(&target, 0);
    assert_eq!(rs.len(), 1);
    assert_eq!(rs[0].term.var_type(0), Some(arg));
    assert_ne!(arg, BOOL);
    assert_eq!(
        rs[0]
            .term
            .get_term_type_with_context(&LocalContext::new(vec![arg]), &k),
        Ok(BOOL)
    );
}

#[test]
fn substituted_prefix_does_not_reserve_output_slots() {
    let mut tree = RewriteTree::new();
    tree.insert_literal(9, &Literal::parse("c0(x0, x1, x2, x0) = x1"));
    let result = tree.get_rewrites(&Term::parse("c1"), 3);
    assert_eq!(result.len(), 1);
    assert_eq!(result[0].term, Term::parse("c0(x3, c1, x4, x3)"));
}

impl RewriteTree {
    /// Match on borrowed subterms and allocate only the instantiated result.
    pub fn get_rewrites(&self, input: &Term, next_var: AtomId) -> Vec<Rewrite> {
        fn instantiate(t: &Term, bindings: &[Task<'_>], next: AtomId) -> Option<Term> {
            let head = match t.head() {
                crate::atom::Atom::Variable(v) => {
                    if let Some(&bound) = bindings.get(usize::from(v)) {
                        let prefix = bound.instantiate();
                        if t.is_atomic() {
                            return Some(prefix);
                        }
                        let args = t
                            .args()
                            .iter()
                            .map(|a| instantiate(a, bindings, next))
                            .collect::<Option<Vec<_>>>()?;
                        return Some(prefix.apply_args(args.into_iter(), t.get_term_type()));
                    }
                    let offset = v - bindings.len() as AtomId;
                    crate::atom::Atom::Variable(next.checked_add(offset)?)
                }
                atom => atom,
            };
            let args = t
                .args()
                .iter()
                .map(|a| instantiate(a, bindings, next))
                .collect::<Option<Vec<_>>>()?;
            Some(Term::new(t.get_term_type(), t.get_head_type(), head, args))
        }
        let mut result = vec![];
        self.tree.select_matches(input, |rules, bindings| {
            for rule in rules {
                // Exhausting the fresh-variable namespace only rules out
                // this proposal. Other matching rules can still be applied.
                if let Some(term) = instantiate(&rule.output, bindings, next_var) {
                    if term.get_term_type() != input.get_term_type() {
                        continue;
                    }
                    result.push(Rewrite {
                        pattern_id: rule.pattern_id,
                        forwards: rule.forwards,
                        term,
                    });
                }
            }
            false
        });
        result
    }
}

#[test]
fn a_captured_function_prefix_precedes_the_output_arguments() {
    let mut tree = RewriteTree::new();
    tree.insert_terms(7, &Term::parse("x0(c2)"), &Term::parse("x0(c3)"), true);
    let rewrites = tree.get_rewrites(&Term::parse("c1(c4(c5),c2)"), 0);
    assert_eq!(rewrites.len(), 1);
    assert_eq!(rewrites[0].term, Term::parse("c1(c4(c5),c3)"));
}

#[test]
fn nested_rewrites_preserve_the_element_type_in_both_directions() {
    use crate::{acorn_type::AcornType as A, kernel::kernel_context::KernelContext};
    let mut k = KernelContext::new();
    let [t, u] = k.test_datatypes(["Item", "Other"]);
    k.test_symbols(
        &["wrap", "next"],
        &A::functional(vec![t.clone()], t.clone()),
    );
    k.test_symbol("first", t.clone());
    k.test_symbol("second", u);
    let mut tree = RewriteTree::new();
    let row = k
        .test_clause("c0(c1(x0)) = x0", std::slice::from_ref(&t))
        .unwrap();
    tree.insert_literal(1, &row.literals[0]);
    let nested = k.test_term("c0(c1(c1(c2)))", &[]).unwrap();
    let target = k.test_term("c1(c2)", &[]).unwrap();
    assert!(tree
        .get_rewrites(&nested, 0)
        .iter()
        .any(|r| r.forwards && r.term == target));
    assert!(tree
        .get_rewrites(&target, 0)
        .iter()
        .any(|r| !r.forwards && r.term == nested));
    assert!(tree
        .get_rewrites(&k.test_term("c3", &[]).unwrap(), 0)
        .is_empty());
}

#[test]
fn sparse_rewrite_slots_follow_the_input_structure_in_each_direction() {
    let mut tree = RewriteTree::new();
    let row = Literal {
        positive: true,
        left: Term::parse("c0(x9, x3, x9)"),
        right: Term::parse("c1(x3, x9)"),
    };
    tree.insert_literal(10, &row);
    let a = Term::parse("c0(c2, c3, c2)");
    let b = Term::parse("c1(c3, c2)");
    assert_eq!(tree.get_rewrites(&a, 5)[0].term, b);
    assert_eq!(tree.get_rewrites(&b, 5)[0].term, a);
}

#[test]
fn exhausting_output_ids_does_not_hide_a_ground_alternative() {
    let mut tree = RewriteTree::new();
    let c = Term::parse("c1");
    tree.insert_terms(1, &c, &Term::parse("c2(x4, x8)"), false);
    tree.insert_terms(2, &c, &Term::parse("c3"), false);
    let rs = tree.get_rewrites(&c, AtomId::MAX);
    assert_eq!(rs.len(), 1);
    assert_eq!(rs[0].pattern_id, 2);
    let rs = tree.get_rewrites(&c, 4);
    assert_eq!(rs[0].term, Term::parse("c2(x4, x5)"));
}

#[test]
fn reversed_rewrites_keep_distinct_domains_for_output_only_slots() {
    use crate::{acorn_type::AcornType as A, kernel::kernel_context::KernelContext};
    let mut k = KernelContext::new();
    let [a, b] = k.test_datatypes(["A", "B"]);
    k.test_symbol(
        "combine",
        A::functional(vec![a.clone(), b.clone(), a.clone()], A::Bool),
    );
    k.test_symbol("value", A::Bool);
    let vars = [a, b];
    let row = k.test_clause("c0(x0, x1, x0) = c1", &vars).unwrap();
    let mut tree = RewriteTree::new();
    tree.insert_literal(0, &row.literals[0]);
    let out = tree.get_rewrites(&k.test_term("c1", &[]).unwrap(), 2);
    assert_eq!(out.len(), 1);
    let local = k.test_local(&[A::Bool, A::Bool, vars[0].clone(), vars[1].clone()]);
    let wrong = k.test_local(&[A::Bool, A::Bool, vars[1].clone(), vars[0].clone()]);
    assert_eq!(
        out[0].term.get_term_type_with_context(&local, &k),
        Ok(crate::term::BOOL)
    );
    assert!(out[0].term.get_term_type_with_context(&wrong, &k).is_err());
    assert_eq!(out[0].term.args()[0], out[0].term.args()[2]);
}

#[test]
fn reverse_composition_preserves_distinct_function_signatures() {
    use crate::{acorn_type::AcornType as A, kernel::kernel_context::KernelContext};
    let mut k = KernelContext::new();
    let [t, u, v] = k.test_datatypes(["Input", "Middle", "Result"]);
    let f = A::functional(vec![u.clone()], v.clone());
    let g = A::functional(vec![t.clone()], u);
    k.test_symbol(
        "compose",
        A::functional(vec![f.clone(), g.clone(), t.clone()], v),
    );
    k.test_symbol("outer", f.clone());
    k.test_symbol("inner", g.clone());
    k.test_symbol("input", t.clone());
    let row = k
        .test_clause("c0(x0, x1, x2) = x0(x1(x2))", &[f, g, t])
        .unwrap();
    let mut index = RewriteTree::new();
    index.insert_literal(4, &row.literals[0]);
    let composition = k.test_term("c0(c1, c2, c3)", &[]).unwrap();
    let nested = k.test_term("c1(c2(c3))", &[]).unwrap();
    for (from, to) in [(&composition, &nested), (&nested, &composition)] {
        assert!(index
            .get_rewrites(from, 0)
            .iter()
            .any(|p| p.pattern_id == 4 && &p.term == to));
    }
}

#[test]
fn shared_reverse_key_keeps_each_rules_own_domains() {
    use crate::{acorn_type::AcornType as A, kernel::kernel_context::KernelContext};
    let mut k = KernelContext::new();
    let [a, b] = k.test_datatypes(["A", "B"]);
    k.test_symbol("first", A::functional(vec![a.clone()], A::Bool));
    k.test_symbol("second", A::functional(vec![b.clone()], A::Bool));
    k.test_symbol("key", A::Bool);
    let mut tree = RewriteTree::new();
    let inputs = [a, b];
    for (i, domain) in inputs.iter().enumerate() {
        let clause = k
            .test_clause(&format!("c{}(x0) = c2", i), std::slice::from_ref(domain))
            .unwrap();
        tree.insert_literal(i, &clause.literals[0]);
    }
    let mut results = tree.get_rewrites(&k.test_term("c2", &[]).unwrap(), 0);
    results.sort_by_key(|r| r.pattern_id);
    assert_eq!(results.len(), 2);
    for (i, r) in results.iter().enumerate() {
        assert_eq!(r.pattern_id, i);
        let locals = inputs
            .each_ref()
            .map(|t| k.test_local(std::slice::from_ref(t)));
        assert_eq!(
            r.term.get_term_type_with_context(&locals[i], &k),
            Ok(crate::term::BOOL)
        );
        assert!(r
            .term
            .get_term_type_with_context(&locals[1 - i], &k)
            .is_err());
    }
}

#[test]
fn backward_rewrite_assigns_one_fresh_slot_per_missing_input() {
    let mut tree = RewriteTree::new();
    let rule = Literal {
        positive: true,
        left: Term::parse("c0(x8, x4, x8, x1, x4)"),
        right: Term::parse("c1(x4)"),
    };
    tree.insert_literal(9, &rule);
    let rows = tree.get_rewrites(&Term::parse("c1(c2)"), 3);
    assert_eq!(rows.len(), 1);
    assert!(!rows[0].forwards);
    assert_eq!(rows[0].term, Term::parse("c0(x3, c2, x3, x4, c2)"));
}

#[test]
fn a_bad_result_type_does_not_hide_other_rewrites() {
    use crate::atom::{Atom, Symbol};
    use crate::term::ClosedType;
    let constant = |ty, id| {
        Term::atom(
            ClosedType::new(ty),
            Atom::Symbol(Symbol::GlobalConstant(id)),
        )
    };
    let input = constant(2, 1);
    let mut tree = RewriteTree::new();
    tree.insert_terms(7, &input, &constant(3, 2), true);
    tree.insert_terms(8, &input, &constant(2, 3), true);
    let rewrites = tree.get_rewrites(&input, 0);
    assert_eq!(rewrites.len(), 1);
    assert_eq!(rewrites[0].pattern_id, 8);
    assert_eq!(rewrites[0].term, constant(2, 3));
}
