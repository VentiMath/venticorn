// Modified for Venticorn.
// The RewriteTree stores a set of potential rewrites.
// A given pattern can be rewritten to multiple different output terms.

#[cfg(not(feature = "legacy-pattern-tree"))]
use crate::application_tree::{ApplicationTree as PatternTree, Task};
use crate::atom::AtomId;
use crate::literal::Literal;
use crate::term::Term;
#[cfg(feature = "legacy-pattern-tree")]
use crate::{
    pattern_tree::{term_key_prefix, PatternTree, TermComponent},
    term::TypeId,
};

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
    #[cfg(feature = "legacy-pattern-tree")]
    output: Vec<TermComponent>,
    #[cfg(not(feature = "legacy-pattern-tree"))]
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
    tree: PatternTree<Vec<RewriteValue>>,
}

impl RewriteTree {
    pub fn new() -> RewriteTree {
        RewriteTree {
            tree: PatternTree::new(),
        }
    }

    // Inserts one direction.
    // NOTE: The input term's variable ids must be normalized.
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
        let value = RewriteValue {
            pattern_id,
            forwards,
            #[cfg(feature = "legacy-pattern-tree")]
            output: TermComponent::flatten_term(output_term),
            #[cfg(not(feature = "legacy-pattern-tree"))]
            output: output_term.clone(),
        };
        #[cfg(not(feature = "legacy-pattern-tree"))]
        self.tree.insert_or_append(input_term, value);
        #[cfg(feature = "legacy-pattern-tree")]
        PatternTree::insert_or_append(&mut self.tree, input_term, value);
    }

    // Inserts both directions.
    // NOTE: The input term's variable ids must be normalized.
    pub fn insert_literal(&mut self, pattern_id: usize, literal: &Literal) {
        // Already normalized
        self.insert_terms(pattern_id, &literal.left, &literal.right, true);

        if !literal.right.is_true() {
            let (right, left) = literal.normalized_reversed();
            self.insert_terms(pattern_id, &right, &left, false);
        }
    }

    // The callback is on (rule id, forwards, new components).
    #[cfg(feature = "legacy-pattern-tree")]
    fn find_rewrites<F>(
        &self,
        term_type: TypeId,
        components: &[TermComponent],
        next_var: AtomId,
        callback: &mut F,
    ) where
        F: FnMut(usize, bool, &[TermComponent]),
    {
        let mut key = term_key_prefix(term_type);
        let mut replacements = vec![];
        self.tree.find_matches_while(
            &mut key,
            components,
            &mut replacements,
            &mut |value_id, replacements| {
                for value in &self.tree.values[value_id] {
                    let new_components = TermComponent::replace_or_shift(
                        &value.output,
                        replacements,
                        Some(next_var),
                    );
                    callback(value.pattern_id, value.forwards, &new_components);
                }
                true
            },
        );
    }

    // Finds all the ways to rewrite the given term, at the root level.
    //
    // Sometimes rewrites have to create a new variable.
    // When we create new variables, we start numbering from next_var.
    //
    // Returns a list of (pattern_id, forwards, new_term) tuples.
    #[cfg(feature = "legacy-pattern-tree")]
    pub fn get_rewrites(&self, input_term: &Term, next_var: AtomId) -> Vec<Rewrite> {
        let mut answer = vec![];
        let components = TermComponent::flatten_term(input_term);
        self.find_rewrites(
            input_term.get_term_type(),
            &components,
            next_var,
            &mut |pattern_id, forwards, new_components| {
                let term = TermComponent::unflatten_term(new_components);
                answer.push(Rewrite {
                    pattern_id,
                    forwards,
                    term,
                });
            },
        );
        answer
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
        let var2 = Term::atom(crate::term::TypeId::new(2), Atom::Variable(0));
        tree.insert_terms(0, &var2, &var2, true);

        // A type 2 constant should match it
        let const2 = Term::atom(
            crate::term::TypeId::new(2),
            Atom::Symbol(crate::atom::Symbol::GlobalConstant(2)),
        );
        let rewrites = tree.get_rewrites(&const2, 0);
        assert_eq!(rewrites.len(), 1);

        // A type 3 constant should not match it
        let const3 = Term::atom(
            crate::term::TypeId::new(3),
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
        kernel::{kernel_context::KernelContext, local_context::LocalContext},
        saturation::fingerprint::FingerprintUnifier,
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

#[cfg(not(feature = "legacy-pattern-tree"))]
impl RewriteTree {
    /// Match on borrowed subterms and allocate only the instantiated result.
    pub fn get_rewrites(&self, input: &Term, next_var: AtomId) -> Vec<Rewrite> {
        fn instantiate(t: &Term, bindings: &[Task<'_>], next: AtomId) -> Term {
            let mut head_type = t.get_head_type();
            let mut head = t.head();
            let mut args = Vec::new();
            if let crate::atom::Atom::Variable(v) = head {
                if let Some(&bound) = bindings.get(usize::from(v)) {
                    let prefix = bound.instantiate();
                    if t.is_atomic() {
                        return prefix;
                    }
                    head = prefix.head();
                    head_type = prefix.get_head_type();
                    args = prefix.into_arguments();
                } else {
                    let offset = v - bindings.len() as AtomId;
                    head = crate::atom::Atom::Variable(
                        next.checked_add(offset).expect("rewrite variable overflow"),
                    );
                }
            }
            args.extend(t.iter_args().map(|a| instantiate(a, bindings, next)));
            Term::new(t.get_term_type(), head_type, head, args)
        }
        let mut result = vec![];
        self.tree.select_matches(input, |rules, bindings| {
            for rule in rules {
                result.push(Rewrite {
                    pattern_id: rule.pattern_id,
                    forwards: rule.forwards,
                    term: instantiate(&rule.output, bindings, next_var),
                });
            }
            false
        });
        result
    }
}

#[cfg(not(feature = "legacy-pattern-tree"))]
#[test]
fn a_captured_function_prefix_precedes_the_output_arguments() {
    let mut tree = RewriteTree::new();
    tree.insert_terms(7, &Term::parse("x0(c2)"), &Term::parse("x0(c3)"), true);
    let rewrites = tree.get_rewrites(&Term::parse("c1(c4(c5),c2)"), 0);
    assert_eq!(rewrites.len(), 1);
    assert_eq!(rewrites[0].term, Term::parse("c1(c4(c5),c3)"));
}
