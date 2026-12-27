// Modified for Venticorn.
#[cfg(not(feature = "legacy-pattern-tree"))]
use crate::application_tree::ApplicationTree as PatternTree;
use crate::clause::Clause;
use crate::literal::Literal;
#[cfg(feature = "legacy-pattern-tree")]
use crate::pattern_tree::PatternTree;
use crate::term::Term;
use std::cmp::Ordering;

/// An index of whole clauses, with one substitution shared by all literals.
#[derive(Clone)]
pub struct GeneralizationSet {
    tree: PatternTree<usize>,
    #[cfg(feature = "legacy-pattern-tree")]
    // A flattened trie expects a fixed application arity. Keep only
    // patterns with applied variables. Each ordered form gets its own
    // signature so that flipped and reordered literals are still found.
    partial: std::collections::HashMap<Vec<(bool, crate::term::TypeId)>, Vec<(Clause, usize)>>,
}
#[cfg(feature = "legacy-pattern-tree")]
fn signature(clause: &Clause) -> Vec<(bool, crate::term::TypeId)> {
    clause
        .literals
        .iter()
        .map(|l| (l.positive, l.left.get_term_type()))
        .collect()
}

impl Default for GeneralizationSet {
    fn default() -> Self {
        Self::new()
    }
}
impl GeneralizationSet {
    pub fn new() -> Self {
        Self {
            tree: PatternTree::new(),
            #[cfg(feature = "legacy-pattern-tree")]
            partial: Default::default(),
        }
    }
    /// Index every orientation that a specialization could require.
    /// Stream admissible orders into the index without retaining a permutation list.
    pub fn insert(&mut self, mut clause: Clause, id: usize) {
        #[cfg(feature = "legacy-pattern-tree")]
        let partial = clause.has_any_applied_variable();
        orientations(&mut clause, 0, &mut |form| {
            orders(form, 0, &mut |ordered| {
                #[cfg(feature = "legacy-pattern-tree")]
                if partial {
                    self.partial
                        .entry(signature(ordered))
                        .or_default()
                        .push((ordered.clone(), id));
                }
                self.tree.insert_clause(ordered.clone(), id)
            })
        });
    }
    /// Look up a ground instance. A variable query has no canonical direction.
    pub fn find_generalization(&self, mut clause: Clause) -> Option<usize> {
        Self::order_query(&mut clause)?;
        self.find_ordered(&clause)
    }

    fn order_query(clause: &mut Clause) -> Option<()> {
        if clause.has_any_variable() {
            return None;
        }
        for literal in &mut clause.literals {
            if direction(literal)? == Ordering::Less {
                literal.flip();
            }
        }
        // All heads are fixed. The comparison is total on these terms.
        clause
            .literals
            .sort_by(|a, b| compare_literals(b, a).expect("ground literal"));
        Some(())
    }

    /// Both halves of a replay index can use the same ordered ground query.
    pub(crate) fn find_ordered(&self, clause: &Clause) -> Option<usize> {
        if let Some(&id) = self.tree.find_clause(clause) {
            return Some(id);
        }
        #[cfg(not(feature = "legacy-pattern-tree"))]
        {
            None
        }
        #[cfg(feature = "legacy-pattern-tree")]
        {
            if self.partial.is_empty() {
                return None;
            }
            self.partial
                .get(&signature(clause))?
                .iter()
                .find_map(|(pattern, id)| {
                    let mut bindings = crate::variable_map::VariableMap::new();
                    pattern
                        .literals
                        .iter()
                        .zip(&clause.literals)
                        .all(|(p, q)| {
                            p.positive == q.positive
                                && bindings.match_ground_instance(&p.left, &q.left)
                                && bindings.match_ground_instance(&p.right, &q.right)
                        })
                        .then_some(*id)
                })
        }
    }
}

fn compare_literals(a: &Literal, b: &Literal) -> Option<Ordering> {
    let first = sub_invariant_term_cmp(&a.left, !a.positive, &b.left, !b.positive)?;
    if first != Ordering::Equal {
        return Some(first);
    }
    sub_invariant_term_cmp(&a.right, !a.positive, &b.right, !b.positive)
}

// Select a maximal remaining literal. Comparing only with the previous
// choice would miss an inversion across an incomparable middle literal.
fn orders(c: &mut Clause, at: usize, visit: &mut impl FnMut(&Clause)) {
    if at == c.len() {
        visit(c);
        return;
    }
    for i in at..c.len() {
        if c.literals[at..]
            .iter()
            .any(|l| compare_literals(l, &c.literals[i]) == Some(Ordering::Greater))
        {
            continue;
        }
        c.literals.swap(at, i);
        orders(c, at + 1, visit);
        c.literals.swap(at, i);
    }
}

fn direction(l: &Literal) -> Option<Ordering> {
    sub_invariant_term_cmp(&l.left, false, &l.right, false)
}

fn orientations(clause: &mut Clause, i: usize, visit: &mut impl FnMut(&mut Clause)) {
    if i == clause.len() {
        visit(clause);
        return;
    }
    let cmp = direction(&clause.literals[i]);
    if cmp != Some(Ordering::Less) {
        orientations(clause, i + 1, visit);
    }
    if cmp.is_none() || cmp == Some(Ordering::Less) {
        clause.literals[i].flip();
        orientations(clause, i + 1, visit);
        clause.literals[i].flip();
    }
}
/// Order signed terms only when specialization cannot change the decision.
/// A decision must hold for every well-typed substitution. A variable can
/// acquire a compound head of a different type, even inside an application.
/// Return None when specialization may change the relative order.
pub fn sub_invariant_term_cmp(
    left: &Term,
    left_neg: bool,
    right: &Term,
    right_neg: bool,
) -> Option<Ordering> {
    let fixed = left
        .get_term_type()
        .cmp(&right.get_term_type())
        .then(left_neg.cmp(&right_neg));
    if fixed != Ordering::Equal {
        return Some(fixed);
    }
    if left == right {
        return Some(Ordering::Equal);
    }
    if left.head().is_variable() || right.head().is_variable() {
        return None;
    }
    let heads = left
        .get_head_type()
        .cmp(&right.get_head_type())
        .then(left.head().cmp(&right.head()))
        .then(left.args().len().cmp(&right.args().len()));
    if heads != Ordering::Equal {
        return Some(heads);
    }
    for (a, b) in left.args().iter().zip(right.args()) {
        match sub_invariant_term_cmp(a, false, b, false)? {
            Ordering::Equal => (),
            order => return Some(order),
        }
    }
    Some(Ordering::Equal)
}

#[cfg(test)]
mod order_tests {
    #[test]
    fn a_nested_variable_does_not_fix_the_order_of_its_future_head() {
        let pattern = Term::parse("g2(x0)");
        let mut middle = Term::parse("g2(g4(c1))");
        let t = middle.get_arg(0);
        middle = middle.replace_at_path(
            &[0],
            Term::new(
                t.get_term_type(),
                crate::term::TypeId::new(6),
                t.head(),
                t.args().to_vec(),
            ),
        );
        let cmp = |left: &Term| sub_invariant_term_cmp(left, false, &middle, false);
        assert_eq!(cmp(&pattern), None);
        for (name, expected) in [
            ("g2(g3(c1))", Ordering::Less),
            ("g2(g5(c1))", Ordering::Greater),
        ] {
            let mut instance = Term::parse(name);
            let t = instance.get_arg(0);
            instance = instance.replace_at_path(
                &[0],
                Term::new(
                    t.get_term_type(),
                    crate::term::TypeId::new(6),
                    t.head(),
                    t.args().to_vec(),
                ),
            );
            assert_eq!(cmp(&instance), Some(expected));
        }
    }
    #[test]
    fn typed_identity_accepts_a_compound_variable_but_not_a_fixed_local() {
        let general: Clause = serde_json::from_str(
            r#"{
  "literals": [{
    "positive": true,
    "left": {"term_type":2,"head_type":6,"head":{"GlobalConstant":12},"args":[{"term_type":2,"head_type":2,"head":{"GlobalConstant":1},"args":[]},{"term_type":2,"head_type":2,"head":{"Variable":0},"args":[]}]},
    "right": {"term_type":2,"head_type":2,"head":{"Variable":0},"args":[]}
  }]
}"#,
        )
        .unwrap();
        let special: Clause = serde_json::from_str(
            r#"{
  "literals": [{
    "positive": true,
    "left": {"term_type":2,"head_type":6,"head":{"GlobalConstant":12},"args":[{"term_type":2,"head_type":2,"head":{"GlobalConstant":1},"args":[]},{"term_type":2,"head_type":6,"head":{"GlobalConstant":12},"args":[{"term_type":2,"head_type":2,"head":{"LocalConstant":2},"args":[]},{"term_type":2,"head_type":2,"head":{"LocalConstant":3},"args":[]}]}]},
    "right": {"term_type":2,"head_type":6,"head":{"GlobalConstant":12},"args":[{"term_type":2,"head_type":2,"head":{"LocalConstant":2},"args":[]},{"term_type":2,"head_type":2,"head":{"LocalConstant":3},"args":[]}]}
  }]
}"#,
        )
        .unwrap();
        let mut fixed = general.clone();
        let l = &mut fixed.literals[0];
        l.left = l.left.replace_at_path(
            &[1],
            Term::atom(
                l.left.get_arg(1).get_term_type(),
                crate::atom::Atom::Symbol(crate::atom::Symbol::ScopedConstant(2)),
            ),
        );
        l.right = Term::atom(
            l.right.get_term_type(),
            crate::atom::Atom::Symbol(crate::atom::Symbol::ScopedConstant(2)),
        );
        let mut set = GeneralizationSet::new();
        set.insert(fixed, 0);
        assert_eq!(set.find_generalization(special.clone()), None);
        set.insert(general, 1);
        assert_eq!(set.find_generalization(special), Some(1));
    }
    #[test]
    fn compound_generalization_survives_neighboring_patterns() {
        let mut clause_set = GeneralizationSet::new();
        let clauses = vec![
            "g1 != g0(x0)",
            "g0(s0(x0)) = x0 or g1 = x0",
            "g0(s0(x0)) != g1 or g1 = x0",
            "g0(x0) != g0(x1) or x0 = x1",
            "not x0(g1) or x0(s1(x0)) or x0(x1)",
            "not x0(g0(s1(x0))) or not x0(g1) or x0(x1)",
            "g1 != x0 or g12(x1, x0) = x1",
            "g12(x0, g1) = x0",
            "g0(x0) != x1 or g0(g12(x2, x0)) = g12(x2, x1)",
            "g12(x0, g0(x1)) = g0(g12(x0, x1))",
            "g12(x0, g1) = x0",
            "g12(g1, x0) = x0",
            "g12(x0, g0(x1)) = g0(g12(x0, x1))",
            "g12(g0(x0), x1) = g0(g12(x0, x1))",
            "g12(x0, g2) = g0(x0)",
            "g12(g2, x0) = g0(x0)",
            "g0(x0) != x0",
            "g0(g0(x0)) != x0",
            "g12(x0, x1) = g12(x1, x0)",
            "not c0(x0, x1, x2) or g12(x0, g12(x1, x2)) = g12(g12(x0, x1), x2)",
            "g12(x0, g12(x1, x2)) != g12(g12(x0, x1), x2) or c0(x0, x1, x2)",
            "c0(x0, c2, c3) = c1(x0)",
            "not c1(x0) or c1(g0(x0))",
        ];
        for (i, clause) in clauses.into_iter().enumerate() {
            clause_set.insert(Clause::parse(clause), i);
        }

        // This should be a specialization of g12(g1, x0) = x0
        let special = Clause::parse("g12(g1, g12(c2, c3)) = g12(c2, c3)");
        assert_eq!(clause_set.find_generalization(special), Some(11));
    }
    #[test]
    fn compound_substitution_must_agree_on_both_sides() {
        let mut clause_set = GeneralizationSet::new();
        let general = Clause::parse("g2(g1, x0) = x0");
        clause_set.insert(general, 1);
        let special = Clause::parse("g2(g1, g2(c2, c3)) = g2(c2, c3)");
        assert_eq!(clause_set.find_generalization(special), Some(1));
        let mismatch = Clause::parse("g2(g1, g2(c2, c3)) = g2(c3, c2)");
        assert_eq!(clause_set.find_generalization(mismatch), None);
    }
    #[test]
    fn substituted_arguments_can_exchange_the_first_two_literals() {
        let mut set = GeneralizationSet::new();
        set.insert(Clause::parse("c0(x0) or c0(c2) or c1(x0)"), 3);
        for arg in ["c1", "c3"] {
            let query = format!("c0(c2) or c1({arg}) or c0({arg})");
            assert_eq!(set.find_generalization(Clause::parse(&query)), Some(3));
        }
        assert_eq!(
            set.find_generalization(Clause::parse("c0(c2) or c1(c1) or c0(c3)")),
            None
        );
    }
    #[test]
    fn empty_clauses_have_one_order() {
        let mut set = GeneralizationSet::new();
        set.insert(Clause::impossible(), 7);
        assert_eq!(set.find_generalization(Clause::impossible()), Some(7));
    }

    #[test]
    fn directions_are_selected_after_substitution() {
        let mut set = GeneralizationSet::new();
        set.insert(Clause::parse("c2 = x8"), 4);
        for query in ["c1 = c2", "c3 = c2", "c2 = c3(c5)"] {
            assert_eq!(set.find_generalization(Clause::parse(query)), Some(4));
        }
        assert_eq!(set.find_generalization(Clause::parse("x0 = c2")), None);
    }

    use super::*;
    #[test]
    fn a_bare_variable_can_acquire_a_new_head_type() {
        let x = Term::parse("x7");
        let mut f = Term::parse("c1(c0)");
        f = Term::new(
            f.get_term_type(),
            crate::term::TypeId::new(4),
            f.head(),
            f.args().to_vec(),
        );
        assert_eq!(sub_invariant_term_cmp(&x, false, &f, false), None);
        assert_eq!(
            sub_invariant_term_cmp(&x, true, &f, false),
            Some(Ordering::Greater)
        );
        assert_eq!(
            sub_invariant_term_cmp(&x, false, &x, false),
            Some(Ordering::Equal)
        );
        assert_eq!(
            sub_invariant_term_cmp(&Term::parse("c2"), false, &Term::parse("c1"), false),
            Some(Ordering::Greater)
        );
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn partial_heads_share_one_prefix_across_literals() {
        let mut set = GeneralizationSet::new();
        set.insert(Clause::parse("x0(c1) or not x0(c2)"), 7);
        for (query, expected) in [
            ("not c3(c4, c2) or c3(c4, c1)", Some(7)),
            ("not c3(c5, c2) or c3(c4, c1)", None),
            ("not c3(c4, c2) or c6(c4, c1)", None),
            ("c3(c4, c2) or c3(c4, c1)", None),
            ("not c3(x0, c2) or c3(x0, c1)", None),
        ] {
            assert_eq!(
                set.find_generalization(Clause::parse(query)),
                expected,
                "{query}"
            );
        }
    }
    #[test]
    #[cfg(feature = "legacy-pattern-tree")]
    fn index_fallbacks_by_sign_and_type() {
        let mut set = GeneralizationSet::new();
        set.insert(Clause::parse("c1(x0)"), 0);
        assert!(set.partial.is_empty());
        let mut positive = Clause::parse("x0(c1)");
        let mut negative = positive.clone();
        negative.literals[0].positive = false;
        set.insert(negative, 1);
        set.insert(positive.clone(), 2);
        let lit = &mut positive.literals[0];
        for t in [&mut lit.left, &mut lit.right] {
            *t = Term::new(
                crate::term::TypeId::new(t.get_term_type().as_u16() + 1),
                t.get_head_type(),
                t.head(),
                t.args().to_vec(),
            );
        }
        set.insert(positive, 3);
        assert_eq!(set.partial.len(), 3);
    }
    #[test]
    fn distinguish_applied_variables_from_variable_arguments() {
        assert!(!Clause::parse("c1(x0) or x1 = c2").has_any_applied_variable());
        assert!(Clause::parse("c1(c2) or c3 = c4(x0(c5, c6))").has_any_applied_variable());
        assert!(Clause::parse("not x0(c1)").has_any_applied_variable());
    }
    #[test]
    fn different_heads_decide_before_arguments() {
        let a = Term::parse("c1(x0)");
        let b = Term::parse("c2(x0, x1)");
        assert_eq!(
            sub_invariant_term_cmp(&a, false, &b, false),
            Some(Ordering::Less)
        );
        assert_eq!(
            sub_invariant_term_cmp(&a, false, &Term::parse("c1(c2)"), false),
            None
        );
    }

    use super::*;

    #[test]
    fn test_clause_set_basic_generalization() {
        let mut clause_set = GeneralizationSet::new();

        let general_clause = Clause::parse("c0(x0, c1) or c2(c3, x0)");
        clause_set.insert(general_clause, 1);

        let special_clause = Clause::parse("c2(c3, c3) or c0(c3, c1)");
        let result = clause_set.find_generalization(special_clause);
        assert_eq!(result, Some(1), "Should find the generalization");
    }

    #[test]
    fn test_clause_set_reordered_literals() {
        let mut clause_set = GeneralizationSet::new();

        let clause = Clause::parse("c0(x0) or c1(c2, x0) or c3(x0, c4)");
        clause_set.insert(clause, 2);

        let special1 = Clause::parse("c1(c2, c5) or c3(c5, c4) or c0(c5)");
        assert_eq!(clause_set.find_generalization(special1), Some(2));

        let special2 = Clause::parse("c3(c6, c4) or c0(c6) or c1(c2, c6)");
        assert_eq!(clause_set.find_generalization(special2), Some(2));
    }

    #[test]
    fn test_clause_set_flipped_equality() {
        let mut clause_set = GeneralizationSet::new();

        let clause = Clause::parse("x0 = c0 or c1(x0)");
        clause_set.insert(clause, 3);

        let special = Clause::parse("c2 = c0 or c1(c2)");
        assert_eq!(clause_set.find_generalization(special), Some(3));

        let special2 = Clause::parse("c0 = c3 or c1(c3)");
        assert_eq!(clause_set.find_generalization(special2), Some(3));
    }

    #[test]
    fn test_clause_set_no_generalization() {
        let mut clause_set = GeneralizationSet::new();

        let clause = Clause::parse("c0(c1, c2) or c3(c4)");
        clause_set.insert(clause, 4);

        let no_match1 = Clause::parse("c0(c1, c4) or c3(c4)");
        assert_eq!(clause_set.find_generalization(no_match1), None);

        let no_match2 = Clause::parse("c0(c2, c1) or c3(c4)");
        assert_eq!(clause_set.find_generalization(no_match2), None);
    }

    #[test]
    fn test_clause_set_multiple_variables() {
        let mut clause_set = GeneralizationSet::new();

        let clause = Clause::parse("c0(x0, x1) or c1(x1, x0)");
        clause_set.insert(clause, 5);

        let special1 = Clause::parse("c0(c2, c3) or c1(c3, c2)");
        assert_eq!(clause_set.find_generalization(special1), Some(5));

        let special2 = Clause::parse("c1(c4, c5) or c0(c5, c4)");
        assert_eq!(clause_set.find_generalization(special2), Some(5));

        let no_match = Clause::parse("c0(c2, c3) or c1(c4, c5)");
        assert_eq!(clause_set.find_generalization(no_match), None);
    }

    #[test]
    fn test_clause_set_single_literal() {
        let mut clause_set = GeneralizationSet::new();

        let clause1 = Clause::parse("c0(x0, c1)");
        clause_set.insert(clause1, 6);

        let clause2 = Clause::parse("x0 = c1");
        clause_set.insert(clause2, 7);

        assert_eq!(
            clause_set.find_generalization(Clause::parse("c0(c2, c1)")),
            Some(6)
        );
        assert_eq!(
            clause_set.find_generalization(Clause::parse("c2 = c1")),
            Some(7)
        );
        assert_eq!(
            clause_set.find_generalization(Clause::parse("c1 = c2")),
            Some(7)
        );
    }

    #[test]
    fn test_clause_set_negated_literals() {
        let mut clause_set = GeneralizationSet::new();

        let clause = Clause::parse("c0 = x0 or x1 != c1");
        clause_set.insert(clause, 1);

        let special1 = Clause::parse("c0 = c2 or c3 != c1");
        assert_eq!(clause_set.find_generalization(special1), Some(1));

        let special2 = Clause::parse("c4 != c1 or c0 = c4");
        assert_eq!(clause_set.find_generalization(special2), Some(1));

        let special3 = Clause::parse("c0 = c5 or c1 != c5");
        assert_eq!(clause_set.find_generalization(special3), Some(1));
    }

    #[test]
    fn test_clause_set_no_positive_negative_confusion() {
        let mut clause_set = GeneralizationSet::new();

        let positive_clause = Clause::parse("x0 = c0");
        clause_set.insert(positive_clause, 1);

        let negative_clause = Clause::parse("x0 != c1");
        clause_set.insert(negative_clause, 2);

        assert_eq!(
            clause_set.find_generalization(Clause::parse("c2 = c0")),
            Some(1)
        );

        assert_eq!(
            clause_set.find_generalization(Clause::parse("c3 != c1")),
            Some(2)
        );

        assert_eq!(
            clause_set.find_generalization(Clause::parse("c2 != c0")),
            None
        );

        assert_eq!(
            clause_set.find_generalization(Clause::parse("c3 = c1")),
            None
        );
    }

    #[test]
    fn test_clause_set_mixed_positive_negative() {
        let mut clause_set = GeneralizationSet::new();

        let clause = Clause::parse("not c0(x0) or c1(x0, x1) or x1 != c2");
        clause_set.insert(clause, 1);

        let special1 = Clause::parse("not c0(c3) or c1(c3, c4) or c4 != c2");
        assert_eq!(clause_set.find_generalization(special1), Some(1));

        let special2 = Clause::parse("c1(c5, c6) or c6 != c2 or not c0(c5)");
        assert_eq!(clause_set.find_generalization(special2), Some(1));

        let wrong1 = Clause::parse("c0(c3) or c1(c3, c4) or c4 != c2");
        assert_eq!(clause_set.find_generalization(wrong1), None);

        let wrong2 = Clause::parse("not c0(c3) or not c1(c3, c4) or c4 != c2");
        assert_eq!(clause_set.find_generalization(wrong2), None);
    }

    #[test]
    fn test_clause_set_all_negative() {
        let mut clause_set = GeneralizationSet::new();

        let clause = Clause::parse("x0 != c0 or x1 != c1 or x0 != x1");
        clause_set.insert(clause, 1);

        let special = Clause::parse("c2 != c0 or c3 != c1 or c2 != c3");
        assert_eq!(clause_set.find_generalization(special), Some(1));

        let special2 = Clause::parse("c4 != c5 or c4 != c0 or c5 != c1");
        assert_eq!(clause_set.find_generalization(special2), Some(1));
    }

    #[test]
    fn test_clause_set_boolean_negation() {
        let mut clause_set = GeneralizationSet::new();

        let clause = Clause::parse("not c0(x0) or c1(x0)");
        clause_set.insert(clause, 1);

        let special = Clause::parse("not c0(c2) or c1(c2)");
        assert_eq!(clause_set.find_generalization(special), Some(1));

        let special2 = Clause::parse("c1(c3) or not c0(c3)");
        assert_eq!(clause_set.find_generalization(special2), Some(1));

        let wrong = Clause::parse("c0(c2) or c1(c2)");
        assert_eq!(clause_set.find_generalization(wrong), None);
    }
}

impl GeneralizationSet {
    pub fn insert_in(
        &mut self,
        clause: Clause,
        id: usize,
        local: &crate::kernel::local_context::LocalContext,
        kernel: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<(), &'static str> {
        clause.validate_in(local, kernel)?;
        self.insert(clause, id);
        Ok(())
    }
    pub fn find_in(
        &self,
        clause: &Clause,
        kernel: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<Option<usize>, &'static str> {
        clause.validate_in(&crate::kernel::local_context::LocalContext::empty(), kernel)?;
        let Some(query) = Self::prepare_query(clause) else {
            return Ok(None);
        };
        Ok(self.find_ordered(&query))
    }
    pub(crate) fn prepare_query(clause: &Clause) -> Option<Clause> {
        let mut query = clause.clone();
        Self::order_query(&mut query)?;
        Some(query)
    }
}
#[test]
fn prepared_queries_keep_ground_order_and_reject_unknown_symbols() {
    use crate::kernel::{kernel_context::KernelContext, local_context::LocalContext};
    let k = KernelContext::new();
    let mut set = GeneralizationSet::new();
    let pattern = Clause {
        literals: vec![Literal::positive(Term::atom(
            crate::term::BOOL,
            crate::atom::Atom::Variable(0),
        ))],
    };
    let local = LocalContext::new(vec![crate::term::BOOL]);
    set.insert_in(pattern, 7, &local, &k).unwrap();
    let c = Clause {
        literals: vec![Literal::positive(Term::new_true())],
    };
    assert_eq!(GeneralizationSet::prepare_query(&c).as_ref(), Some(&c));
    assert_eq!(set.find_in(&c, &k), Ok(Some(7)));
    assert!(set.find_in(&Clause::parse("c0 = c1"), &k).is_err());
}
