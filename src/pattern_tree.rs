// Modified for Venticorn.
pub use crate::application_tree::ApplicationTree as PatternTree;
use crate::clause::Clause;
use crate::literal::Literal;
#[cfg(test)]
use crate::{atom::Atom, term::Term};
/// The LiteralSet stores a bunch of literals in a way that makes it quick to check whether
/// the set contains a generalization for a new literal.
#[derive(Clone)]
pub struct LiteralSet {
    // Sign, step ID and direction relative to the original literal.
    tree: PatternTree<(bool, usize, bool)>,
}

impl LiteralSet {
    pub fn new() -> LiteralSet {
        LiteralSet {
            tree: PatternTree::new(),
        }
    }

    /// Store the supplied direction and any reverse direction that could match
    /// after substitution. Inserting the opposite sign replaces the old entry.
    pub fn insert(&mut self, literal: &Literal, id: usize) {
        self.tree
            .insert_pair(&literal.left, &literal.right, (literal.positive, id, false));
        if !literal.strict_kbo() {
            let (right, left) = literal.normalized_reversed();
            self.tree
                .insert_pair(&right, &left, (literal.positive, id, true));
        }
    }

    /// Match sign and source step without retaining the orientation.
    pub fn find_generalization(&self, literal: &Literal) -> Option<(bool, usize)> {
        self.find_with_direction(literal)
            .map(|(sign, id, _)| (sign, id))
    }

    pub fn find_with_direction(&self, literal: &Literal) -> Option<(bool, usize, bool)> {
        let &(sign, id, reversed) = self.tree.find_pair(&literal.left, &literal.right)?;
        Some((sign == literal.positive, id, reversed))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn depth_cutoff_never_reports_a_partial_match() {
        for (levels, expected) in [(48, true), (49, false)] {
            let mut term = Term::parse("c1");
            for _ in 0..levels {
                term = Term::new(
                    crate::term::TypeId::new(0),
                    crate::term::TypeId::new(0),
                    Term::parse("c2").head(),
                    vec![term],
                );
            }
            let pattern = Term::parse("c0(x0, c1)").replace_at_path(&[1], term);
            let query = pattern.replace_at_path(&[0], Term::parse("c3"));
            let mut tree = PatternTree::new();
            tree.insert_term(&pattern, 7);

            assert_eq!(tree.find_term(&query).copied(), expected.then_some(7));
        }
    }
    #[test]
    fn ordered_clauses_share_substitutions_and_require_matching_categories() {
        fn example(x: &str, y: &str) -> Clause {
            // Preserve the chosen direction. Canonical literal ordering can
            // change when a variable is replaced with a heavier ground term.
            let make = |positive, head: &str, arg: &str, right: &str| Literal {
                positive,
                left: Term::parse(&format!("{head}({arg})")),
                right: Term::parse(right),
            };
            Clause {
                literals: vec![make(true, "c1", x, "c2"), make(false, "c3", y, "c4")],
            }
        }
        let mut tree = PatternTree::new();
        tree.insert_clause(example("x7", "x7"), 17);
        let mut query = example("c5", "c5");
        assert_eq!(tree.find_clause(&query), Some(&17));
        assert_eq!(tree.find_clause(&example("c5", "c6")), None);
        let mut reversed = query.clone();
        let first = &mut reversed.literals[0];
        std::mem::swap(&mut first.left, &mut first.right);
        assert_eq!(tree.find_clause(&reversed), None);
        query.literals[1].positive = true;
        assert_eq!(tree.find_clause(&query), None);
        query.literals[1].positive = false;
        let t = &query.literals[1].left;
        query.literals[1].left = Term::new(
            crate::term::TypeId::new(2),
            t.get_head_type(),
            t.head(),
            t.args().to_vec(),
        );
        let t = &query.literals[1].right;
        query.literals[1].right = Term::new(
            crate::term::TypeId::new(2),
            t.get_head_type(),
            t.head(),
            t.args().to_vec(),
        );
        assert_eq!(tree.find_clause(&query), None);
        query.literals.pop();
        assert_eq!(tree.find_clause(&query), None);
    }

    #[test]
    fn empty_clauses_pairs_and_unit_clauses_have_distinct_keys() {
        let mut tree = PatternTree::new();
        let unit = Clause::parse("c1 = c2");
        let l = &unit.literals[0];
        tree.insert_pair(&l.left, &l.right, 1);
        assert_eq!(tree.find_clause(&Clause::impossible()), None);
        tree.insert_clause(Clause::impossible(), 2);
        tree.insert_clause(unit.clone(), 3);
        assert_eq!(tree.find_pair(&l.left, &l.right), Some(&1));
        assert_eq!(tree.find_clause(&Clause::impossible()), Some(&2));
        assert_eq!(tree.find_clause(&unit), Some(&3));
    }

    #[test]
    fn test_literal_set() {
        let mut set = LiteralSet::new();
        set.insert(&Literal::parse("c0(x0, c1) = x0"), 7);

        let lit = Literal::parse("c0(x0, c1) = x0");
        assert!(set.find_generalization(&lit).unwrap().0);

        let lit = Literal::parse("c0(c2, c1) = c2");
        assert!(set.find_generalization(&lit).unwrap().0);

        let lit = Literal::parse("c0(x0, x1) = x0");
        assert!(set.find_generalization(&lit).is_none());

        let lit = Literal::parse("c0(x0, c1) != x0");
        assert!(!set.find_generalization(&lit).unwrap().0);

        set.insert(&Literal::parse("x0 = x0"), 8);

        let lit = Literal::parse("x0 = c0");
        assert!(set.find_generalization(&lit).is_none());

        let lit = Literal::parse("c0 = x0");
        assert!(set.find_generalization(&lit).is_none());

        let lit = Literal::parse("c0 = c0");
        assert!(set.find_generalization(&lit).unwrap().0);
    }

    #[test]
    fn matching_records_the_selected_direction() {
        let mut set = LiteralSet::new();
        // Distinct fixed arguments distinguish the two index entries.
        let pattern = Literal::parse("c0(x0, c1) = c0(c1, x0)");
        set.insert(&pattern, 42);
        let mut query = Literal::parse("c0(c4, c1) != c0(c1, c4)");
        let (sign, id, direction) = set.find_with_direction(&query).unwrap();
        assert!(!sign);
        assert_eq!(id, 42);
        query.flip();
        assert_eq!(
            set.find_with_direction(&query),
            Some((false, 42, !direction))
        );
    }
    #[test]
    fn test_literal_set_literal_reversing() {
        let mut set = LiteralSet::new();
        set.insert(&Literal::parse("c0(x0, x0, x1) = c0(x1, x0, x0)"), 7);
        let lit = Literal::parse("c0(c2, c1, c1) = c0(c1, c1, c2)");
        assert!(set.find_generalization(&lit).unwrap().0);
    }
}

impl<T> PatternTree<T> {
    /// Validate both sides before constructing the type and polarity prefix.
    pub fn insert_clause_in(
        &mut self,
        clause: Clause,
        value: T,
        local: &crate::kernel::local_context::LocalContext,
        kernel: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<(), &'static str> {
        clause.validate_in(local, kernel)?;
        self.insert_clause(clause, value);
        Ok(())
    }
    pub fn find_clause_in(
        &self,
        clause: &Clause,
        local: &crate::kernel::local_context::LocalContext,
        kernel: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<Option<&T>, &'static str> {
        clause.validate_in(local, kernel)?;
        Ok(self.find_clause(clause))
    }
}
#[test]
fn invalid_types_never_enter_pattern_keys() {
    use crate::kernel::{kernel_context::KernelContext, local_context::LocalContext};
    let k = KernelContext::new();
    let local = LocalContext::new(vec![crate::term::BOOL]);
    let x = Term::atom(crate::term::BOOL, Atom::Variable(0));
    let c = Clause {
        literals: vec![Literal::positive(x)],
    };
    let mut tree = PatternTree::new();
    assert!(tree
        .insert_clause_in(c.clone(), 1, &LocalContext::empty(), &k)
        .is_err());
    assert!(tree.find_clause(&c).is_none());
    tree.insert_clause_in(c.clone(), 2, &local, &k).unwrap();
    assert!(tree.find_clause_in(&c, &LocalContext::empty(), &k).is_err());
    let g = Clause {
        literals: vec![Literal::positive(Term::new_true())],
    };
    assert_eq!(tree.find_clause_in(&g, &local, &k).unwrap(), Some(&2));
}
