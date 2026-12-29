// Modified for Venticorn.
//! Typed discrimination tree for applications. Edges separate result types,
//! function signatures and symbols. A variable consumes a whole borrowed term.
use crate::{
    atom::{Atom, AtomId},
    term::{ClosedType, Term},
};
use crate::{clause::Clause, literal::Literal};
use fxhash::FxHashMap;

// Count discrimination edges, including application heads and prefixes.
const MAX_MATCH_EDGES: usize = 500;
#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq)]
enum Edge {
    Clause(usize),
    Polarity(bool),
    Application(ClosedType, ClosedType, usize),
    Symbol(Atom, ClosedType),
    Slot(AtomId, ClosedType),
}
// Disjoint entry points keep categories separate without a marker per key.
const CLAUSES: usize = 0;
const TERMS: usize = 1;
const PAIRS: usize = 2;
#[derive(Clone, Default)]
struct Node {
    children: FxHashMap<Edge, usize>,
    // Only variable-headed patterns can accept a longer application.
    // Keep these few alternatives in insertion order, off the common path.
    applied: Option<Vec<(ClosedType, ClosedType, usize, usize)>>,
    value: Option<usize>,
    has_slots: bool,
}
#[derive(Clone)]
pub struct Pdt<T> {
    nodes: Vec<Node>,
    values: Vec<T>,
}
#[derive(Clone, Copy)]
pub(crate) enum Task<'a> {
    Term(&'a Term),
    Prefix(&'a Term, usize, ClosedType),
}
impl<T> Default for Pdt<T> {
    fn default() -> Self {
        Self::new()
    }
}
impl<T> Pdt<T> {
    pub fn new() -> Self {
        Self {
            nodes: vec![Node::default(); 3],
            values: Vec::new(),
        }
    }
    fn edge(&mut self, id: usize, e: Edge) -> usize {
        if let Some(index) = self.nodes[id].children.get(&e) {
            return *index;
        }
        let next = self.nodes.len();
        self.nodes.push(Node::default());
        self.nodes[id].has_slots |= matches!(e, Edge::Slot(..));
        self.nodes[id].children.insert(e, next);
        next
    }
    fn store<'a>(
        &mut self,
        mut id: usize,
        terms: impl Iterator<Item = &'a Term>,
        update: impl FnOnce(Option<&mut T>, FxHashMap<AtomId, AtomId>) -> Option<T>,
    ) {
        fn encode<T>(
            tree: &mut Pdt<T>,
            mut id: usize,
            t: &Term,
            slots: &mut FxHashMap<AtomId, AtomId>,
        ) -> usize {
            if !t.is_atomic() {
                let (result, head, arity) = (t.get_term_type(), t.get_head_type(), t.num_args());
                let next = tree.edge(id, Edge::Application(result, head, arity));
                if matches!(t.head(), Atom::Variable(_)) {
                    let entries = tree.nodes[id].applied.get_or_insert_with(Default::default);
                    if !entries.iter().any(|e| e.3 == next) {
                        entries.push((result, head, arity, next));
                    }
                }
                id = next;
            }
            let edge = match t.head() {
                Atom::Variable(v) => {
                    let next = slots.len();
                    Edge::Slot(
                        *slots
                            .entry(v)
                            .or_insert_with(|| AtomId::try_from(next).expect("variable limit")),
                        t.get_head_type(),
                    )
                }
                a => Edge::Symbol(a, t.get_head_type()),
            };
            id = tree.edge(id, edge);
            for arg in t.args() {
                id = encode(tree, id, arg, slots);
            }
            id
        }
        let mut slots = FxHashMap::default();
        for t in terms {
            id = encode(self, id, t, &mut slots);
        }
        let index = self.nodes[id].value;
        if let Some(value) = update(index.map(|i| &mut self.values[i]), slots) {
            if let Some(i) = index {
                self.values[i] = value;
            } else {
                self.nodes[id].value = Some(self.values.len());
                self.values.push(value);
            }
        }
    }
    pub fn insert_term(&mut self, t: &Term, value: T) {
        self.store(TERMS, std::iter::once(t), |_, _| Some(value));
    }
    pub fn insert_pair(&mut self, a: &Term, b: &Term, value: T) {
        self.store(PAIRS, [a, b].into_iter(), |_, _| Some(value));
    }
    pub fn find_term(&self, t: &Term) -> Option<&T> {
        self.find(TERMS, vec![Task::Term(t)])
    }
    pub fn find_pair(&self, a: &Term, b: &Term) -> Option<&T> {
        self.find(PAIRS, vec![Task::Term(b), Task::Term(a)])
    }
    fn find(&self, root: usize, mut tasks: Vec<Task<'_>>) -> Option<&T> {
        self.walk(
            root,
            &mut tasks,
            &mut vec![],
            MAX_MATCH_EDGES,
            &mut |_, _| true,
        )
        .map(|id| &self.values[id])
    }
    fn walk<'a>(
        &self,
        id: usize,
        tasks: &mut Vec<Task<'a>>,
        slots: &mut Vec<Task<'a>>,
        remaining: usize,
        select: &mut impl FnMut(&T, &[Task<'a>]) -> bool,
    ) -> Option<usize> {
        let node = &self.nodes[id];
        if tasks.is_empty() {
            return node.value.filter(|&i| select(&self.values[i], slots));
        }
        if remaining == 0 {
            tracing::debug!(
                limit = MAX_MATCH_EDGES,
                "pattern lookup exhausted the edge budget"
            );
            return None;
        }
        let task = tasks.pop().unwrap();
        let len = tasks.len();
        let (term, ty) = match task {
            Task::Term(t) => (t, t.get_term_type()),
            Task::Prefix(t, _, ty) => (t, ty),
        };
        // Concrete function edges cannot introduce or reuse a binding.
        if node.has_slots {
            for i in 0..=slots.len() {
                let Ok(v) = AtomId::try_from(i) else { break };
                let Some(&next) = node.children.get(&Edge::Slot(v, ty)) else {
                    continue;
                };
                let fresh = i == slots.len();
                if fresh {
                    slots.push(task);
                } else if !slots[i].same(task) {
                    continue;
                }
                let found = self.walk(next, tasks, slots, remaining - 1, select);
                if fresh {
                    slots.pop();
                }
                if found.is_some() {
                    tasks.push(task);
                    return found;
                }
            }
        }
        let args = term.args();
        let edge = match task {
            Task::Term(t) if !args.is_empty() => {
                Edge::Application(ty, t.get_head_type(), args.len())
            }
            // A nonempty prefix is eligible only for a slot binding.
            Task::Prefix(_, n, _) if n > 0 => {
                tasks.push(task);
                return None;
            }
            _ => Edge::Symbol(term.head(), ty),
        };
        let mut found = node.children.get(&edge).and_then(|&next| {
            if matches!(edge, Edge::Application(..)) {
                Task::push_application(tasks, term, 0, term.get_head_type());
            }
            self.walk(next, tasks, slots, remaining - 1, select)
        });
        tasks.truncate(len);
        if found.is_none() && matches!(edge, Edge::Application(..)) {
            if let Some(entries) = &node.applied {
                for &(result, head, arity, next) in entries.iter() {
                    if result != ty || arity >= args.len() {
                        continue;
                    }
                    // The result and every trailing argument must match.
                    // Together they determine the type of the prefix.
                    let split = args.len() - arity;
                    Task::push_application(tasks, term, split, head);
                    found = self.walk(next, tasks, slots, remaining - 1, select);
                    tasks.truncate(len);
                    if found.is_some() {
                        break;
                    }
                }
            }
        }
        tasks.push(task);
        found
    }
}
impl<'a> Task<'a> {
    // Push the final arguments in reverse so the borrowed function part
    // is matched first, including any reference to an earlier binding.
    fn push_application(tasks: &mut Vec<Self>, term: &'a Term, split: usize, ty: ClosedType) {
        tasks.extend(term.args()[split..].iter().rev().map(Self::Term));
        tasks.push(Self::Prefix(term, split, ty));
    }
    fn parts(self) -> (Atom, ClosedType, ClosedType, &'a [Term]) {
        match self {
            Self::Term(t) => (t.head(), t.get_head_type(), t.get_term_type(), t.args()),
            Self::Prefix(t, n, result) => (t.head(), t.get_head_type(), result, &t.args()[..n]),
        }
    }
    fn same(self, other: Self) -> bool {
        self.parts() == other.parts()
    }
}
#[test]
fn whole_terms_and_pairs_use_independent_namespaces() {
    let mut tree = Pdt::new();
    let x = Term::parse("x4");
    let c = Term::parse("c0(c1)");
    tree.insert_term(&x, 1);
    tree.insert_pair(&x, &x, 2);
    assert_eq!(tree.find_term(&c), Some(&1));
    assert_eq!(tree.find_pair(&c, &c), Some(&2));
    assert_eq!(tree.find_pair(&c, &Term::parse("c0(c2)")), None);
    assert_eq!(tree.find_term(&Term::new_true()), None);
}

#[test]
fn a_failed_variable_branch_restores_the_nested_query() {
    let mut tree = Pdt::new();
    let pattern = Term::parse("c1(x0)");
    let query = Term::parse("c1(c2(c3))");
    let other = Term::parse("c5");
    tree.insert_pair(&Term::parse("x0"), &Term::parse("x0"), 1);
    tree.insert_pair(&pattern, &other, 42);
    assert_eq!(tree.find_pair(&query, &other), Some(&42));
    assert_eq!(tree.find_pair(&query, &query), Some(&1));
    assert_eq!(tree.find_pair(&query, &Term::parse("c6")), None);
}

impl<T> Pdt<T> {
    fn signature(c: &crate::clause::Clause) -> impl Iterator<Item = Edge> + '_ {
        std::iter::once(Edge::Clause(c.len()))
            .chain(c.literals.iter().map(|l| Edge::Polarity(l.positive)))
    }
    /// The caller supplies an admissible ordering of literals and sides.
    pub fn insert_clause(&mut self, c: crate::clause::Clause, value: T) {
        self.insert_ordered(&c, value);
    }
    /// Encode directly from the current permutation before its caller restores it.
    pub(crate) fn insert_ordered(&mut self, c: &Clause, value: T) {
        let root = Self::signature(c).fold(CLAUSES, |id, e| self.edge(id, e));
        self.store(
            root,
            c.literals.iter().flat_map(|l| [&l.left, &l.right]),
            |_, _| Some(value),
        );
    }
    pub fn find_clause(&self, c: &crate::clause::Clause) -> Option<&T> {
        let root = Self::signature(c)
            .try_fold(CLAUSES, |id, e| self.nodes[id].children.get(&e).copied())?;
        let mut tasks = c
            .literals
            .iter()
            .rev()
            .flat_map(|l| [Task::Term(&l.right), Task::Term(&l.left)])
            .collect();
        self.walk(
            root,
            &mut tasks,
            &mut vec![],
            MAX_MATCH_EDGES,
            &mut |_, _| true,
        )
        .map(|id| &self.values[id])
    }
}
#[test]
fn empty_and_signed_clauses_have_their_own_paths() {
    use crate::clause::Clause;
    let mut tree = Pdt::new();
    tree.insert_clause(Clause::impossible(), 1);
    tree.insert_clause(Clause::parse("not c1(x0)"), 2);
    assert_eq!(tree.find_clause(&Clause::impossible()), Some(&1));
    assert_eq!(tree.find_clause(&Clause::parse("not c1(c2)")), Some(&2));
    assert_eq!(tree.find_clause(&Clause::parse("c1(c2)")), None);
}

#[test]
fn ordered_lookup_respects_shared_slots_and_orientation() {
    use crate::{clause::Clause, literal::Literal};
    let make = |x: &str, y: &str| Clause {
        literals: vec![
            Literal {
                positive: true,
                left: Term::parse(&format!("c1({x})")),
                right: Term::parse("c2"),
            },
            Literal {
                positive: false,
                left: Term::parse(&format!("c3({y})")),
                right: Term::parse("c4"),
            },
        ],
    };
    let mut new = Pdt::new();
    for (x, y, id) in [("x4", "x4", 1), ("c1", "x0", 2)] {
        new.insert_clause(make(x, y), id);
    }
    for x in ["c1", "c2", "c5(c3)"] {
        for y in ["c1", "c2", "c5(c3)"] {
            let mut q = make(x, y);
            assert_eq!(new.find_clause(&q).is_some(), x == y || x == "c1");
            q.literals[0].flip();
            assert_eq!(new.find_clause(&q), None);
        }
    }
}

impl<T> Pdt<Vec<T>> {
    /// Equivalent patterns share a leaf. Keep the original order of rules.
    pub fn insert_or_append(&mut self, t: &Term, value: T) {
        self.store(TERMS, std::iter::once(t), |values, _| match values {
            Some(v) => {
                v.push(value);
                None
            }
            None => Some(vec![value]),
        });
    }
    /// A callback can stop enumeration once it has a usable binding.
    /// Borrow the alternatives in insertion order without exposing storage.
    pub(crate) fn select_matches<'a>(
        &self,
        t: &'a Term,
        mut select: impl FnMut(&[T], &[Task<'a>]) -> bool,
    ) {
        {
            let root = TERMS;
            self.walk(
                root,
                &mut vec![Task::Term(t)],
                &mut vec![],
                MAX_MATCH_EDGES,
                &mut |rules, bindings| select(rules.as_slice(), bindings),
            );
        }
    }
}
impl Task<'_> {
    pub(crate) fn instantiate(self) -> Term {
        match self {
            Self::Term(t) => t.clone(),
            Self::Prefix(t, n, ty) => {
                Term::new(ty, t.get_head_type(), t.head(), t.args()[..n].to_vec())
            }
        }
    }
}
#[test]
fn overlapping_rules_share_a_leaf_but_restore_their_bindings() {
    let mut tree = Pdt::new();
    for (id, pattern) in ["c1(x0,c2)", "c1(x3,c2)", "c1(c2,x0)"].iter().enumerate() {
        tree.insert_or_append(&Term::parse(pattern), id);
    }
    let query = Term::parse("c1(c2,c2)");
    let mut matches = vec![];
    tree.select_matches(&query, |rules, slots| {
        assert_eq!(slots.len(), 1);
        assert_eq!(slots[0].instantiate(), Term::parse("c2"));
        matches.extend_from_slice(rules);
        false
    });
    assert_eq!(matches, [0, 1, 2]);
    tree.select_matches(&query, |rules, _| {
        assert_eq!(rules, &[0, 1]);
        true
    });
}

#[test]
fn a_shared_function_slot_can_capture_a_typed_application_prefix() {
    use crate::{
        acorn_type::AcornType,
        kernel::{kernel_context::KernelContext, local_context::LocalContext},
        term::BOOL,
    };
    let unary = AcornType::new_functional(vec![AcornType::Bool], AcornType::Bool);
    let binary = AcornType::new_functional(vec![AcornType::Bool, AcornType::Bool], AcornType::Bool);
    let (mut kernel, _) = KernelContext::test_constants(
        &[binary, unary.clone(), AcornType::Bool, AcornType::Bool],
        true,
    );
    let local = LocalContext::new(vec![kernel.add_type(&unary)]);
    let parse = |s| Term::parse_with_context(s, &local, &kernel).unwrap();
    let mut tree = Pdt::new();
    tree.insert_pair(&parse("x0(c2)"), &parse("x0"), 7);
    for f in ["c1", "c0(c2)", "c0(c1(c2))"] {
        let applied = match f {
            "c1" => "c1(c2)",
            "c0(c2)" => "c0(c2, c2)",
            _ => "c0(c1(c2), c2)",
        };
        assert_eq!(tree.find_pair(&parse(applied), &parse(f)), Some(&7));
    }
    assert_eq!(tree.find_pair(&parse("c0(c2, c2)"), &parse("c0(c3)")), None);
    assert_eq!(tree.find_pair(&parse("c0(c2, c3)"), &parse("c0(c2)")), None);
    let mut wrong = parse("c0(c2, c2)").args().to_vec();
    wrong[1] = Term::atom(crate::term::EMPTY, wrong[1].head());
    let bad = Term::new(BOOL, parse("c0").get_head_type(), parse("c0").head(), wrong);
    assert_eq!(tree.find_pair(&bad, &parse("c0(c2)")), None);
}
#[test]
fn partial_matches_do_not_duplicate_exact_rules_or_capture_constants() {
    let mut tree = Pdt::new();
    for (id, s) in ["x0(c2)", "c1(c2)", "x0(c3,c2)"].iter().enumerate() {
        tree.insert_or_append(&Term::parse(s), id);
    }
    let mut seen = vec![];
    tree.select_matches(&Term::parse("c1(c3,c2)"), |rules, slots| {
        seen.push((rules[0], slots[0].instantiate()));
        false
    });
    assert_eq!(seen, [(2, Term::parse("c1")), (0, Term::parse("c1(c3)"))]);
}

pub use Pdt as PatternTree;
pub use Pdt as ApplicationTree;

/// The LiteralSet stores a bunch of literals in a way that makes it quick to check whether
/// the set contains a generalization for a new literal.
#[derive(Clone)]
pub struct LiteralSet {
    tree: PatternTree<LiteralEntry>,
}

#[derive(Clone)]
struct LiteralEntry {
    positive: bool,
    id: usize,
    reversed: bool,
    // Slot order in this direction of the index, mapped to source IDs.
    // The common identity permutation needs no heap allocation.
    source_slots: Box<[AtomId]>,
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
        let mut store = |a: &Term, b: &Term, reversed| {
            self.tree.store(PAIRS, [a, b].into_iter(), |_, slots| {
                let mut source_slots = vec![];
                if slots.iter().any(|(source, index)| source != index) {
                    source_slots.resize(slots.len(), 0);
                    for (source, index) in slots {
                        source_slots[usize::from(index)] = source;
                    }
                }
                Some(LiteralEntry {
                    positive: literal.positive,
                    id,
                    reversed,
                    source_slots: source_slots.into_boxed_slice(),
                })
            });
        };
        store(&literal.left, &literal.right, false);
        if !literal.strict_kbo() {
            // The index itself already renumbers by first occurrence.
            store(&literal.right, &literal.left, true);
        }
    }

    /// Match sign and source step without retaining the orientation.
    pub fn find_generalization(&self, literal: &Literal) -> Option<(bool, usize)> {
        self.find_with_direction(literal)
            .map(|(sign, id, _)| (sign, id))
    }

    pub fn find_with_direction(&self, literal: &Literal) -> Option<(bool, usize, bool)> {
        let entry = self.tree.find_pair(&literal.left, &literal.right)?;
        Some((entry.positive == literal.positive, entry.id, entry.reversed))
    }

    /// Return the specializing terms in the source premise's numbering,
    /// even when lookup visited the right operand first.
    pub fn find_with_bindings(
        &self,
        literal: &Literal,
    ) -> Option<(bool, usize, bool, crate::variable_map::VariableMap)> {
        let mut result = None;
        self.tree.walk(
            PAIRS,
            &mut vec![Task::Term(&literal.right), Task::Term(&literal.left)],
            &mut vec![],
            MAX_MATCH_EDGES,
            &mut |entry, bindings| {
                let mut map = crate::variable_map::VariableMap::new();
                for (index, term) in bindings.iter().enumerate() {
                    let source = if entry.source_slots.is_empty() {
                        let Ok(id) = AtomId::try_from(index) else {
                            return false;
                        };
                        id
                    } else {
                        entry.source_slots[index]
                    };
                    map.set(source, term.instantiate());
                }
                result = Some((
                    entry.positive == literal.positive,
                    entry.id,
                    entry.reversed,
                    map,
                ));
                true
            },
        );
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn depth_cutoff_never_reports_a_partial_match() {
        for (levels, expected) in [(49, true), (248, true), (249, false)] {
            let mut term = Term::parse("c1");
            for _ in 0..levels {
                term = Term::new(
                    crate::term::EMPTY,
                    crate::term::EMPTY,
                    Term::parse("c2").head(),
                    vec![term],
                );
            }
            let pattern = Term::parse("c0(x0, c1)").replace_argument_at_path(&[1], term);
            let query = pattern.replace_argument_at_path(&[0], Term::parse("c3"));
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
            crate::term::ClosedType::new(2),
            t.get_head_type(),
            t.head(),
            t.args().to_vec(),
        );
        let t = &query.literals[1].right;
        query.literals[1].right = Term::new(
            crate::term::ClosedType::new(2),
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

#[test]
fn repeated_function_slot_must_agree_across_literals() {
    use crate::{
        acorn_type::AcornType,
        kernel::{kernel_context::KernelContext, local_context::LocalContext},
        term::BOOL,
    };
    let b = AcornType::Bool;
    let f = AcornType::functional(vec![b.clone()], b.clone());
    let (k, constants) = KernelContext::test_constants(&[f.clone(), f, b.clone(), b], true);
    let local = LocalContext::new(vec![constants[0].get_term_type(), BOOL]);
    let pattern = Clause::parse_with_context("not x0(c2) or x0(x1)", &local, &k).unwrap();
    let empty = LocalContext::empty();
    let mut tree = Pdt::new();
    tree.insert_clause_in(pattern, 42, &local, &k).unwrap();
    for (text, want) in [
        ("not c0(c2) or c0(c3)", Some(&42)),
        ("not c0(c2) or c1(c3)", None),
    ] {
        let q = Clause::parse_with_context(text, &empty, &k).unwrap();
        assert_eq!(tree.find_clause_in(&q, &empty, &k).unwrap(), want);
    }
}

#[test]
fn a_function_prefix_can_recur_as_a_nested_argument() {
    let mut tree = Pdt::new();
    let rhs = Term::parse("c5");
    tree.insert_pair(&Term::parse("x0(c1(x0))"), &rhs, 42);
    assert_eq!(
        tree.find_pair(&Term::parse("c0(c6, c1(c0(c6)))"), &rhs),
        Some(&42)
    );
    assert_eq!(
        tree.find_pair(&Term::parse("c0(c6, c1(c0(c7)))"), &rhs),
        None
    );
}

#[test]
fn boolean_symbols_are_distinct_even_inside_arguments() {
    let mut k = crate::kernel::kernel_context::KernelContext::new();
    use crate::acorn_type::AcornType;
    k.test_symbol(
        "p",
        AcornType::functional(vec![AcornType::Bool], AcornType::Bool),
    );
    let parse = |s| {
        Term::parse_with_context(s, &crate::kernel::local_context::LocalContext::empty(), &k)
            .unwrap()
    };
    let mut tree = Pdt::new();
    for (id, text) in ["true", "false", "c0(true)", "c0(false)"]
        .into_iter()
        .enumerate()
    {
        tree.insert_term(&parse(text), id);
    }
    for (id, text) in ["true", "false", "c0(true)", "c0(false)"]
        .into_iter()
        .enumerate()
    {
        assert_eq!(tree.find_term(&parse(text)), Some(&id));
    }
}

/// Exact structural keys for open declarations. The closed term tree keeps its
/// compact edges. Here a binder and a free parameter with the same number are
/// distinct keys, as are signatures with different class restrictions.
#[derive(Default)]
pub struct SignatureTree<T> {
    entries: FxHashMap<super::type_expression::TypeExpression, T>,
}
impl<T> SignatureTree<T> {
    pub fn insert(
        &mut self,
        store: &super::type_store::TypeStore,
        signature: super::type_expression::TypeExpression,
        value: T,
    ) -> Result<Option<T>, &'static str> {
        store.check_type_expression(signature.view())?;
        Ok(self.entries.insert(signature, value))
    }
    pub fn get(&self, signature: &super::type_expression::TypeExpression) -> Option<&T> {
        self.entries.get(signature)
    }
}
#[test]
fn signature_keys_keep_binder_positions_and_kinds() {
    use super::{type_expression::TypeExpression as T, type_store::TypeStore};
    let k = TypeStore::new();
    let mut tree = SignatureTree::default();
    let sig = |i| {
        k.signature(vec![T::universe(), T::universe()], T::bound(i))
            .unwrap()
    };
    for i in 0..2 {
        assert_eq!(tree.insert(&k, sig(i), i), Ok(None));
    }
    assert_eq!(tree.get(&sig(1)), Some(&1));
    assert_eq!(tree.get(&sig(0)), Some(&0));
    assert!(tree.insert(&k, T::bound(1), 2).is_err());
    assert_eq!(tree.get(&T::variable(1)), None);
}

#[test]
fn typed_patterns_do_not_confuse_equal_arity_functions() {
    use super::kernel_context::KernelContext;
    use crate::acorn_type::AcornType;
    let mut k = KernelContext::new();
    let [a, b] = k.test_datatypes(["A", "B"]);
    for (name, t) in [("first", a.clone()), ("second", b.clone())] {
        k.test_symbol(name, AcornType::functional(vec![t], AcornType::Bool));
    }
    let mut tree = Pdt::new();
    let pattern = k.test_term("c0(x0)", &[a.clone()]).unwrap();
    tree.insert_term(&pattern, 7);
    assert_eq!(
        tree.find_term(&k.test_term("c0(x0)", &[a]).unwrap()),
        Some(&7)
    );
    assert_eq!(tree.find_term(&k.test_term("c1(x0)", &[b]).unwrap()), None);
}

#[test]
fn commutativity_matches_a_nested_operand_in_both_positions() {
    use super::{kernel_context::KernelContext, local_context::LocalContext};
    use crate::acorn_type::AcornType as A;
    let mut k = KernelContext::new();
    let t = k.test_datatype("Item");
    k.test_symbol(
        "combine",
        A::functional(vec![t.clone(), t.clone()], t.clone()),
    );
    k.test_symbol("next", A::functional(vec![t.clone()], t.clone()));
    k.test_symbols(&["first", "second"], &t);
    let vars = [t.clone(), t];
    let pattern = k.test_clause("c0(x0, x1) = c0(x1, x0)", &vars).unwrap();
    let local = k.test_local(&vars);
    let mut tree = Pdt::new();
    tree.insert_clause_in(pattern, 5, &local, &k).unwrap();
    for (text, hit) in [
        ("c0(c2, c1(c3)) = c0(c1(c3), c2)", Some(&5)),
        ("c0(c2, c1(c3)) = c0(c1(c2), c2)", None),
    ] {
        let query = k.test_clause(text, &[]).unwrap();
        assert_eq!(
            tree.find_clause_in(&query, &LocalContext::empty(), &k)
                .unwrap(),
            hit
        );
    }
}

#[test]
fn a_binder_cannot_escape_its_signature_into_a_pattern() {
    use super::{type_expression::TypeExpression as T, type_store::TypeStore};
    let k = TypeStore::new();
    let sig = k
        .signature(vec![T::universe()], T::boolean().pi(T::bound(1)).unwrap())
        .unwrap();
    let mut tree = SignatureTree::default();
    let body = sig.view().split_pi().unwrap().1;
    assert!(body.has_external_binder());
    let escaped = T::from_components(body.components().to_vec()).unwrap();
    assert!(tree.insert(&k, escaped.clone(), 1).is_err());
    assert_eq!(tree.get(&escaped), None);
    assert_eq!(tree.insert(&k, sig.clone(), 2), Ok(None));
    assert_eq!(tree.get(&sig), Some(&2));
}

#[test]
fn a_curried_slot_captures_two_arguments_without_swallowing_the_last() {
    use crate::{acorn_type::AcornType as A, kernel::kernel_context::KernelContext};
    let mut k = KernelContext::new();
    let b = A::Bool;
    let unary = A::functional(vec![b.clone()], b.clone());
    k.test_symbol("ternary", A::functional(vec![b.clone(); 3], b.clone()));
    k.test_symbols(&["one", "two", "three"], &b);
    let mut tree = Pdt::new();
    let mut parse = |s: &str| k.test_term(s, std::slice::from_ref(&unary)).unwrap();
    tree.insert_pair(&parse("x0(c3)"), &parse("x0"), 5);
    let full = parse("c0(c1, c2, c3)");
    assert_eq!(tree.find_pair(&full, &parse("c0(c1, c2)")), Some(&5));
    assert_eq!(tree.find_pair(&full, &parse("c0(c2, c1)")), None);
}

#[test]
fn reversed_literal_matches_use_the_original_sparse_variable_numbers() {
    let pattern = Literal::parse("c0(x7, c1, x2) = c0(c1, x2, x7)");
    let mut index = LiteralSet::new();
    index.insert(&pattern, 9);
    let mut target = Literal::parse("c0(c4, c1, c5) = c0(c1, c5, c4)");
    let mut directions = vec![];
    for _ in 0..2 {
        let (same, id, reverse, map) = index.find_with_bindings(&target).unwrap();
        assert_eq!((same, id), (true, 9));
        assert_eq!(map.get_mapping(7), Some(&Term::parse("c4")));
        assert_eq!(map.get_mapping(2), Some(&Term::parse("c5")));
        assert!(map.get_mapping(0).is_none());
        let mut rebuilt = map.ground_literal(&pattern).unwrap();
        if reverse {
            rebuilt.flip();
        }
        assert_eq!(rebuilt, target);
        directions.push(reverse);
        target.flip();
    }
    assert_ne!(directions[0], directions[1]);
}
