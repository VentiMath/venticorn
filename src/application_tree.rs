// Modified for Venticorn.
//! Typed discrimination tree for applications. Edges separate result types,
//! function signatures and symbols. A variable consumes a whole borrowed term.
use crate::{
    atom::{Atom, AtomId},
    term::{Term, TypeId},
};
use fxhash::FxHashMap;
#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq)]
enum Edge {
    Term(TypeId),
    Pair(TypeId, TypeId),
    Clause(usize),
    Literal(bool, TypeId, TypeId),
    Application(TypeId, TypeId, usize),
    Symbol(Atom),
    Slot(AtomId),
}
#[derive(Clone, Default)]
struct Node {
    children: FxHashMap<Edge, usize>,
    value: Option<usize>,
}
#[derive(Clone)]
pub struct ApplicationTree<T> {
    nodes: Vec<Node>,
    values: Vec<T>,
}
#[derive(Clone, Copy)]
pub(crate) enum Task<'a> {
    Term(&'a Term),
    Head(&'a Term),
}
impl<T> Default for ApplicationTree<T> {
    fn default() -> Self {
        Self::new()
    }
}
impl<T> ApplicationTree<T> {
    pub fn new() -> Self {
        Self {
            nodes: vec![Node::default()],
            values: Vec::new(),
        }
    }
    fn edge(&mut self, id: usize, e: Edge) -> usize {
        if let Some(index) = self.nodes[id].children.get(&e) {
            return *index;
        }
        let next = self.nodes.len();
        self.nodes.push(Node::default());
        self.nodes[id].children.insert(e, next);
        next
    }
    fn store<'a>(
        &mut self,
        mut id: usize,
        terms: impl Iterator<Item = &'a Term>,
        update: impl FnOnce(Option<&mut T>) -> Option<T>,
    ) {
        fn encode<T>(
            tree: &mut ApplicationTree<T>,
            mut id: usize,
            t: &Term,
            slots: &mut FxHashMap<AtomId, AtomId>,
        ) -> usize {
            if !t.is_atomic() {
                id = tree.edge(
                    id,
                    Edge::Application(t.get_term_type(), t.get_head_type(), t.num_args()),
                );
            }
            let edge = match t.head() {
                Atom::Variable(v) => {
                    let next = slots.len();
                    Edge::Slot(
                        *slots
                            .entry(v)
                            .or_insert_with(|| AtomId::try_from(next).expect("variable limit")),
                    )
                }
                a => Edge::Symbol(a),
            };
            id = tree.edge(id, edge);
            for arg in t.iter_args() {
                id = encode(tree, id, arg, slots);
            }
            id
        }
        let mut slots = FxHashMap::default();
        for t in terms {
            id = encode(self, id, t, &mut slots);
        }
        let index = self.nodes[id].value;
        if let Some(value) = update(index.map(|i| &mut self.values[i])) {
            if let Some(i) = index {
                self.values[i] = value;
            } else {
                self.nodes[id].value = Some(self.values.len());
                self.values.push(value);
            }
        }
    }
    pub fn insert_term(&mut self, t: &Term, value: T) {
        let root = self.edge(0, Edge::Term(t.get_term_type()));
        self.store(root, std::iter::once(t), |_| Some(value));
    }
    pub fn insert_pair(&mut self, a: &Term, b: &Term, value: T) {
        let root = self.edge(0, Edge::Pair(a.get_term_type(), b.get_term_type()));
        self.store(root, [a, b].into_iter(), |_| Some(value));
    }
    pub fn find_term(&self, t: &Term) -> Option<&T> {
        self.find(Edge::Term(t.get_term_type()), vec![Task::Term(t)])
    }
    pub fn find_pair(&self, a: &Term, b: &Term) -> Option<&T> {
        self.find(
            Edge::Pair(a.get_term_type(), b.get_term_type()),
            vec![Task::Term(b), Task::Term(a)],
        )
    }
    fn find(&self, category: Edge, mut tasks: Vec<Task<'_>>) -> Option<&T> {
        let &root = self.nodes[0].children.get(&category)?;
        self.walk(root, &mut tasks, &mut vec![], 100, &mut |_, _| true)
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
            return None;
        }
        let task = tasks.pop().unwrap();
        let len = tasks.len();
        let term = match task {
            Task::Term(t) | Task::Head(t) => t,
        };
        // A head represents the atomic function before application.
        for i in 0..=slots.len() {
            let Ok(v) = AtomId::try_from(i) else { break };
            let Some(&next) = node.children.get(&Edge::Slot(v)) else {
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
        let edge = match task {
            Task::Term(t) if !t.is_atomic() => {
                Edge::Application(t.get_term_type(), t.get_head_type(), t.num_args())
            }
            _ => Edge::Symbol(term.head()),
        };
        let found = node.children.get(&edge).and_then(|&next| {
            if matches!(edge, Edge::Application(..)) {
                tasks.extend(term.args().iter().rev().map(Task::Term));
                tasks.push(Task::Head(term));
            }
            self.walk(next, tasks, slots, remaining - 1, select)
        });
        tasks.truncate(len);
        tasks.push(task);
        found
    }
}
impl Task<'_> {
    fn same(self, other: Self) -> bool {
        match (self, other) {
            (Self::Term(a), Self::Term(b)) => a == b,
            (Self::Head(a), Self::Head(b)) => {
                a.head() == b.head() && a.get_head_type() == b.get_head_type()
            }
            (Self::Head(a), Self::Term(b)) | (Self::Term(b), Self::Head(a)) => {
                b.is_atomic() && a.head() == b.head() && a.get_head_type() == b.get_term_type()
            }
        }
    }
}
#[test]
fn whole_terms_and_pairs_use_independent_namespaces() {
    let mut tree = ApplicationTree::new();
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
    let mut tree = ApplicationTree::new();
    let pattern = Term::parse("c1(x0)");
    let query = Term::parse("c1(c2(c3))");
    let other = Term::parse("c5");
    tree.insert_pair(&Term::parse("x0"), &Term::parse("x0"), 1);
    tree.insert_pair(&pattern, &other, 42);
    assert_eq!(tree.find_pair(&query, &other), Some(&42));
    assert_eq!(tree.find_pair(&query, &query), Some(&1));
    assert_eq!(tree.find_pair(&query, &Term::parse("c6")), None);
}

impl<T> ApplicationTree<T> {
    fn signature(c: &crate::clause::Clause) -> impl Iterator<Item = Edge> + '_ {
        std::iter::once(Edge::Clause(c.len())).chain(
            c.literals.iter().map(|l| {
                Edge::Literal(l.positive, l.left.get_term_type(), l.right.get_term_type())
            }),
        )
    }
    /// The caller supplies an admissible ordering of literals and sides.
    pub fn insert_clause(&mut self, c: crate::clause::Clause, value: T) {
        let root = Self::signature(&c).fold(0, |id, e| self.edge(id, e));
        self.store(
            root,
            c.literals.iter().flat_map(|l| [&l.left, &l.right]),
            |_| Some(value),
        );
    }
    pub fn find_clause(&self, c: &crate::clause::Clause) -> Option<&T> {
        let root =
            Self::signature(c).try_fold(0, |id, e| self.nodes[id].children.get(&e).copied())?;
        let mut tasks = c
            .literals
            .iter()
            .rev()
            .flat_map(|l| [Task::Term(&l.right), Task::Term(&l.left)])
            .collect();
        self.walk(root, &mut tasks, &mut vec![], 100, &mut |_, _| true)
            .map(|id| &self.values[id])
    }
}
#[test]
fn empty_and_signed_clauses_have_their_own_paths() {
    use crate::clause::Clause;
    let mut tree = ApplicationTree::new();
    tree.insert_clause(Clause::impossible(), 1);
    tree.insert_clause(Clause::parse("not c1(x0)"), 2);
    assert_eq!(tree.find_clause(&Clause::impossible()), Some(&1));
    assert_eq!(tree.find_clause(&Clause::parse("not c1(c2)")), Some(&2));
    assert_eq!(tree.find_clause(&Clause::parse("c1(c2)")), None);
}

#[test]
fn shared_slots_and_opposite_orientations_agree_with_ordered_lookup() {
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
    let mut old = crate::pattern_tree::PatternTree::new();
    let mut new = ApplicationTree::new();
    for (x, y, id) in [("x4", "x4", 1), ("c1", "x0", 2)] {
        old.insert_clause(make(x, y), id);
        new.insert_clause(make(x, y), id);
    }
    for x in ["c1", "c2", "c5(c3)"] {
        for y in ["c1", "c2", "c5(c3)"] {
            let mut q = make(x, y);
            assert_eq!(new.find_clause(&q), old.find_clause(&q));
            assert_eq!(new.find_clause(&q).is_some(), x == y || x == "c1");
            q.literals[0].flip();
            assert_eq!(new.find_clause(&q), None);
        }
    }
}

impl<T> ApplicationTree<Vec<T>> {
    /// Equivalent patterns share a leaf. Keep the original order of rules.
    pub fn insert_or_append(&mut self, t: &Term, value: T) {
        let root = self.edge(0, Edge::Term(t.get_term_type()));
        self.store(root, std::iter::once(t), |values| match values {
            Some(v) => {
                v.push(value);
                None
            }
            None => Some(vec![value]),
        });
    }
    /// Each match sees just its own bindings. Return true to stop early.
    pub(crate) fn select_matches<'a>(
        &self,
        t: &'a Term,
        mut select: impl FnMut(&Vec<T>, &[Task<'a>]) -> bool,
    ) {
        if let Some(&root) = self.nodes[0].children.get(&Edge::Term(t.get_term_type())) {
            self.walk(
                root,
                &mut vec![Task::Term(t)],
                &mut vec![],
                100,
                &mut select,
            );
        }
    }
}
impl Task<'_> {
    pub(crate) fn instantiate(self) -> Term {
        match self {
            Self::Term(t) => t.clone(),
            Self::Head(t) => Term::atom(t.get_head_type(), t.head()),
        }
    }
}
#[test]
fn overlapping_rules_share_a_leaf_but_restore_their_bindings() {
    let mut tree = ApplicationTree::new();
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
