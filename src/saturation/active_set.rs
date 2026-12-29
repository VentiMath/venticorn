// Modified for Venticorn.
use fxhash::FxHashMap as HashMap;
use std::collections::HashSet;

use crate::clause::{Clause, LiteralTrace};
use crate::kernel::fingerprint::FingerprintUnifier;
use crate::kernel::pdt::LiteralSet;
use crate::kernel::term_graph::{EqualityGraph, StepId, TermId};
use crate::literal::Literal;
use crate::proof_step::{DirectDetail, DirectInfo, ProofStep, Rule, Truthiness};
use crate::saturation::rewrite_tree::{Rewrite, RewriteTree};
use crate::term::Term;
use crate::unifier::{Scope, Unifier};

/// Indexes activated clauses for resolution, rewriting and simplification.
/// The indexes narrow the candidates for each inference. A lookup can still
/// examine a linear number of clauses when many share the same pattern.
#[derive(Clone)]
pub struct ActiveSet {
    // A vector for indexed reference
    steps: Vec<ProofStep>,
    pub(super) uncertain: Vec<crate::term::ClosedType>,
    pub(super) arrows: std::sync::Arc<[Option<(crate::term::ClosedType, crate::term::ClosedType)>]>,

    // The long clauses (ie more than one literal) that we have proven.
    long_clauses: fxhash::FxHashSet<Clause>,

    // The short clauses (ie just one literal) that we have proven.
    literal_set: LiteralSet,

    // An index of all the positive literals that we can do resolution with.
    positive_res_targets: FingerprintUnifier<ResolutionTarget>,

    // An index of all the negative literals that we can do resolution with.
    negative_res_targets: FingerprintUnifier<ResolutionTarget>,

    // A graph that encodes equalities and inequalities between terms.
    pub graph: EqualityGraph,

    // Information about every subterm that appears in an activated concrete literal,
    // except "true".
    subterms: Vec<SubtermInfo>,

    // An index to find the id of a subterm for an exact match.
    subterm_map: HashMap<Term, usize>,

    // An index to find the id of subterms for a pattern match.
    subterm_unifier: FingerprintUnifier<usize>,

    // A data structure to do the mechanical rewriting of subterms.
    rewrite_tree: RewriteTree,
    // Subterm, occurrence and rule positions are append-only. Retain only
    // these handles while trying more specific deductions first.
    pending_expansions: Vec<(usize, usize, usize)>,
    // Keep the trace for a successful prefix resolution. Recomputing
    // unification after other activations could change its dependencies.
    pending_resolutions: Vec<ProofStep>,
    delay_expansions: bool,
    witness_units_checked: usize,
}

/// A ResolutionTarget represents a literal that we could do resolution with.
#[derive(Clone)]
struct ResolutionTarget {
    // Which proof step the resolution target is in.
    step_index: usize,

    // Which literal within the clause the resolution target is in.
    literal_index: usize,

    // Whether we index starting with the left term of the literal.
    // (As opposed to the right term.)
    left: bool,
}

/// Information about a subterm that appears in an activated concrete literal.
#[derive(Clone)]
struct SubtermInfo {
    // The subterm itself
    term: Term,

    // Where the subterm occurs, in activated concrete literals.
    locations: Vec<SubtermLocation>,

    // The possible terms that this subterm can be rewritten to.
    // Note that this contains duplicates.
    // We do use duplicates to prevent factual-factual rewrites, but it is displeasing.
    rewrites: Vec<Rewrite>,

    // The inspiration id for a subterm is the first activated concrete proof step that contains it.
    inspiration_id: usize,
}

/// A SubtermLocation describes somewhere that the subterm exists among the activated clauses.
/// Subterm locations always refer to concrete single-literal clauses.
#[derive(Clone)]
struct SubtermLocation {
    // Which proof step the subterm is in.
    // The literal can be either positive or negative.
    target_id: usize,

    // Whether the subterm is in the left term of the literal.
    // (As opposed to the right one.)
    left: bool,

    // This is the path from the root term to the subterm.
    // An empty path means the root, so the whole term is the relevant subterm.
    path: Vec<crate::term::PathStep>,
}

impl ActiveSet {
    pub fn new() -> ActiveSet {
        ActiveSet {
            steps: vec![],
            uncertain: Vec::new(),
            arrows: Default::default(),
            long_clauses: fxhash::FxHashSet::default(),
            literal_set: LiteralSet::new(),
            positive_res_targets: FingerprintUnifier::new(),
            negative_res_targets: FingerprintUnifier::new(),
            graph: EqualityGraph::new(),
            subterms: vec![],
            subterm_map: HashMap::default(),
            subterm_unifier: FingerprintUnifier::new(),
            rewrite_tree: RewriteTree::new(),
            pending_expansions: Vec::new(),
            pending_resolutions: vec![],
            delay_expansions: false,
            witness_units_checked: 0,
        }
    }

    pub(super) fn expansion_count(&self) -> usize {
        self.pending_expansions.len() + self.pending_resolutions.len()
    }
    pub(super) fn expansions_pending(&self) -> bool {
        self.delay_expansions
    }
    pub(super) fn for_search() -> Self {
        Self {
            delay_expansions: true,
            ..Self::new()
        }
    }

    /// Rehydrate each saved inference exactly once. Both proofs now have
    /// stable active IDs regardless of which one arrived first.
    pub(super) fn resume_expansions(&mut self) -> Vec<ProofStep> {
        self.delay_expansions = false;
        let mut steps = std::mem::take(&mut self.pending_resolutions);
        steps.extend(
            std::mem::take(&mut self.pending_expansions)
                .into_iter()
                .map(|(id, loc, rule)| {
                    let entry = &self.subterms[id];
                    let target = &entry.locations[loc];
                    let rewrite = &entry.rewrites[rule];
                    ProofStep::directed_rewrite(
                        rewrite.pattern_id,
                        self.get_step(rewrite.pattern_id),
                        target.target_id,
                        self.get_step(target.target_id),
                        target.left,
                        &target.path,
                        rewrite.forwards,
                        &rewrite.term,
                    )
                }),
        );
        steps
    }
    pub fn len(&self) -> usize {
        self.steps.len()
    }

    fn is_known_long_clause(&self, clause: &Clause) -> bool {
        clause.literals.len() > 1 && self.long_clauses.contains(clause)
    }

    /// A successful match across different arities binds a function
    /// variable to a prefix. Plain variable bindings do not count.
    fn binds_prefix(a: &Term, b: &Term) -> bool {
        if a.is_variable() || b.is_variable() {
            return false;
        }
        a.args().len() != b.args().len()
            || a.args()
                .iter()
                .zip(b.args())
                .any(|(x, y)| Self::binds_prefix(x, y))
    }

    /// Ordinary search avoids resolving two library facts. Once the
    /// queue drains, a supplied ground premise can still unlock a
    /// conditional witness. Resolve only original assumptions and only
    /// keep ground units, using the original active IDs for replay.
    pub(super) fn instantiate_witnesses(&mut self) -> Vec<ProofStep> {
        let from = self.witness_units_checked;
        self.witness_units_checked = self.steps.len();
        let mut out = Vec::new();
        for (id, unit) in self.steps.iter().enumerate().skip(from) {
            if unit.truthiness != Truthiness::Factual || !unit.rule.is_assumption() {
                continue;
            }
            let [fact] = unit.clause.literals.as_slice() else {
                continue;
            };
            if !fact.positive || fact.has_any_variable() || !fact.is_boolean() {
                continue;
            }
            for target in self.negative_res_targets.find_unifying(&fact.left) {
                if !target.left {
                    continue;
                }
                let other = self.get_step(target.step_index);
                if other.truthiness != Truthiness::Factual
                    || !other.rule.is_assumption()
                    || other.clause.len() != 2
                    || !other.clause.literals[1 - target.literal_index].has_synthetic()
                {
                    continue;
                }
                if let Some(result) = self.try_resolution(
                    id,
                    unit,
                    0,
                    target.step_index,
                    other,
                    target.literal_index,
                    false,
                ) {
                    if !result.clause.has_any_variable() {
                        out.push(result);
                    }
                }
            }
        }
        out
    }

    /// Finds all resolutions that can be done with a given proof step.
    /// The "new clause" is the one that is being activated, and the "old clause" is the existing one.
    pub fn find_resolutions(&self, new_step: &ProofStep, output: &mut Vec<ProofStep>) {
        self.visit_resolutions(new_step, |step, _, _| output.push(step))
    }
    // Resolve a constructor equation against a guarded projection law.
    // The result can rewrite calls to a function stored in a structure.
    fn projects_function(equation: &ProofStep, law: &ProofStep, pivot: usize) -> bool {
        let [unit] = equation.clause.literals.as_slice() else {
            return false;
        };
        if !unit.positive
            || law.clause.len() != 2
            || !equation.rule.is_assumption()
            || !law.rule.is_assumption()
        {
            return false;
        }
        let guard = &law.clause.literals[pivot];
        let body = &law.clause.literals[1 - pivot];
        if guard.positive || !body.positive || guard.left.head() == guard.right.head() {
            return false;
        }
        let ([a], [b]) = (guard.left.args(), guard.right.args()) else {
            return false;
        };
        if !a.is_variable() || !b.is_variable() || a == b {
            return false;
        }
        [&body.left, &body.right]
            .iter()
            .any(|side| !side.is_atomic() && (side.head() == a.head() || side.head() == b.head()))
    }
    fn visit_resolutions(
        &self,
        new_step: &ProofStep,
        mut emit: impl FnMut(ProofStep, &Term, &Term),
    ) {
        let new_step_id = self.next_id();
        for (i, new_literal) in new_step.clause.literals.iter().enumerate() {
            let target_map = if new_literal.positive {
                &self.negative_res_targets
            } else {
                &self.positive_res_targets
            };

            target_map.visit_unifying(&new_literal.left, |target| {
                let old_step = self.get_step(target.step_index);
                let flipped = !target.left;

                if new_step.truthiness == Truthiness::Factual
                    && old_step.truthiness == Truthiness::Factual
                    && !Self::projects_function(new_step, old_step, target.literal_index)
                    && !Self::projects_function(old_step, new_step, i)
                {
                    // Skip unrelated library resolutions
                    return;
                }

                let step = if new_literal.positive {
                    self.try_resolution(
                        new_step_id,
                        new_step,
                        i,
                        target.step_index,
                        old_step,
                        target.literal_index,
                        flipped,
                    )
                } else {
                    self.try_resolution(
                        target.step_index,
                        old_step,
                        target.literal_index,
                        new_step_id,
                        new_step,
                        i,
                        flipped,
                    )
                };

                if let Some(step) = step {
                    let old = &old_step.clause.literals[target.literal_index];
                    emit(step, &new_literal.left, old.oriented_terms(target.left).0);
                }
            });
        }
    }

    // Match P(x) or Q(x) against not P(t) or Q(t). Require the pivot
    // alone to bind every variable. Reconstruction only has that binding.
    pub(super) fn matches_boolean_pair(
        pivot: &Literal,
        shared: &Literal,
        opposite: &Literal,
        kept: &Literal,
    ) -> bool {
        if pivot.positive == opposite.positive
            || shared.positive != kept.positive
            || !pivot.is_boolean()
            || !shared.is_boolean()
            || !opposite.is_boolean()
            || !kept.is_boolean()
            || !pivot.has_any_variable()
            || !shared.has_any_variable()
            || pivot.left.head() != opposite.left.head()
            || shared.left.head() != kept.left.head()
            || pivot.left.is_variable()
            || shared.left.is_variable()
        {
            return false;
        }
        let mut map = crate::variable_map::VariableMap::new();
        map.match_ground_instance(&pivot.left, &opposite.left)
            && map.ground_literal(shared).as_ref() == Some(kept)
    }

    /// Tries to do a resolution from two clauses. This works when two literals can be unified
    /// in such a way that they contradict each other.
    ///
    /// There are two ways that A = B and C != D can contradict.
    /// When u(A) = u(C) and u(B) = u(D), that is "not flipped".
    /// When u(A) = u(D) and u(B) = u(C), that is "flipped".
    ///
    /// To do resolution, one of the literals must be positive, and the other must be negative.
    fn try_resolution(
        &self,
        pos_id: usize,
        pos_step: &ProofStep,
        pos_index: usize,
        neg_id: usize,
        neg_step: &ProofStep,
        neg_index: usize,
        flipped: bool,
    ) -> Option<ProofStep> {
        let pos_clause = &pos_step.clause;
        assert!(pos_clause.literals[pos_index].positive);

        let neg_clause = &neg_step.clause;
        assert!(!neg_clause.literals[neg_index].positive);

        // Figure out which of the positive and negative clauses are long and short.
        let (short_id, short_step, short_index, long_id, long_step, long_index) =
            if pos_clause.len() < neg_clause.len() {
                (pos_id, pos_step, pos_index, neg_id, neg_step, neg_index)
            } else {
                (neg_id, neg_step, neg_index, pos_id, pos_step, pos_index)
            };
        let short_clause = &short_step.clause;
        let long_clause = &long_step.clause;

        // Do some heuristic filtering before trying unification, because unification is expensive.

        if short_clause.len() > 1 {
            if short_clause.len() != 2 || long_clause.len() != 2 {
                return None;
            }
            if short_clause.has_any_variable() || long_clause.has_any_variable() {
                let (short_id, short_step, short_index, long_id, long_step, long_index) =
                    if long_clause.has_any_variable() {
                        (
                            long_id,
                            long_step,
                            long_index,
                            short_id,
                            short_step,
                            short_index,
                        )
                    } else {
                        (
                            short_id,
                            short_step,
                            short_index,
                            long_id,
                            long_step,
                            long_index,
                        )
                    };
                if flipped
                    || long_step.truthiness != Truthiness::Counterfactual
                    || long_step.clause.has_any_variable()
                {
                    return None;
                }
                let ground = &long_step.clause.literals;
                let pattern = &short_step.clause.literals;
                if !Self::matches_boolean_pair(
                    &pattern[short_index],
                    &pattern[1 - short_index],
                    &ground[long_index],
                    &ground[1 - long_index],
                ) {
                    return None;
                }
                let mut trace = vec![
                    LiteralTrace::Output {
                        index: 0,
                        flipped: false
                    };
                    2
                ];
                trace[long_index] = LiteralTrace::Eliminated {
                    step: short_id,
                    flipped: false,
                };
                let mut step = ProofStep::resolution(
                    long_id,
                    long_step,
                    short_id,
                    short_step,
                    Clause::new(vec![ground[1 - long_index].clone()]),
                );
                step.trace = Some(trace);
                return Some(step);
            }
        }

        // Check the non-matching short literal.
        // This code would support short clauses longer than two literals, if we wanted.
        for (i, literal) in short_clause.literals.iter().enumerate() {
            if i == short_index {
                continue;
            }
            if let Some(index) = long_clause.literals.iter().position(|lit| lit == literal) {
                if index == long_index {
                    // This is a weird case. Two different literals in the short clause
                    // match the same literal in the long clause.
                    return None;
                }

                // This is the good case, where the other parts of the short clause match
                // things already in the long clause, thus we can ignore them
                continue;
            }
            return None;
        }

        // Heuristics done. Let's unify.
        let mut unifier = Unifier::new();

        // The short clause is "left" scope and the long clause is "right" scope.
        // This is different from the "left" and "right" of the literals - unfortunately
        // "left" and "right" are a bit overloaded here.
        let short_a = &short_clause.literals[short_index].left;
        let short_b = &short_clause.literals[short_index].right;
        let pivot = &long_clause.literals[long_index];
        let (long_a, long_b) = if flipped {
            (&pivot.right, &pivot.left)
        } else {
            (&pivot.left, &pivot.right)
        };
        if !unifier.unify(Scope::LEFT, short_a, Scope::RIGHT, long_a) {
            return None;
        }
        if !unifier.unify(Scope::LEFT, short_b, Scope::RIGHT, long_b) {
            return None;
        }

        let mut literals = Vec::with_capacity(long_clause.len() - 1);
        let mut trace = Vec::with_capacity(long_clause.len());
        for (i, literal) in long_clause.literals.iter().enumerate() {
            if i == long_index {
                trace.push(LiteralTrace::Eliminated {
                    step: short_id,
                    flipped,
                });
                continue;
            }
            let left = unifier.apply(Scope::RIGHT, &literal.left);
            let right = unifier.apply(Scope::RIGHT, &literal.right);
            // The pivot direction applies only to the eliminated literal.
            let (literal, reversed) = Literal::new_with_flip(literal.positive, left, right);
            trace.push(LiteralTrace::Output {
                index: literals.len(),
                flipped: reversed,
            });
            literals.push(literal);
        }
        // After unification a pivot can be ground even if both original
        // clauses were generic. Only unresolved variables that disappear
        // from the conclusion need an independent inhabitant.
        if !self.uncertain.is_empty() && long_clause.literals[long_index].has_any_variable() {
            for term in [long_a, long_b] {
                let pivot = unifier.apply(Scope::RIGHT, term);
                if pivot.iter_vars().any(|(id, ty)| {
                    self.uncertain.contains(&ty)
                        && !literals.iter().any(|lit| {
                            !lit.is_impossible()
                                && (lit.left.has_variable(id) || lit.right.has_variable(id))
                        })
                }) {
                    return None;
                }
            }
        }
        let (clause, trace) = Clause::new_with_trace(literals, trace);
        let mut step = ProofStep::resolution(long_id, long_step, short_id, short_step, clause);
        // A variable pair in a long disjunction matches unrelated goals.
        // Classify the original pivot, before substitution makes it concrete.
        step.restrict_variable_pivot(long_clause, pivot);
        step.trace = Some(trace);
        Some(step)
    }

    /// Look for ways to rewrite a literal that is not yet in the active set.
    /// The literal must be concrete.
    /// The naming convention is that we use the pattern s->t to rewrite u in u ?= v.
    pub fn activate_rewrite_target(
        &mut self,
        target_id: usize,
        target_step: &ProofStep,
        output: &mut Vec<ProofStep>,
    ) {
        assert!(target_step.clause.len() == 1);
        let target_literal = &target_step.clause.literals[0];

        let arrows = self.arrows.clone();
        for (target_left, u, _) in target_literal.both_term_pairs() {
            u.visit_rewritable(&arrows, |path, u_subterm| {
                let u_subterm_id = if let Some(id) = self.subterm_map.get(&u_subterm) {
                    // We already have data for this subterm.
                    *id
                } else {
                    // We've never seen this subterm before.
                    // We need to find all the possible rewrites for it.
                    let rewrites = self.rewrite_tree.get_rewrites(u_subterm, 0);
                    #[cfg(any(test, feature = "validate"))]
                    for rewrite in &rewrites {
                        let rule = &self.get_step(rewrite.pattern_id).clause.literals[0];
                        let (input, output) = if rewrite.forwards {
                            (&rule.left, &rule.right)
                        } else {
                            (&rule.right, &rule.left)
                        };
                        let mut check = Unifier::new();
                        assert!(
                            check.unify(Scope::LEFT, input, Scope::RIGHT, u_subterm)
                                && check.unify(Scope::LEFT, output, Scope::RIGHT, &rewrite.term),
                            "rewrite {} cannot derive {} from {}",
                            rewrite.pattern_id,
                            rewrite.term,
                            u_subterm
                        );
                    }

                    // Add these rewrites to the term graph
                    let id1 = self.graph.insert_term(&u_subterm);
                    for rewrite in &rewrites {
                        // A replacement-only binder is still universally quantified.
                        if rewrite.term.has_any_variable() {
                            continue;
                        }
                        let id2 = self.graph.insert_term(&rewrite.term);
                        self.add_to_term_graph(
                            rewrite.pattern_id,
                            Some(target_id),
                            id1,
                            id2,
                            rewrite.forwards,
                            true,
                        );
                    }

                    // Populate the subterm info.
                    let id = self.subterms.len();
                    self.subterms.push(SubtermInfo {
                        term: u_subterm.clone(),
                        locations: vec![],
                        rewrites,
                        inspiration_id: target_id,
                    });
                    self.subterm_map.insert(u_subterm.clone(), id);
                    self.subterm_unifier.insert(u_subterm, id);
                    id
                };

                // Apply all the ways to rewrite u_subterm.
                for (rule, rewrite) in self.subterms[u_subterm_id].rewrites.iter().enumerate() {
                    if target_id == rewrite.pattern_id {
                        // Don't rewrite a literal with itself
                        continue;
                    }

                    let pattern_step = self.get_step(rewrite.pattern_id);
                    if target_step.truthiness == Truthiness::Factual
                        && pattern_step.truthiness == Truthiness::Factual
                    {
                        // No global-global rewriting
                        continue;
                    }

                    let pattern = pattern_step.clause.literals[0]
                        .oriented_terms(rewrite.forwards)
                        .0;
                    if self.delay_expansions
                        && ((!rewrite.forwards && pattern.is_variable())
                            || Self::binds_prefix(pattern, u_subterm))
                    {
                        self.pending_expansions.push((
                            u_subterm_id,
                            self.subterms[u_subterm_id].locations.len(),
                            rule,
                        ));
                        continue;
                    }
                    let ps = ProofStep::directed_rewrite(
                        rewrite.pattern_id,
                        &pattern_step,
                        target_id,
                        target_step,
                        target_left,
                        path,
                        rewrite.forwards,
                        &rewrite.term,
                    );
                    output.push(ps);
                }

                // Record the location of this subterm.
                self.subterms[u_subterm_id].locations.push(SubtermLocation {
                    target_id,
                    left: target_left,
                    path: path.to_vec(),
                });
            });
        }
    }

    /// When we have a new rewrite pattern, find everything that we can rewrite with it.
    /// The naming convention is that we use the pattern s->t to rewrite u in u ?= v.
    pub fn activate_rewrite_pattern(
        &mut self,
        pattern_id: usize,
        pattern_step: &ProofStep,
        output: &mut Vec<ProofStep>,
    ) {
        assert!(pattern_step.clause.len() == 1);
        let pattern_literal = &pattern_step.clause.literals[0];
        assert!(pattern_literal.positive);

        for (forwards, s, t) in pattern_literal.both_term_pairs() {
            if s.is_true() {
                // Don't rewrite from "true"
                continue;
            }

            // Look for existing subterms that match s
            let mut subterm_ids = Vec::new();
            self.subterm_unifier
                .visit_unifying(s, |&id| subterm_ids.push(id));

            for subterm_id in subterm_ids {
                let subterm_info = &self.subterms[subterm_id];
                let subterm = &subterm_info.term;

                let mut unifier = Unifier::new();
                if !unifier.unify(Scope::LEFT, s, Scope::RIGHT, subterm) {
                    continue;
                }
                let new_subterm = unifier.apply(Scope::LEFT, t);
                if new_subterm.get_term_type() != subterm.get_term_type() {
                    continue;
                }
                let defer = self.delay_expansions
                    && ((!forwards && s.is_variable()) || Self::binds_prefix(s, subterm));

                for (index, location) in subterm_info.locations.iter().enumerate() {
                    if location.target_id == pattern_id {
                        // Don't rewrite a literal with itself
                        continue;
                    }
                    let target_id = location.target_id;
                    let target_step = self.get_step(target_id);

                    if pattern_step.truthiness == Truthiness::Factual
                        && target_step.truthiness == Truthiness::Factual
                    {
                        // No global-global rewriting
                        continue;
                    }

                    if defer {
                        self.pending_expansions.push((
                            subterm_id,
                            index,
                            subterm_info.rewrites.len(),
                        ));
                        continue;
                    }
                    let ps = ProofStep::directed_rewrite(
                        pattern_id,
                        pattern_step,
                        target_id,
                        target_step,
                        location.left,
                        &location.path,
                        forwards,
                        &new_subterm,
                    );
                    output.push(ps);
                }

                // Keep non-ground results for inference, outside ground congruence.
                if !new_subterm.has_any_variable() {
                    let id1 = self.graph.insert_term(&subterm);
                    let id2 = self.graph.insert_term(&new_subterm);
                    self.add_to_term_graph(
                        pattern_id,
                        Some(subterm_info.inspiration_id),
                        id1,
                        id2,
                        forwards,
                        true,
                    );
                }
                self.subterms[subterm_id].rewrites.push(Rewrite {
                    pattern_id,
                    forwards,
                    term: new_subterm,
                });
            }
        }
    }

    /// Tries to do inference using the equality resolution (ER) rule.
    /// Specifically, when one first literal is of the form
    ///   u != v
    /// then if we can unify u and v, we can eliminate this literal from the clause.
    pub fn equality_resolution(clause: &Clause) -> Vec<Clause> {
        clause.equality_resolutions()
    }
    fn equality_resolution_inferences(
        &self,
        clause: &Clause,
        id: usize,
        mut emit: impl FnMut(Clause, Rule, Vec<LiteralTrace>),
    ) {
        clause.visit_equality_resolutions(
            |ty| self.uncertain.contains(&ty),
            |i, literals, positions| {
                let (clause, trace) = Clause::new_with_trace(literals, positions);
                if !clause.is_tautology() {
                    emit(
                        clause,
                        Rule::EqualityResolution(DirectInfo {
                            id,
                            detail: Some(DirectDetail::Resolution { pivot: i }),
                        }),
                        trace,
                    );
                }
            },
        );
    }

    /// Derive argument disequalities while retaining the other alternatives.
    pub fn injectivity(clause: &Clause) -> Vec<Clause> {
        let mut output = Vec::new();
        Self::injectivity_inferences(clause, 0, &[], |clause, _, _| output.push(clause));
        output
    }
    fn injectivity_inferences(
        clause: &Clause,
        id: usize,
        uncertain: &[crate::term::ClosedType],
        mut emit: impl FnMut(Clause, Rule, Vec<LiteralTrace>),
    ) {
        // Resolving repeated positions is cheap on its own, but retaining
        // side literals fans out into extra conditional rewrites. Keep the
        // full rule available to replay and only narrow search generation.
        clause.visit_injectivities(
            clause.literals.len() == 1,
            |ty| uncertain.contains(&ty),
            |i, j, literals, flipped| {
                let positions = (0..literals.len())
                    .map(|index| LiteralTrace::Output {
                        index,
                        flipped: index == i && flipped,
                    })
                    .collect();
                let (clause, trace) = Clause::new_with_trace(literals, positions);
                emit(
                    clause,
                    Rule::Injectivity(DirectInfo {
                        id,
                        detail: Some(DirectDetail::Function {
                            literal: i,
                            argument: j,
                        }),
                    }),
                    trace,
                );
            },
        );
    }

    /// Tries to do inference using the equality factoring (EF) rule.
    ///
    /// Given:
    ///   s = t | u = v | R
    /// if we can unify s and u, we can rewrite it to:
    ///   t != v | u = v | R
    ///
    /// Restrict the first equality to the leading position. The second
    /// can be any later positive literal, in either orientation.
    pub fn equality_factoring(clause: &Clause) -> Vec<Clause> {
        let mut output = Vec::new();
        Self::equality_factoring_inferences(clause, 0, |clause, _, _| output.push(clause));
        output
    }
    fn equality_factoring_inferences(
        clause: &Clause,
        id: usize,
        mut emit: impl FnMut(Clause, Rule, Vec<LiteralTrace>),
    ) {
        clause.visit_equality_factorings(
            |i, first_forwards, second_forwards, literals, positions| {
                let (clause, trace) = Clause::new_with_trace(literals, positions);
                emit(
                    clause,
                    Rule::EqualityFactoring(DirectInfo {
                        id,
                        detail: Some(DirectDetail::Factoring {
                            second: i,
                            first_forwards,
                            second_forwards,
                        }),
                    }),
                    trace,
                );
            },
        );
    }

    pub fn get_clause(&self, index: usize) -> &Clause {
        &self.steps[index].clause
    }

    pub fn has_step(&self, index: usize) -> bool {
        index < self.steps.len()
    }

    pub fn get_step(&self, index: usize) -> &ProofStep {
        &self.steps[index]
    }

    /// Iterate over all active proof steps.
    pub fn iter_steps(&self) -> impl Iterator<Item = (usize, &ProofStep)> {
        self.steps.iter().enumerate()
    }

    /// Iterate over all proof steps that depend on this id.
    pub fn find_consequences(&self, id: usize) -> impl Iterator<Item = (usize, &ProofStep)> {
        self.steps
            .iter()
            .enumerate()
            .filter(move |(_, step)| step.depends_on_active(id))
    }

    /// Identify the active premise and its orientation, or a self-comparison.
    fn evaluate_literal(&self, literal: &Literal) -> Option<(bool, LiteralTrace)> {
        literal.validate_type();
        if literal.left == literal.right {
            return Some((literal.positive, LiteralTrace::Impossible));
        }
        let (agrees, step, flipped) = self.literal_set.find_with_direction(literal)?;
        if !agrees && literal.needs_element(&self.uncertain) {
            return None;
        }
        Some((agrees, LiteralTrace::Eliminated { step, flipped }))
    }

    /// Simplifies the clause based on both structural rules and the active set.
    /// If the result is redundant given what's already known, return None.
    /// Specializations are allowed, though, even if they're redundant.
    /// If the result is an impossibility, return an empty clause.
    pub fn simplify(&self, mut step: ProofStep) -> Option<ProofStep> {
        if step.clause.is_tautology() {
            return None;
        }

        if self.is_known_long_clause(&step.clause) {
            return None;
        }

        // Most candidates survive unchanged. Scan by reference until a
        // reduction is needed, keeping the original allocation and trace.
        let mut first = None;
        for (index, literal) in step.clause.literals.iter().enumerate() {
            match self.evaluate_literal(literal) {
                Some((true, _)) => return None,
                Some((false, trace)) => {
                    first = Some((index, trace));
                    break;
                }
                None => {}
            }
        }
        let Some((start, first_trace)) = first else {
            #[cfg(any(test, feature = "validate"))]
            step.clause
                .get_local_context()
                .expect("inconsistent local types on an unchanged proof step");
            return Some(step);
        };
        let track_assumption = step.trace.is_none() && step.rule.is_assumption();
        if track_assumption {
            step.trace_assumption();
        }
        let mut output_literals = std::mem::take(&mut step.clause.literals);
        let mut incremental = (track_assumption || step.trace.is_some())
            .then(|| Vec::with_capacity(output_literals.len()));
        let mut new_rules = vec![];
        let mut input = 0;
        let mut kept = 0;
        let mut redundant = false;
        output_literals.retain(|literal| {
            if redundant {
                return false;
            }
            let result = match input.cmp(&start) {
                std::cmp::Ordering::Less => None,
                std::cmp::Ordering::Equal => Some((false, first_trace)),
                std::cmp::Ordering::Greater => self.evaluate_literal(literal),
            };
            input += 1;
            match result {
                Some((true, _)) => {
                    redundant = true;
                    false
                }
                Some((false, trace)) => {
                    if let Some(entries) = &mut incremental {
                        entries.push(trace);
                    }
                    if let Some(id) = trace.step_id() {
                        new_rules.push((id, self.get_step(id)));
                    }
                    false
                }
                None => {
                    if let Some(entries) = &mut incremental {
                        let index = kept;
                        kept += 1;
                        entries.push(LiteralTrace::Output {
                            index,
                            flipped: false,
                        });
                    }
                    true
                }
            }
        });
        if redundant {
            return None;
        }
        let (simplified_clause, trace) =
            step.reduce_literals(output_literals, incremental.as_deref().unwrap_or_default());
        if simplified_clause.is_tautology() {
            return None;
        }
        if self.is_known_long_clause(&simplified_clause) {
            return None;
        }
        let mut result = ProofStep::simplified(step, &new_rules, simplified_clause);
        result.trace = trace;
        Some(result)
    }

    fn add_resolution_targets(
        &mut self,
        step_index: usize,
        literal_index: usize,
        literal: &Literal,
    ) {
        let tree = if literal.positive {
            &mut self.positive_res_targets
        } else {
            &mut self.negative_res_targets
        };
        tree.insert(
            &literal.left,
            ResolutionTarget {
                step_index,
                literal_index,
                left: true,
            },
        );
        tree.insert(
            &literal.right,
            ResolutionTarget {
                step_index,
                literal_index,
                left: false,
            },
        );
    }

    /// Indexes a clause so that it becomes available for future proof step generation.
    /// Return its id.
    fn insert(&mut self, step: ProofStep) -> usize {
        let step_index = self.next_id();
        let clause = &step.clause;

        // Add resolution targets for the new clause.
        for (i, literal) in clause.literals.iter().enumerate() {
            self.add_resolution_targets(step_index, i, literal);
        }

        // Store long clauses here. Short clauses will be kept in the literal set.
        if clause.literals.len() > 1 {
            self.long_clauses.insert(clause.clone());
        }

        self.steps.push(step);
        step_index
    }

    pub fn next_id(&self) -> usize {
        self.steps.len()
    }

    fn add_to_term_graph(
        &mut self,
        pattern_id: usize,
        inspiration_id: Option<usize>,
        term1: TermId,
        term2: TermId,
        forwards: bool,
        equal: bool,
    ) {
        // Store graph edges in the direction of the original pattern.
        let (term1, term2) = if forwards {
            (term1, term2)
        } else {
            (term2, term1)
        };
        if equal {
            self.graph.set_terms_equal_with_inspiration(
                term1,
                term2,
                StepId(pattern_id),
                inspiration_id.map(StepId),
                None,
            );
        } else {
            assert!(inspiration_id.is_none());
            self.graph
                .set_terms_not_equal(term1, term2, StepId(pattern_id));
        }
    }

    // Give the basic laws time to become active. Process only ground
    // assumptions already active at this single scheduling point.
    pub(super) fn try_inverse_contexts(&mut self) {
        for id in 0..self.steps.len() {
            let step = &self.steps[id];
            if step.truthiness == Truthiness::Factual || !step.rule.is_assumption() {
                continue;
            }
            let [eq] = step.clause.literals.as_slice() else {
                continue;
            };
            if !eq.positive
                || eq.left.num_args() != 2
                || eq.left.head() != eq.right.head()
                || eq.has_any_variable()
            {
                continue;
            }
            self.try_common_context(id, &eq.clone());
            if self.graph.has_contradiction_trace() {
                break;
            }
        }
    }

    /// Try a common context on both sides of a ground equation. For
    /// example, a law inv(x) * x = e suggests the context inv(a) * _
    /// when a * b = a * c. It does not imply cancellation by itself.
    /// Each graph edge must come from an actual ground rewrite. Congruence
    /// supplies the link between the two wrapped terms.
    fn try_common_context(&mut self, id: usize, eq: &Literal) {
        let (l, r) = (&eq.left, &eq.right);
        if !eq.positive
            || l.head() != r.head()
            || l.get_head_type() != r.get_head_type()
            || l.num_args() != 2
            || r.num_args() != 2
            || l.get_term_type() != r.get_term_type()
        {
            return;
        }
        let ty = l.get_term_type();
        for side in 0..2 {
            let common = &l.args()[side];
            if common != &r.args()[side]
                || common.get_term_type() != ty
                || l.args()[1 - side].get_term_type() != ty
                || r.args()[1 - side].get_term_type() != ty
            {
                continue;
            }
            // Only try a directly witnessed inverse, without guessing a
            // function from its type or from the spelling of the operator.
            for (pattern_id, step) in self.steps.iter().enumerate() {
                let [law] = step.clause.literals.as_slice() else {
                    continue;
                };
                if !law.positive || !step.rule.is_assumption() || law.right.has_any_variable() {
                    continue;
                }
                let op = &law.left;
                if op.get_term_type() != ty
                    || op.head() != l.head()
                    || op.get_head_type() != l.get_head_type()
                    || op.num_args() != 2
                {
                    continue;
                }
                let Some(x) = op.args()[1 - side].atomic_variable() else {
                    continue;
                };
                let inverse = &op.args()[side];
                if inverse.num_args() != 1
                    || inverse.args()[0].atomic_variable() != Some(x)
                    || inverse.get_term_type() != ty
                {
                    continue;
                }
                let mut map = crate::variable_map::VariableMap::new();
                map.set(x, common.clone());
                let Some(pair) = map.ground_term(op) else {
                    continue;
                };
                // Check both rearrangements and both identity steps before
                // adding anything. Failed probes leave the graph unchanged.
                let context = |input: &Term| -> Option<[(Term, Rewrite); 2]> {
                    let other = &input.args()[1 - side];
                    let mut args = pair.args().to_vec();
                    args[1 - side] = input.clone();
                    let wrapped = pair.replace_args(args);
                    let mut args = input.args().to_vec();
                    args[side] = pair.clone();
                    let regrouped = input.replace_args(args.clone());
                    args[side] = law.right.clone();
                    let reduced = input.replace_args(args);
                    let witness = |from: &Term, to: &Term| {
                        self.rewrite_tree
                            .get_rewrites(from, 0)
                            .into_iter()
                            .find(|rw| &rw.term == to)
                    };
                    let reassociate = witness(&wrapped, &regrouped)?;
                    let simplify = witness(&reduced, other)?;
                    Some([(wrapped, reassociate), (reduced, simplify)])
                };
                let Some(left) = context(l) else {
                    continue;
                };
                let Some(right) = context(r) else {
                    continue;
                };
                let a = self.graph.insert_term(&pair);
                let b = self.graph.insert_term(&law.right);
                self.add_to_term_graph(pattern_id, Some(id), a, b, true, true);
                for (from, rw) in left.into_iter().chain(right) {
                    let start = self.graph.insert_term(&from);
                    let end = self.graph.insert_term(&rw.term);
                    self.add_to_term_graph(rw.pattern_id, Some(id), start, end, rw.forwards, true);
                }
                return;
            }
        }
    }

    /// Inference that is specific to literals.
    fn activate_literal(&mut self, activated_step: &ProofStep, output: &mut Vec<ProofStep>) {
        let activated_id = self.next_id();
        assert_eq!(activated_step.clause.len(), 1);
        let literal = &activated_step.clause.literals[0];

        // Using the literal as a rewrite target.
        if !literal.has_any_variable() {
            // Add this to the term graph.
            let left = self.graph.insert_term(&literal.left);
            let right = self.graph.insert_term(&literal.right);

            self.add_to_term_graph(activated_id, None, left, right, true, literal.positive);

            // The activated step could be rewritten immediately.
            self.activate_rewrite_target(activated_id, &activated_step, output);
        }

        // Using the literal as a rewrite pattern.
        if literal.positive && !activated_step.rule.is_rewrite() {
            // The activated step could be used as a rewrite pattern immediately.
            self.activate_rewrite_pattern(activated_id, &activated_step, output);

            // Index it so that it can be used as a rewrite pattern in the future.
            self.rewrite_tree.insert_literal(activated_id, literal);
        }

        self.literal_set.insert(&literal, activated_id);
    }

    /// Generate all the inferences that can be made from a given clause, plus some existing clause.
    /// This function does not simplify the inferences, or use the inferences to simplify anything else.
    /// The prover will do all forms of simplification separately.
    /// After generation, this clause is added to the active set.
    /// Returns the id of the new clause, and pairs describing how the generated clauses were proved.
    pub fn activate(&mut self, activated_step: ProofStep) -> (usize, Vec<ProofStep>) {
        let mut output = vec![];
        let activated_id = self.next_id();

        // Unification-based inferences don't need to be done on specialization, because
        // they can operate directly on the general form.
        let mut emit = |clause, rule, trace| {
            let mut step = ProofStep::direct(&activated_step, rule, clause);
            step.trace = Some(trace);
            output.push(step);
        };
        self.equality_resolution_inferences(&activated_step.clause, activated_id, &mut emit);
        Self::equality_factoring_inferences(&activated_step.clause, activated_id, &mut emit);
        Self::injectivity_inferences(
            &activated_step.clause,
            activated_id,
            &self.uncertain,
            &mut emit,
        );
        // A positive unit from the library is already a rewrite rule. Splitting
        // every definition here floods unrelated searches with alternatives.
        // Keep both directions for guards, disequalities and local evidence.
        let library_equation = activated_step.truthiness == Truthiness::Factual
            && matches!(activated_step.clause.literals.as_slice(), [lit] if lit.positive);
        // Ground rewriting misses a negative goal with a variable under
        // an operand. Materialize both implications of converse relations.
        let converse = matches!(activated_step.clause.literals.as_slice(), [lit] if lit.left.get_term_type()==crate::term::BOOL && matches!((lit.left.args(),lit.right.args()), ([a,b],[c,d]) if a.is_variable() && b.is_variable() && a!=b && a==d && b==c));
        if !library_equation || converse {
            activated_step
                .clause
                .visit_boolean_reductions(|literal, left_positive, row| {
                    let (clause, trace) = Clause::with_trace(row);
                    emit(
                        clause,
                        Rule::BooleanReduction(DirectInfo {
                            id: activated_id,
                            detail: Some(DirectDetail::Boolean {
                                literal,
                                left_positive,
                            }),
                        }),
                        trace,
                    );
                });
        }

        // Ground replay can refer to an original universal premise. A
        // specialization of a derived equation cannot stand in for it.
        if let Some(literal) = activated_step
            .initial_assumption()
            .filter(|source| *source == &activated_step.clause)
            .and_then(|c| {
                c.extensionality_with(|ty, arg| {
                    let (input, output) = self.arrows.get(usize::from(ty))?.as_ref()?;
                    (*input == arg).then_some(*output)
                })
            })
        {
            let (clause, trace) = Clause::with_trace(vec![literal]);
            emit(clause, Rule::Extensionality(activated_id.into()), trace);
        }

        if self.delay_expansions {
            let mut deferred = std::mem::take(&mut self.pending_resolutions);
            self.visit_resolutions(&activated_step, |step, a, b| {
                if !step.finishes_proof() && Self::binds_prefix(a, b) {
                    deferred.push(step);
                } else {
                    output.push(step);
                }
            });
            self.pending_resolutions = deferred;
        } else {
            self.find_resolutions(&activated_step, &mut output);
        }

        if activated_step.clause.len() == 1 {
            self.activate_literal(&activated_step, &mut output);
        }

        self.insert(activated_step);
        (activated_id, output)
    }

    pub fn iter_clauses(&self) -> impl Iterator<Item = &Clause> {
        self.steps.iter().map(|step| &step.clause)
    }

    /// Find the index of all clauses used to prove the provided step.
    pub fn find_upstream(&self, step: &ProofStep, output: &mut HashSet<usize>) {
        self.find_upstream_with_inspiration(step, false, output);
    }

    /// Traverse mathematical dependencies and, when requested, search inspiration.
    pub fn find_upstream_with_inspiration(
        &self,
        step: &ProofStep,
        include_inspiration: bool,
        output: &mut HashSet<usize>,
    ) {
        let mut pending = vec![];
        for i in step.active_dependencies_with_inspiration(include_inspiration) {
            pending.push(i);
        }
        while !pending.is_empty() {
            let i = pending.pop().unwrap();
            if output.contains(&i) {
                continue;
            }
            output.insert(i);
            for j in self
                .get_step(i)
                .active_dependencies_with_inspiration(include_inspiration)
            {
                pending.push(j);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn resolution_checks_the_eliminated_variable_on_either_side() {
        let mut set = ActiveSet::new();
        set.uncertain.push(crate::term::EMPTY);
        // The shared pivot can hide a variable under a function on either side.
        // Neither universal premise supplies a concrete value for that variable.
        for (pos, neg) in [("c0(c1(x0))", "not c0(x0)"), ("c0(x0)", "not c0(c1(x0))")] {
            let mut positive = ProofStep::mock(pos);
            positive.truthiness = Truthiness::Counterfactual;
            let negative = ProofStep::mock(neg);
            let resolve =
                |active: &ActiveSet| active.try_resolution(0, &positive, 0, 1, &negative, 0, false);
            assert!(resolve(&set).is_none());
            assert!(resolve(&ActiveSet::new()).is_some());
        }
    }

    #[test]
    fn distinguish_prefix_capture_from_plain_substitution() {
        let matched = |a, b| ActiveSet::binds_prefix(&Term::parse(a), &Term::parse(b));
        assert!(matched("x0(c2)", "c1(c3,c2)"));
        assert!(matched("c0(c1(c3,c2))", "c0(x0(c2))"));
        assert!(!matched("x0", "c1(c3,c2)"));
        assert!(!matched("x0(c2)", "c1(c2)"));
    }

    #[test]
    fn prefix_resolution_resumes_once_with_its_pivot() {
        let premise = ProofStep::mock("x0(c2) or c4");
        let mut goal = ProofStep::mock("not c1(c3,c2)");
        goal.truthiness = Truthiness::Counterfactual;
        for reverse in [false, true] {
            let mut set = ActiveSet::for_search();
            let (a, b) = if reverse {
                (goal.clone(), premise.clone())
            } else {
                (premise.clone(), goal.clone())
            };
            set.activate(a);
            let mut eager = vec![];
            set.find_resolutions(&b, &mut eager);
            let expected = eager
                .iter()
                .find(|s| s.clause == Clause::parse("c4"))
                .unwrap();
            let (_, early) = set.activate(b);
            assert!(early.iter().all(|s| s.clause != expected.clause));
            let delayed = set.resume_expansions();
            let step = delayed
                .iter()
                .find(|s| s.clause == expected.clause)
                .unwrap();
            assert_eq!(step.trace, expected.trace);
            assert_eq!(step.truthiness, expected.truthiness);
            assert!(set.resume_expansions().is_empty());
        }
    }

    #[test]
    fn defer_prefix_rewrites_in_both_activation_orders() {
        for reverse in [false, true] {
            let mut set = ActiveSet::for_search();
            let rule = ProofStep::mock("x0(c2) = c4");
            let mut target = ProofStep::mock("c1(c3,c2) != c5");
            target.truthiness = Truthiness::Hypothetical;
            let (a, b) = if reverse {
                (target, rule)
            } else {
                (rule, target)
            };
            set.activate(a);
            let (_, early) = set.activate(b);
            let want = Clause::parse("c4 != c5");
            assert!(early.iter().all(|s| s.clause != want));
            let delayed = set.resume_expansions();
            assert_eq!(delayed.iter().filter(|s| s.clause == want).count(), 1);
            assert_eq!(set.expansion_count(), 0);
            assert!(set.resume_expansions().is_empty());
        }
    }
    #[test]
    fn restrict_binary_resolution_to_ground_pivots() {
        let set = ActiveSet::new();
        for (a, b) in [
            ("c0(x0) or c1", "not c0(c2) or c1"),
            ("c0(c2) or c1", "not c0(x0) or c1"),
        ] {
            let first = ProofStep::mock(a);
            let second = ProofStep::mock(b);
            let i = first
                .clause
                .literals
                .iter()
                .position(|l| l.to_string() != "c1")
                .unwrap();
            let j = second
                .clause
                .literals
                .iter()
                .position(|l| !l.positive)
                .unwrap();
            assert!(set
                .try_resolution(0, &first, i, 1, &second, j, false)
                .is_none());
        }
    }
    #[test]
    fn unchanged_assumptions_keep_their_literals_and_need_no_trace() {
        let set = ActiveSet::new();
        let premise = ProofStep::mock("c0 = c3 or c1 = c3 or c2 = c3");
        let storage = premise.clause.literals.as_ptr();
        let unchanged = set.simplify(premise).unwrap();
        assert_eq!(storage, unchanged.clause.literals.as_ptr());
        assert!(unchanged.literal_trace().is_empty());
        let Rule::Assumption(info) = unchanged.rule else {
            panic!("expected an assumption")
        };
        assert!(info.original.is_none());
    }

    #[test]
    fn active_reductions_keep_the_first_assumption() {
        let mut set = ActiveSet::new();
        let first = set.activate(ProofStep::mock("c0 != c3")).0;
        let premise = ProofStep::mock("c0 = c3 or c1 = c3 or c2 = c3");
        let reduced = set.simplify(premise.clone()).unwrap();
        let second = set.activate(ProofStep::mock("c1 != c3")).0;
        let reduced = set.simplify(reduced).unwrap();
        assert_eq!(reduced.clause, Clause::parse("c2 = c3"));
        let Rule::Assumption(info) = reduced.rule else {
            unreachable!()
        };
        let original = info.original.unwrap();
        assert_eq!(original.0, premise.clause);
        let mut used: Vec<_> = original
            .1
            .iter()
            .filter_map(LiteralTrace::step_id)
            .collect();
        used.sort();
        assert_eq!(used, [first, second]);
    }
    #[test]
    fn search_limits_repeated_pairs_to_unit_clauses() {
        for atom in ["c3(x0, x0) != c3(c2, c2)", "c3(x0, c2) != c3(c2, x0)"] {
            assert_eq!(ActiveSet::injectivity(&Clause::parse(atom)).len(), 1);
            let conditional = Clause::parse(&format!("{atom} or c4(x0)"));
            assert!(ActiveSet::injectivity(&conditional).is_empty());
            assert_eq!(conditional.injectivities().len(), 1);
        }
    }

    #[test]
    fn eliminate_only_the_unique_differing_argument() {
        let mut set = ActiveSet::new();
        let (_, steps) = set.activate(ProofStep::mock("c3(c1, x0) != c3(c1, c2) or c4(x0)"));
        let step = steps
            .iter()
            .find(|s| matches!(s.rule, Rule::Injectivity(_)))
            .unwrap();
        let Rule::Injectivity(info) = &step.rule else {
            unreachable!()
        };
        assert_eq!(
            info.detail,
            Some(DirectDetail::Function {
                literal: 0,
                argument: 1
            })
        );
        assert_eq!(step.clause, Clause::parse("c2 != x0 or c4(x0)"));
        assert!(ActiveSet::injectivity(&Clause::parse("c3(c1, x0) != c3(c2, c4)")).is_empty());
    }
    #[test]
    fn equality_resolution_records_the_pivot_and_survivor() {
        let mut set = ActiveSet::new();
        let (_, steps) = set.activate(ProofStep::mock("c1(x0) != c1(x1) or c2(x0, x1)"));
        let step = steps
            .iter()
            .find(|s| matches!(s.rule, Rule::EqualityResolution(_)))
            .unwrap();
        assert_eq!(step.clause, Clause::parse("c2(x0, x0)"));
        assert_eq!(
            step.literal_trace(),
            [
                LiteralTrace::Impossible,
                LiteralTrace::Output {
                    index: 0,
                    flipped: false
                }
            ]
        );
    }
    #[test]
    fn factoring_uses_the_actual_orientation_of_each_equality() {
        for a in [true, false] {
            for b in [true, false] {
                let mut source = ProofStep::mock("c4 = c2 or c4 = c1");
                if !a {
                    source.clause.literals[0].flip();
                }
                if !b {
                    source.clause.literals[1].flip();
                }
                let mut set = ActiveSet::new();
                let (_, steps) = set.activate(source.clone());
                let n = crate::kernel::kernel_context::KernelContext::new();
                let mut proof = crate::proof::Proof::new(
                    &n,
                    &crate::acorn_value::AcornValue::Bool(false),
                    crate::proof::Difficulty::Simple,
                );
                proof.add_step(crate::proof_step::ProofStepId::Active(0), &source);
                let step = steps
                    .iter()
                    .find(|s| matches!(s.rule, Rule::EqualityFactoring(_)))
                    .unwrap();
                let inputs = proof
                    .reconstruct_step(step, crate::variable_map::VariableMap::new())
                    .unwrap();
                assert_eq!(inputs.len(), 1);
                assert_eq!(
                    inputs[0].1.specialize_clause(&source.clause),
                    Some(Clause::parse("c4 = c2 or c4 = c1"))
                );
            }
        }
    }
    #[test]
    fn factoring_records_the_selected_terms() {
        let mut set = ActiveSet::new();
        let (id, steps) = set.activate(ProofStep::mock("c3 = c1 or c2 = c1"));
        let found = steps
            .iter()
            .filter_map(|s| match &s.rule {
                Rule::EqualityFactoring(info) => Some(*info),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(
            found,
            [DirectInfo {
                id,
                detail: Some(DirectDetail::Factoring {
                    second: 1,
                    first_forwards: false,
                    second_forwards: false
                })
            }]
        );
    }
    #[test]
    fn factoring_requires_two_positive_equalities() {
        for clause in [
            Clause::impossible(),
            Clause::parse("c1 = c2"),
            Clause::parse("c1 != c2 or c3 = c4"),
        ] {
            assert!(ActiveSet::equality_factoring(&clause).is_empty());
        }
    }
    #[test]
    fn rewrite_direction_is_relative_to_the_original_sides() {
        let target = Literal::parse("c3 != c1");
        assert_eq!(
            target.replace_at_path(false, &[], Term::parse("c4")),
            (Literal::parse("c4 != c3"), true)
        );
        assert_eq!(
            target.replace_at_path(false, &[], Term::parse("c2")),
            (Literal::parse("c3 != c2"), false)
        );
        assert_eq!(
            target.replace_at_path(true, &[], Term::parse("c0")),
            (Literal::parse("c1 != c0"), true)
        );
    }
    #[test]
    fn preserve_the_position_of_a_self_disequality() {
        let pattern = ProofStep::mock("c3 = c1");
        let target = ProofStep::mock("c3 != c1");
        let step = ProofStep::rewrite(0, &pattern, 1, &target, true, &[], &Term::parse("c1"));
        assert!(step.clause.is_impossible());
        assert_eq!(step.literal_trace(), [LiteralTrace::Impossible]);
    }
    #[test]
    fn rewrite_positions_start_after_replacement() {
        let pattern = ProofStep::mock("c3 = c1");
        let target = ProofStep::mock("c3 != c2");
        let step = ProofStep::rewrite(
            1,
            &pattern,
            2,
            &target,
            true,
            &[],
            &crate::term::Term::parse("c1"),
        );
        assert_eq!(step.clause, Clause::parse("c2 != c1"));
        let trace = step.trace.unwrap();
        assert_eq!(step.rule.trace_source(), Some(2));
        assert_eq!(
            trace,
            [LiteralTrace::Output {
                index: 0,
                flipped: false
            }]
        );
    }
    #[test]
    fn simplification_composes_positions_with_elimination() {
        let mut set = ActiveSet::new();
        let premise = set.activate(ProofStep::mock("c1 != c2")).0;
        let mut step = ProofStep::mock("c1 = c2 or c3 = c4");
        let i = step
            .clause
            .literals
            .iter()
            .position(|l| l.left == set.get_step(premise).clause.literals[0].left)
            .unwrap();
        step.trace = Some(
            (0..2)
                .map(|index| LiteralTrace::Output {
                    index,
                    flipped: true,
                })
                .collect(),
        );
        let step = set.simplify(step).unwrap();
        assert_eq!(step.literal_trace().len(), 2);
        assert_eq!(
            step.literal_trace()[i],
            LiteralTrace::Eliminated {
                step: premise,
                flipped: true
            }
        );
        assert_eq!(
            step.literal_trace()[1 - i],
            LiteralTrace::Output {
                index: 0,
                flipped: true
            }
        );
        assert_eq!(step.simplification_rules, vec![premise]);
    }
    #[test]
    fn pivot_reversal_does_not_reverse_an_unrelated_output() {
        let set = ActiveSet::new();
        let mut long = ProofStep::mock("c2 = c1 or c4 = c3");
        let short = ProofStep::mock("c2 != c1");
        let i = long
            .clause
            .literals
            .iter()
            .position(|l| l.left == short.clause.literals[0].left)
            .unwrap();
        long.clause.literals[i].flip();
        let step = set.try_resolution(0, &long, i, 1, &short, 0, true).unwrap();
        let trace = step.trace.unwrap();
        assert_eq!(
            trace[i],
            LiteralTrace::Eliminated {
                step: 1,
                flipped: true
            }
        );
        assert_eq!(
            trace[1 - i],
            LiteralTrace::Output {
                index: 0,
                flipped: false
            }
        );
    }
    #[test]
    fn a_synthetic_assumption_has_no_resolution_history() {
        let assumption = ProofStep::mock("c0 = c1");
        assert!(assumption.trace.is_none());
        assert!(assumption.literal_trace().is_empty());
    }
    #[test]
    fn normalizing_a_literal_records_its_own_direction() {
        let a = Term::parse("c1");
        let b = Term::parse("c2(c1)");
        let (first, flip) = Literal::new_with_flip(false, a.clone(), b.clone());
        let (second, other) = Literal::new_with_flip(false, b, a);
        assert_eq!(first, second);
        assert!(!first.positive);
        assert_ne!(flip, other);
    }
    use super::*;

    #[test]
    fn rewrite_graph_retains_the_first_concrete_inspiration_in_both_activation_orders() {
        for pattern_first in [false, true] {
            let mut set = ActiveSet::new();
            let pattern = ProofStep::mock("c1(x0) = x0");
            let target = ProofStep::mock("c1(c2) != c2");
            let (pattern_id, target_id) = if pattern_first {
                (set.activate(pattern).0, set.activate(target).0)
            } else {
                let target_id = set.activate(target).0;
                (set.activate(pattern).0, target_id)
            };
            let subterm = set.subterm_map[&Term::parse("c1(c2)")];
            assert_eq!(set.subterms[subterm].inspiration_id, target_id);
            let contradiction = set.graph.get_contradiction().unwrap();
            assert_eq!(contradiction.inequality_id, target_id);
            assert!(contradiction.rewrite_chain.iter().any(|step| {
                step.source.pattern_id == StepId(pattern_id)
                    && step.source.inspiration_id == Some(StepId(target_id))
            }));
        }
    }

    #[test]
    fn specialization_advice_reaches_inspiration_without_changing_proof_dependencies() {
        let mut set = ActiveSet::new();
        let pattern = ProofStep::mock("c1(x0) = x0");
        let pattern_id = set.insert(pattern.clone());
        let support = ProofStep::mock("c2 = c3");
        let support_id = set.insert(support.clone());
        let inspiration = ProofStep::new_direct(
            &support,
            Rule::Injectivity(support_id.into()),
            Clause::parse("c1(c2) = c4"),
        );
        let inspiration_id = set.insert(inspiration);
        let specialized = ProofStep::new_specialization_with_inspiration(
            pattern_id,
            Some(inspiration_id),
            &pattern,
            Clause::parse("c1(c2) = c2"),
        );
        assert_eq!(specialized.active_dependencies(), vec![pattern_id]);
        assert!(!specialized.depends_on_active(inspiration_id));
        assert_eq!(
            (
                specialized.truthiness,
                specialized.proof_size,
                specialized.depth
            ),
            (pattern.truthiness, pattern.proof_size + 1, pattern.depth)
        );
        let mut mathematical = HashSet::new();
        set.find_upstream(&specialized, &mut mathematical);
        assert_eq!(mathematical, HashSet::from([pattern_id]));
        let mut advice = HashSet::new();
        set.find_upstream_with_inspiration(&specialized, true, &mut advice);
        assert_eq!(
            advice,
            HashSet::from([pattern_id, inspiration_id, support_id])
        );
        let legacy =
            ProofStep::new_specialization(pattern_id, &pattern, specialized.clause.clone());
        assert_eq!(
            legacy.active_dependencies_with_inspiration(true),
            vec![pattern_id]
        );
    }

    #[test]
    fn broad_expansions_resume_exactly_once_in_either_arrival_order() {
        for target_first in [false, true] {
            let rule = ProofStep::mock("c1(x0) = x0");
            let mut target = ProofStep::mock("c2 != c3");
            target.truthiness = Truthiness::Hypothetical;
            let steps = if target_first {
                [target, rule]
            } else {
                [rule, target]
            };
            let mut eager = ActiveSet::new();
            let mut delayed = ActiveSet::for_search();
            let mut expected = vec![];
            let mut actual = vec![];
            for step in steps {
                expected.extend(eager.activate(step.clone()).1);
                actual.extend(delayed.activate(step).1);
            }
            assert_eq!(expected.len(), actual.len() + 2);
            actual.extend(delayed.resume_expansions());
            assert!(delayed.resume_expansions().is_empty());
            assert_eq!(actual.len(), expected.len());
            for (got, want) in actual.iter().zip(expected.iter()) {
                assert_eq!(got.clause, want.clause);
                assert_eq!(got.truthiness, want.truthiness);
                assert_eq!(format!("{:?}", got.rule), format!("{:?}", want.rule));
            }
        }
    }
    #[test]
    fn test_activate_rewrite_pattern() {
        // Create an active set that knows c0(c3) = c2
        let mut set = ActiveSet::new();
        let mut step = ProofStep::mock("c0(c3) = c2");
        step.truthiness = Truthiness::Hypothetical;
        set.activate(step);

        // We should be able replace c1 with c3 in "c0(c3) = c2"
        let pattern_step = ProofStep::mock("c1 = c3");
        let mut result = vec![];
        set.activate_rewrite_pattern(1, &pattern_step, &mut result);

        assert_eq!(result.len(), 1);
        let expected = Clause::new(vec![Literal::equals(
            Term::parse("c0(c1)"),
            Term::parse("c2"),
        )]);
        assert_eq!(result[0].clause, expected);
    }

    #[test]
    fn test_activate_rewrite_target() {
        // Create an active set that knows c1 = c3
        let mut set = ActiveSet::new();
        let step = ProofStep::mock("c1 = c3");
        set.activate(step);

        // We want to use c0(c3) = c2 to get c0(c1) = c2.
        let mut target_step = ProofStep::mock("c0(c3) = c2");
        target_step.truthiness = Truthiness::Hypothetical;
        let mut result = vec![];
        set.activate_rewrite_target(1, &target_step, &mut result);
        assert_eq!(result.len(), 1);
    }

    #[test]
    fn test_equality_resolution() {
        let old_clause = Clause::new(vec![
            Literal::not_equals(Term::parse("x0"), Term::parse("c0")),
            Literal::equals(Term::parse("x0"), Term::parse("c1")),
        ]);
        let clauses = ActiveSet::equality_resolution(&old_clause);
        assert_eq!(clauses.len(), 1);
        assert!(clauses[0].len() == 1);
        assert_eq!(format!("{}", clauses[0]), "c1 = c0".to_string());
    }

    #[test]
    fn test_mutually_recursive_equality_resolution() {
        // This is a bug we ran into. It shouldn't work
        let clause = Clause::parse("c0(x0, c0(x1, c1(x2))) != c0(c0(x2, x1), x0)");
        assert!(ActiveSet::equality_resolution(&clause).is_empty());
    }

    #[test]
    fn test_equality_factoring_basic() {
        let old_clause = Clause::new(vec![
            Literal::equals(Term::parse("x0"), Term::parse("c0")),
            Literal::equals(Term::parse("x1"), Term::parse("c0")),
        ]);
        let new_clauses = ActiveSet::equality_factoring(&old_clause);
        let expected = Clause::parse("c0 = x0");
        for c in &new_clauses {
            if *c == expected {
                return;
            }
        }
        panic!("Did not find expected clause");
    }

    #[test]
    fn test_matching_entire_literal() {
        let mut set = ActiveSet::new();
        let mut step = ProofStep::mock("not c2(c0(c0(x0))) or c1(x0) != x0");
        step.truthiness = Truthiness::Factual;
        set.activate(step);
        let mut step = ProofStep::mock("c1(c3) = c3");
        step.truthiness = Truthiness::Counterfactual;
        let (_, new_clauses) = set.activate(step);
        assert_eq!(new_clauses.len(), 1);
        assert_eq!(
            new_clauses[0].clause.to_string(),
            "not c2(c0(c0(c3)))".to_string()
        );
    }

    #[test]
    fn test_equality_factoring_variable_numbering() {
        // This is a bug we ran into
        let mut set = ActiveSet::new();

        // Nonreflexive rule of less-than
        let step = ProofStep::mock("not c1(x0, x0)");
        set.activate(step);

        // Trichotomy
        let clause = Clause::parse("c1(x0, x1) or c1(x1, x0) or x0 = x1");
        let output = ActiveSet::equality_factoring(&clause);
        assert_eq!(output[0].to_string(), "c1(x0, x0) or x0 = x0");
    }

    #[test]
    fn test_self_referential_resolution() {
        // This is a bug we ran into. These things should not unify
        let mut set = ActiveSet::new();
        set.activate(ProofStep::mock("g2(x0, x0) = g0"));
        let mut step = ProofStep::mock("g2(g2(g1(c0, x0), x0), g2(x1, x1)) != g0");
        step.truthiness = Truthiness::Counterfactual;
        let mut results = vec![];
        set.find_resolutions(&step, &mut results);
        assert_eq!(results.len(), 0);
    }
    #[test]
    fn binary_resolution_preserves_each_boolean_valuation() {
        let set = ActiveSet::new();
        let positive = ProofStep::mock("c0 or c1");
        let negative = ProofStep::mock("not c0 or c1");
        let pos_index = positive
            .clause
            .literals
            .iter()
            .position(|lit| lit.to_string() == "c0")
            .unwrap();
        let neg_index = negative
            .clause
            .literals
            .iter()
            .position(|lit| lit.to_string() == "not c0")
            .unwrap();
        let result = set
            .try_resolution(0, &positive, pos_index, 1, &negative, neg_index, false)
            .unwrap();
        assert_eq!(result.clause.to_string(), "c1");
        for a in [false, true] {
            for b in [false, true] {
                let premises = (a || b) && (!a || b);
                assert!(!premises || b);
            }
        }
        let different = ProofStep::mock("not c0 or c2");
        let neg_index = different
            .clause
            .literals
            .iter()
            .position(|lit| lit.to_string() == "not c0")
            .unwrap();
        assert!(set
            .try_resolution(0, &positive, pos_index, 1, &different, neg_index, false)
            .is_none());
    }
}

impl ActiveSet {
    /// Validate before activation mutates the rewrite, resolution and congruence indexes.
    pub fn activate_in(
        &mut self,
        step: ProofStep,
        kernel: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<(usize, Vec<ProofStep>), &'static str> {
        step.validate_conclusion(kernel)?;
        Ok(self.activate(step))
    }
}
#[test]
fn a_bad_signature_leaves_the_active_set_untouched() {
    let mut set = ActiveSet::new();
    let k = crate::kernel::kernel_context::KernelContext::new();
    assert!(set.activate_in(ProofStep::mock("g0 = g1"), &k).is_err());
    assert_eq!(set.iter_steps().count(), 0);
}

#[test]
fn cancellation_needs_all_three_laws() {
    for (inverse, unit, equation) in [
        (
            "c0(c1(x0), x0) = c2",
            "c0(c2,x0) = x0",
            "c0(c3,c4) = c0(c3,c5)",
        ),
        (
            "c0(x0,c1(x0)) = c2",
            "c0(x0,c2) = x0",
            "c0(c4,c3) = c0(c5,c3)",
        ),
    ] {
        for omit in 0..=3 {
            let mut set = ActiveSet::new();
            for (i, law) in [inverse, "c0(c0(x0,x1),x2) = c0(x0,c0(x1,x2))", unit]
                .iter()
                .enumerate()
            {
                if i != omit {
                    set.activate(ProofStep::mock(law));
                }
            }
            let mut premise = ProofStep::mock(equation);
            premise.truthiness = Truthiness::Hypothetical;
            set.activate(premise);
            set.activate(ProofStep::mock("c4 != c5"));
            set.try_inverse_contexts();
            assert_eq!(set.graph.has_contradiction_trace(), omit == 3, "{omit}");
        }
    }
}

#[test]
fn library_resolution_requires_an_applied_function_from_the_guard() {
    let equation = ProofStep::mock("c0(c2(x0)) = c1(c3(x0))");
    let admitted = |source: &str| {
        let law = ProofStep::mock(source);
        (0..law.clause.len()).any(|i| ActiveSet::projects_function(&equation, &law, i))
    };
    assert!(admitted("c0(x0) != c1(x1) or c4(x0, x2) = x1(x2)"));
    for ordinary in [
        "c0(x0) = c1(x1) or c4(x0, x2) = x1(x2)",
        "c0(x0) != c1(x1) or c4(x0, x2) = c3(x2)",
        "c0(x0) != c1(x1) or c4(x0, x2) = x1",
        "c0(x0) != c1(x1) or c4(x0, x2) = x3(x2)",
        "c0(x0) != c1(x1) or c4(x0, x2) = x1(x2) or c5",
    ] {
        assert!(!admitted(ordinary), "{ordinary}");
    }
}

#[test]
fn both_boolean_literals_must_agree_on_the_same_ground_input() {
    let l = Literal::parse;
    let check = ActiveSet::matches_boolean_pair;
    let (a, b, c) = (l("not c1(x0)"), l("c2(x0)"), l("c1(c3)"));
    assert!(check(&a, &b, &c, &l("c2(c3)")));
    assert!(!check(&a, &b, &c, &l("c2(c4)")));
    assert!(!check(&a, &l("c2(x1)"), &c, &l("c2(c3)")));
}
