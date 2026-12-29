// Modified for Venticorn.
use crate::clause::{Clause, LiteralTrace};
use crate::kernel::fingerprint::FingerprintSpecializer;
use crate::literal::Literal;
use crate::proof_step::ProofStep;
use crate::saturation::features::Features;
use crate::saturation::score::Score;
use crate::saturation::scorer::{default_scorer, Scorer};
use crate::term::Term;
use crate::variable_map::VariableMap;
use fxhash::FxHashMap as HashMap;
use std::collections::hash_map::Entry;
use std::collections::BTreeSet;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BacklogPolicy {
    PreferGoal,
    PreferSmall,
}

// The PassiveSet stores a bunch of clauses.
// A clause in the passive set can be activated, and it can be simplified, but to do
// anything more complicated it needs to be activated first.
#[derive(Clone)]
pub struct PassiveSet {
    // A closed witness can discharge both halves of a conjunction.
    pub(super) prefer_ground: bool,
    checked_types: usize,
    pub(super) uncertain: Vec<crate::term::ClosedType>,
    // Stores clauses in the passive set, along with their score.
    // We never shrink this vector, we just replace its entries with None.
    // The index into clauses acts like an id, but that id doesn't mean anything outside of the
    // PassiveSet.
    clauses: Vec<Option<(ProofStep, Score)>>,

    // Stores (score, clause id).
    // The queue lets us pick the highest-scoring clause to activate next.
    queue: BTreeSet<(Score, usize)>,

    // Stores (clause id, literal index) for each literal in each passive clause.
    // We currently don't clean this up by removing old clause ids, so when we retrieve from
    // it we need to check that the clause is still in the passive set.
    literals: FingerprintSpecializer<(usize, usize)>,

    // Stores every clause in clauses that is just a single literal, along with its index.
    // The format is
    // (left, right) -> (positive, index into clauses)
    singles: HashMap<(Term, Term), (bool, usize)>,

    // Set if we ever discover a contradiction between two members of the passive set.
    contradiction: Option<(usize, usize)>,

    // Whether every step we have activated is shallow.
    // This flag starts as true and flips to false once we activate a non-shallow step.
    pub all_shallow: bool,

    // We do reference counting so that we don't have to clone the scorer when we clone the prover.
    // For now this doesn't really matter, but maybe in the future the scorer will have a large model,
    // some affiliated GPU state, something like that.
    scorer: Arc<dyn Scorer + Send + Sync>,
    ignore_depth: bool,
}

// Whether (left1, right1) can be specialized to get (left2, right2).
// Only tries this direction.
// Terms do not have to have variables normalized.
fn pair_specializes(left1: &Term, right1: &Term, left2: &Term, right2: &Term) -> bool {
    if left1.get_term_type() != left2.get_term_type()
        || right1.get_term_type() != right2.get_term_type()
    {
        return false;
    }
    let mut s = VariableMap::new();
    s.match_terms(left1, left2) && s.match_terms(right1, right2)
}

// Match a second occurrence against the original orientation of the unit.
// Each use can require its own substitution and direction.
fn match_direction(left: &Term, right: &Term, literal: &Literal) -> Option<bool> {
    if pair_specializes(left, right, &literal.left, &literal.right) {
        return Some(false);
    }
    pair_specializes(left, right, &literal.right, &literal.left).then_some(true)
}

// The indexed occurrence already matched. Other occurrences may match in
// either direction and are independently quantified uses of the same unit.
fn make_simplified(
    step: &mut ProofStep,
    unit: &Literal,
    activated_id: usize,
    index: usize,
    flipped: bool,
) -> Option<Clause> {
    step.trace_assumption();
    let literals = std::mem::take(&mut step.clause.literals);
    let mut updates = (step.rule.is_assumption() || step.trace.is_some())
        .then(|| Vec::with_capacity(literals.len()));
    let mut output = Vec::with_capacity(literals.len() - 1);
    for (i, literal) in literals.into_iter().enumerate() {
        let direction = if i == index {
            Some(flipped)
        } else {
            match_direction(&unit.left, &unit.right, &literal)
        };
        if let Some(flipped) = direction {
            if literal.positive == unit.positive {
                return None;
            }
            if let Some(trace) = &mut updates {
                trace.push(LiteralTrace::Eliminated {
                    step: activated_id,
                    flipped,
                });
            }
        } else {
            if let Some(trace) = &mut updates {
                trace.push(LiteralTrace::Output {
                    index: output.len(),
                    flipped: false,
                });
            }
            output.push(literal);
        }
    }
    let (clause, trace) = step.reduce_literals(output, updates.as_deref().unwrap_or_default());
    step.trace = trace;
    Some(clause)
}

impl PassiveSet {
    pub fn new() -> PassiveSet {
        PassiveSet {
            prefer_ground: false,
            checked_types: 0,
            uncertain: Vec::new(),
            clauses: vec![],
            queue: BTreeSet::new(),
            literals: FingerprintSpecializer::new(),
            singles: HashMap::default(),
            contradiction: None,
            all_shallow: true,
            scorer: default_scorer().into(),
            ignore_depth: false,
        }
    }

    pub(super) fn set_policy(&mut self, policy: super::scorer::Policy) -> Result<(), String> {
        debug_assert!(self.clauses.is_empty());
        self.scorer = policy.scorer()?.into();
        self.ignore_depth = policy == super::scorer::Policy::OnnxNoShallow;
        Ok(())
    }
    pub(super) fn register_domains(&mut self, store: &crate::type_store::TypeStore) {
        store.extend_empty_candidates(&mut self.checked_types, &mut self.uncertain);
    }

    // Adding many new steps at once.
    pub fn push_batch(&mut self, steps: Vec<ProofStep>) {
        if steps.is_empty() {
            return;
        }
        let features = steps.iter().map(Features::new).collect::<Vec<_>>();
        let scores = Score::batch(self.scorer.as_ref(), &features);
        for (step, score) in steps.into_iter().zip(scores.into_iter()) {
            self.push_with_score(step, score);
        }
    }

    // A rewrite such as f(x, f(g(x), y)) -> f(f(x, g(x)), y)
    // can expose a cancellation. This is a syntactic priority hint only.
    // No identity for f or g is assumed.
    fn exposes_pair(term: &Term) -> bool {
        let [left, _] = term.args() else {
            return false;
        };
        if left.head() != term.head() {
            return false;
        }
        let [a, b] = left.args() else {
            return false;
        };
        a.args() == std::slice::from_ref(b) || b.args() == std::slice::from_ref(a)
    }

    // Adding a new step when we have already scored it.
    fn push_with_score(&mut self, step: ProofStep, mut score: Score) {
        if self.ignore_depth {
            score.ignore_depth();
        }
        const LARGE_SEARCH: usize = 16_384;
        if self.clauses.len() >= LARGE_SEARCH {
            if let crate::proof_step::Rule::Rewrite(info) = &step.rule {
                if info.forwards
                    && Self::exposes_pair(&info.replacement)
                    && !step.clause.has_any_variable()
                {
                    score.adjust_priority(0.25);
                }
            }
        }
        // Only adjust ordering once alternatives have grown large.
        // Variables remain eligible and assumption priorities are unchanged.
        if self.prefer_ground
            && self.clauses.len() >= LARGE_SEARCH
            && !step.rule.is_assumption()
            && step.clause.has_any_variable()
        {
            score.penalize(0.8);
        }

        let id = self.clauses.len();

        for (i, literal) in step.clause.literals.iter().enumerate() {
            self.literals.insert(literal, (id, i));
        }
        if step.clause.literals.len() == 1
            && !step.clause.literals[0].needs_element(&self.uncertain)
        {
            let literal = &step.clause.literals[0];
            match self
                .singles
                .entry((literal.left.clone(), literal.right.clone()))
            {
                Entry::Occupied(mut e) => {
                    let (existing_positive, existing_id) = e.get();
                    if self.clauses[*existing_id].is_none() {
                        e.insert((literal.positive, id));
                    } else if *existing_positive != literal.positive {
                        // We have a contradiction.
                        self.contradiction = Some((*existing_id, id));
                    }
                }
                Entry::Vacant(entry) => {
                    entry.insert((literal.positive, id));
                }
            }
        }
        self.clauses.push(Some((step, score)));
        self.queue.insert((score, id));
    }

    // Whether the next activation stays within the shallow-only search boundary.
    pub fn can_pop_shallow(&self) -> bool {
        self.all_shallow && self.next_shallow().is_some()
    }

    // Keep the short depth budget and also admit reductions sharing a single
    // opening, even when their depth grows. Full searches continue
    // to use the scorer's depth bucket and sampling order.
    fn next_shallow(&self) -> Option<(Score, usize)> {
        self.queue
            .iter()
            .rev()
            .find(|(score, id)| {
                score.is_shallow()
                    || self.clauses[*id].as_ref().is_some_and(|(step, _)| {
                        step.is_shallow() || (self.ignore_depth && step.depth < 2)
                    })
            })
            .copied()
    }

    #[cfg(test)]
    pub(super) fn pop_shallow(&mut self) -> Option<ProofStep> {
        self.pop_shallow_entry().map(|e| e.0)
    }
    pub(super) fn pop_shallow_entry(&mut self) -> Option<(ProofStep, bool, usize, Score)> {
        let key = self.next_shallow()?;
        self.queue.remove(&key);
        Some((self.clauses[key.1].take()?.0, true, key.1, key.0))
    }

    // Compatibility alias for the explicitly shallow search boundary.
    pub fn can_pop_for_verification(&self) -> bool {
        self.can_pop_shallow()
    }

    /// Discount only work already waiting at a scheduling boundary.
    /// New deductions retain their original scores. Rebuild the ordering
    /// from live IDs without changing indexes or inference provenance.
    pub(super) fn reprioritize(&mut self, policy: BacklogPolicy) {
        let mut next = Vec::with_capacity(self.len());
        for &(_, id) in &self.queue {
            let (step, score) = self.clauses[id].as_mut().expect("missing queued step");
            match policy {
                BacklogPolicy::PreferGoal
                    if step.truthiness == crate::proof_step::Truthiness::Hypothetical =>
                {
                    score.penalize(1.0)
                }
                BacklogPolicy::PreferSmall => score.penalize(step.clause.atom_count() as f32 * 0.1),
                _ => {}
            }
            next.push((*score, id));
        }
        self.queue = next.into_iter().collect();
    }

    pub fn pop(&mut self) -> Option<ProofStep> {
        self.pop_next(false)
    }

    /// On a sampling turn, look up the best deep step in the same tree.
    /// Keep the default order on a tie, or if the queue has a contradiction.
    pub(super) fn pop_next(&mut self, sample_deep: bool) -> Option<ProofStep> {
        self.pop_scored(sample_deep).map(|(step, _)| step)
    }
    pub(super) fn pop_scored(&mut self, sample_deep: bool) -> Option<(ProofStep, bool)> {
        self.pop_entry(sample_deep)
            .map(|(step, shallow, _, _)| (step, shallow))
    }
    pub(super) fn pop_entry(
        &mut self,
        sample_deep: bool,
    ) -> Option<(ProofStep, bool, usize, Score)> {
        let alternative = if sample_deep {
            let (best, _) = self.queue.last()?;
            if best.is_shallow() {
                self.queue
                    .range(..(Score::shallow_floor(), 0))
                    .next_back()
                    .copied()
                    .filter(|(score, _)| score.beats_shallow(best))
            } else {
                None
            }
        } else {
            None
        };
        let (score, id) = match alternative {
            Some(key) => self
                .queue
                .take(&key)
                .expect("selected entry must be present"),
            None => self.queue.pop_last()?,
        };
        // Sampling a deep bucket in full search closes the resumable shallow pass.
        let shallow = score.is_shallow()
            || (self.ignore_depth
                && self.clauses[id]
                    .as_ref()
                    .is_some_and(|(step, _)| step.depth < 2));
        if !shallow {
            self.all_shallow = false;
        }
        match self.clauses[id].take() {
            Some((step, _)) => Some((step, shallow, id, score)),
            None => panic!("Queue and clauses are out of sync"),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.queue.is_empty()
    }

    // Checks just the left->right direction for simplification.
    fn simplify_one_direction(
        &mut self,
        activated_id: usize,
        activated_step: &ProofStep,
        left: &Term,
        right: &Term,
        flipped: bool,
    ) {
        let unit = &activated_step.clause.literals[0];
        let positive = unit.positive;
        let mut new_steps = vec![];
        for &(clause_id, literal_index) in self.literals.find_specializing(left, right) {
            let step = match &self.clauses[clause_id] {
                Some((step, _)) => step,
                None => {
                    // The clause was already removed, so this is a dead reference.
                    // Maybe we could more actively clean these up.
                    continue;
                }
            };

            let literal = &step.clause.literals[literal_index];
            let literal_positive = literal.positive;

            // We've only checked fingerprints. We need to check if they actually match.
            // The index may normalize and renumber a reversed view. Recheck
            // in the original unit's order so proof reconstruction uses its slots.
            let (a, b) = if flipped {
                (&literal.right, &literal.left)
            } else {
                (&literal.left, &literal.right)
            };
            if !pair_specializes(&unit.left, &unit.right, a, b) {
                continue;
            }

            if step.rule.is_assumption() && positive == literal_positive {
                // This assumption is redundant, implied by an existing clause.
                // But, let's keep it, because we might use it for rewrite inspiration.
                continue;
            }

            // Matching a universal unit against a variable is not evidence
            // that there is a value to instantiate the variable with.
            if positive != literal_positive && literal.needs_element(&self.uncertain) {
                continue;
            }
            // It matches. So we're definitely removing the existing clause.
            let (mut step, score) = self.clauses[clause_id].take().unwrap();
            self.queue.remove(&(score, clause_id));

            if positive == literal_positive {
                // The whole passive clause is implied by the activated clause.
                // So it's just redundant. We can forget about it.
                continue;
            }
            let Some(new_clause) =
                make_simplified(&mut step, unit, activated_id, literal_index, flipped)
            else {
                continue;
            };
            let trace = step.trace.take();
            let mut result =
                ProofStep::simplified(step, &[(activated_id, activated_step)], new_clause);
            result.trace = trace;
            new_steps.push(result);
        }

        self.push_batch(new_steps);
    }

    // Read the contradiction already detected during insertion without copying steps.
    pub(crate) fn has_contradiction(&self) -> bool {
        self.live_pair().is_some()
    }

    fn live_pair(&self) -> Option<(&ProofStep, &ProofStep)> {
        let (a, b) = self.contradiction?;
        Some((&self.clauses[a].as_ref()?.0, &self.clauses[b].as_ref()?.0))
    }

    pub fn get_contradiction(&self) -> Option<Vec<ProofStep>> {
        let (a, b) = self.live_pair()?;
        Some(vec![a.clone(), b.clone()])
    }

    // Called when we activate a new true literal.
    // Simplifies the passive set by removing literals that are now known to be true.
    // Checks both directions.
    pub fn simplify(&mut self, activated_id: usize, step: &ProofStep) {
        assert!(step.clause.literals.len() == 1);
        let literal = &step.clause.literals[0];
        self.simplify_one_direction(activated_id, &step, &literal.left, &literal.right, false);
        if !literal.strict_kbo() {
            let (right, left) = literal.normalized_reversed();
            self.simplify_one_direction(activated_id, &step, &right, &left, true);
        }
    }

    // The number of clauses remaining in the passive set.
    pub fn len(&self) -> usize {
        self.queue.len()
    }

    // Iterates over the steps from highest-scoring to lowest-scoring.
    pub fn iter_steps(&self) -> impl Iterator<Item = &ProofStep> {
        self.queue
            .iter()
            .rev()
            .map(|(_, id)| match &self.clauses[*id] {
                Some((step, _)) => step,
                None => panic!("Queue and clauses are out of sync"),
            })
    }

    // Finds the proof steps that are consequences of the given clause.
    // Sorts from best to worst, which is highest to lowest for ProofSteps.
    pub fn find_consequences<'a>(&'a self, id: usize) -> Vec<&'a ProofStep> {
        self.iter_steps()
            .filter(|step| step.depends_on_active(id))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn passive_contradictions_need_two_live_premises() {
        let mut queue = PassiveSet::new();
        queue.push_batch(vec![ProofStep::mock("c0"), ProofStep::mock("not c0")]);
        assert_eq!(queue.get_contradiction().unwrap().len(), 2);
        queue.pop().unwrap();
        assert!(!queue.has_contradiction());
        assert!(queue.get_contradiction().is_none());
        queue.pop().unwrap();
        queue.push_batch(vec![ProofStep::mock("c0"), ProofStep::mock("not c0")]);
        assert!(queue.has_contradiction());
    }

    #[test]
    fn shallow_selection_uses_inference_history() {
        let mut queue = PassiveSet::new();
        let mut deep = ProofStep::mock("c0");
        deep.depth = 3;
        deep.shallow = crate::proof_step::Shallow::Deep;
        let mut fresh = ProofStep::mock("c1");
        fresh.depth = 3;
        queue.push_batch(vec![deep, fresh]);
        assert_eq!(queue.pop_shallow().unwrap().depth, 3);
        assert!(queue.pop_shallow().is_none());
        assert_eq!(queue.len(), 1);
    }

    use super::*;

    #[test]
    fn reprioritizing_preserves_live_steps_and_contradictions() {
        use crate::proof_step::Truthiness;
        for policy in [BacklogPolicy::PreferGoal, BacklogPolicy::PreferSmall] {
            let mut queue = PassiveSet::new();
            let mut goal = ProofStep::mock("c0");
            goal.truthiness = Truthiness::Counterfactual;
            let mut assumption = ProofStep::mock("c1(c2(c3))");
            assumption.truthiness = Truthiness::Hypothetical;
            // Real scores, with a fixed value for both candidates.
            struct Uniform;
            impl Scorer for Uniform {
                fn score(&self, _: &Features) -> Result<f32, Box<dyn std::error::Error>> {
                    Ok(1.0)
                }
            }
            let equal = Score::new(&Uniform, &Features::new(&goal));
            queue.push_with_score(goal, equal);
            queue.push_with_score(assumption, equal);
            let impossible = ProofStep::mock_from_clause(Clause::impossible());
            let priority = Score::new(&Uniform, &Features::new(&impossible));
            queue.push_with_score(impossible, priority);
            queue.reprioritize(policy);
            assert!(queue.pop().unwrap().clause.is_impossible());
            assert_eq!(queue.pop().unwrap().truthiness, Truthiness::Counterfactual);
            assert_eq!(queue.pop().unwrap().truthiness, Truthiness::Hypothetical);
            assert!(queue.is_empty());
        }
    }

    #[test]
    fn sampling_respects_ties_contradictions_and_the_shallow_boundary() {
        // Set the scores explicitly, independently of the production scorer.
        struct Fixed(f32);
        impl Scorer for Fixed {
            fn score(&self, _: &Features) -> Result<f32, Box<dyn std::error::Error>> {
                Ok(self.0)
            }
        }
        let add = |queue: &mut PassiveSet, text: &str, depth, value| {
            let mut step = ProofStep::mock(text);
            step.depth = depth;
            let score = Score::new(&Fixed(value), &Features::new(&step));
            queue.push_with_score(step, score);
        };
        let mut queue = PassiveSet::new();
        assert!(queue.pop_next(true).is_none());
        add(&mut queue, "c0", 0, 1.0);
        add(&mut queue, "c1", 2, 2.0);
        add(&mut queue, "c2", 3, 3.0);
        let mut ordinary = queue.clone();
        assert_eq!(ordinary.pop().unwrap().depth, 0);
        assert!(ordinary.all_shallow);
        let (step, shallow) = queue.pop_scored(true).unwrap();
        assert_eq!(step.depth, 3);
        assert!(!shallow);
        assert!(!queue.all_shallow);
        assert!(!queue.can_pop_shallow());
        let (step, shallow) = queue.pop_scored(false).unwrap();
        assert_eq!(step.depth, 0);
        assert!(shallow);
        assert!(!queue.all_shallow);
        assert_eq!(queue.pop_next(true).unwrap().depth, 2);
        assert!(queue.is_empty());

        let mut tied = PassiveSet::new();
        add(&mut tied, "c0", 1, 0.5);
        add(&mut tied, "c1", 2, 0.5);
        assert_eq!(tied.pop_next(true).unwrap().depth, 1);
        add(&mut tied, "c2", 0, 1.0);
        assert_eq!(tied.pop_next(true).unwrap().depth, 0);
        assert!(tied.all_shallow);
        add(&mut tied, "c3", 3, 2.0);
        let contradiction = ProofStep::mock_from_clause(Clause::impossible());
        let score = Score::new(&Fixed(0.0), &Features::new(&contradiction));
        tied.push_with_score(contradiction, score);
        assert!(tied.pop_next(true).unwrap().clause.is_impossible());
        assert!(tied.all_shallow);
        assert_eq!(tied.pop_next(true).unwrap().depth, 3);
    }

    #[test]
    fn a_reverse_index_hit_records_each_elimination_in_the_original_orientation() {
        let unit = Literal::parse("c4(x0) = c3(x0)");
        let mut step = ProofStep::mock("c4(c1) != c3(c1) or c4(c2) != c3(c2)");
        step.clause.literals[0].flip();
        assert!(make_simplified(&mut step, &unit, 9, 0, true)
            .unwrap()
            .is_impossible());
        let crate::proof_step::Rule::Assumption(info) = step.rule else {
            unreachable!()
        };
        assert_eq!(
            info.original.unwrap().1.into_inner(),
            [
                LiteralTrace::Eliminated {
                    step: 9,
                    flipped: true
                },
                LiteralTrace::Eliminated {
                    step: 9,
                    flipped: false
                },
            ]
        );
    }

    #[test]
    fn one_simplifier_can_remove_oppositely_oriented_occurrences() {
        let unit = Literal::parse("c4(x0) = c3(x0)");
        let mut step = ProofStep::mock("c4(c1) != c3(c1) or c4(c2) != c3(c2)");
        step.clause.literals[1].flip();
        assert!(make_simplified(&mut step, &unit, 7, 0, false)
            .unwrap()
            .is_impossible());
        let crate::proof_step::Rule::Assumption(info) = step.rule else {
            unreachable!()
        };
        assert_eq!(
            info.original.unwrap().1.into_inner(),
            [
                LiteralTrace::Eliminated {
                    step: 7,
                    flipped: false
                },
                LiteralTrace::Eliminated {
                    step: 7,
                    flipped: true
                },
            ]
        );
    }

    #[test]
    fn match_both_sides_with_one_binding() {
        let left = Term::parse("c0(x0)");
        let right = Term::parse("c1(x0)");
        let mut lit = Literal {
            left: Term::parse("c0(c2)"),
            right: Term::parse("c1(c2)"),
            positive: false,
        };
        assert_eq!(match_direction(&left, &right, &lit), Some(false));
        lit.flip();
        assert_eq!(match_direction(&left, &right, &lit), Some(true));
        lit.left = Term::parse("c1(c3)");
        assert_eq!(match_direction(&left, &right, &lit), None);
    }

    #[test]
    fn passive_simplification_composes_the_eliminated_positions() {
        let mut step = ProofStep::mock("c0(c1) or c0(c2) or c3");
        step.trace = Some(
            (0..3)
                .map(|index| LiteralTrace::Output {
                    index,
                    flipped: false,
                })
                .collect(),
        );
        let trace = step
            .clause
            .literals
            .iter()
            .map(|l| {
                if l.left == Term::parse("c3") {
                    LiteralTrace::Output {
                        index: 0,
                        flipped: false,
                    }
                } else {
                    LiteralTrace::Eliminated {
                        step: 5,
                        flipped: false,
                    }
                }
            })
            .collect::<Vec<_>>();
        let mut passive = PassiveSet::new();
        passive.push_batch(vec![step]);
        passive.simplify(5, &ProofStep::mock("not c0(x0)"));
        let result = passive.pop().unwrap();
        assert_eq!(result.clause, Clause::parse("c3"));
        assert_eq!(result.trace, Some(trace));
    }

    #[test]
    fn test_passive_set_simplification() {
        let mut passive_set = PassiveSet::new();
        passive_set.push_batch(vec![ProofStep::mock("c0(c1) or c0(c2)")]);
        // This should match *both* the literals in our existing clause
        passive_set.simplify(3, &ProofStep::mock("not c0(x0)"));
        let step = passive_set.pop().unwrap();
        assert_eq!(step.clause.to_string(), "<empty>");
        let crate::proof_step::Rule::Assumption(info) = step.rule else {
            unreachable!()
        };
        // Each match needs its own substitution when reconstructing the proof.
        assert_eq!(
            info.original.unwrap().1.into_inner(),
            vec![
                LiteralTrace::Eliminated {
                    step: 3,
                    flipped: false
                };
                2
            ]
        );
    }
}

impl PassiveSet {
    /// A bad declaration in the final step must not publish the valid prefix either.
    pub fn push_batch_in(
        &mut self,
        steps: Vec<ProofStep>,
        kernel: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<(), &'static str> {
        for step in &steps {
            step.validate_conclusion(kernel)?;
        }
        self.push_batch(steps);
        Ok(())
    }
}
#[test]
fn reject_a_partial_batch_before_scoring() {
    let mut set = PassiveSet::new();
    let k = crate::kernel::kernel_context::KernelContext::new();
    let steps = vec![ProofStep::mock("x0 = x1"), ProofStep::mock("g1 = g2")];
    assert!(set.push_batch_in(steps, &k).is_err());
    assert_eq!(set.len(), 0);
}

#[test]
fn cancellation_hint_only_matches_a_newly_exposed_pair() {
    let prefers = |s| PassiveSet::exposes_pair(&Term::parse(s));
    assert!(prefers("c1(c1(c2, c3(c2)), c4)"));
    assert!(prefers("c1(c1(c3(c2), c2), c4)"));
    assert!(!prefers("c1(c1(c2, c3(c5)), c4)"));
    assert!(!prefers("c1(c1(c2, c3), c4)"));
    assert!(!prefers("c1(c5(c2, c3(c2)), c4)"));
    assert!(!prefers("c1(c1(c2))"));
    assert!(!prefers("c1"));
}

#[test]
fn reversed_matches_keep_the_original_variable_numbers() {
    let unit = Literal::parse("c4(x0,x1) = c3(x1,x0)");
    let mut target = Literal::parse("c4(c1,c2) = c3(c2,c1)");
    target.flip();
    let map = VariableMap::for_literal(&unit, &target, true).unwrap();
    assert_eq!(map.get_mapping(0), Some(&Term::parse("c1")));
    assert_eq!(map.get_mapping(1), Some(&Term::parse("c2")));
    let different = Literal::parse("c4(c1,c2) = c3(c1,c2)");
    assert!(VariableMap::match_equation(&unit, &different).is_none());
}
