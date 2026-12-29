// Modified for Venticorn.
use std::cmp::Ordering;
use std::fmt;

use crate::atom::Atom;
use crate::clause::{Clause, ClauseTrace, LiteralTrace};
use crate::proposition::{MonomorphicProposition, Proposition};
use crate::source::{Source, SourceType};
use crate::term::Term;

// The different sorts of proof steps.
#[derive(Debug, Eq, PartialEq, Hash, Clone, Copy)]
pub enum ProofStepId {
    // A proof step that was activated and exists in the active set.
    Active(usize),

    // A proof step that was never activated, but was used to find a contradiction.
    Passive(u32),

    // The final step of a proof.
    // No active id because it never gets inserted into the active set.
    Final,
}

impl ProofStepId {
    pub fn active_id(&self) -> Option<usize> {
        match self {
            ProofStepId::Active(id) => Some(*id),
            _ => None,
        }
    }
}

// The "truthiness" categorizes the different types of true statements, relative to a proof.
#[derive(Debug, Eq, PartialEq, Copy, Clone)]
pub enum Truthiness {
    // A "factual" truth is true globally, regardless of this particular proof.
    Factual,

    // A "hypothetical" truth is something that we are assuming true in the context of this proof.
    // For example, we might assume that a and b are nonzero, and then prove that a * b != 0.
    Hypothetical,

    // When we want to prove a goal G, we tell the prover that !G is true, and search
    // for contradictions.
    // A "counterfactual" truth is this negated goal, or something derived from it, that we expect
    // to lead to a contradiction.
    Counterfactual,
}

impl Truthiness {
    // When combining truthinesses, the result is the "most untruthy" of the two.
    pub fn combine(&self, other: Truthiness) -> Truthiness {
        match (self, other) {
            (Truthiness::Counterfactual, _) => Truthiness::Counterfactual,
            (_, Truthiness::Counterfactual) => Truthiness::Counterfactual,
            (Truthiness::Hypothetical, _) => Truthiness::Hypothetical,
            (_, Truthiness::Hypothetical) => Truthiness::Hypothetical,
            (Truthiness::Factual, Truthiness::Factual) => Truthiness::Factual,
        }
    }
}

// Information about a resolution inference.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolutionInfo {
    // Which clauses were used as the sources.
    // The short clause supplies the resolved pivot; any remaining literal also occurs
    // unchanged in the long clause.
    pub short_id: usize,

    // The long clause will usually have more than one literal. It can have just one literal
    // if we're finding a contradiction.
    pub long_id: usize,
}

// A specialization is justified by the pattern; inspiration only guides search.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecializationInfo {
    pub pattern_id: usize,
    pub inspiration_id: Option<usize>,
    /// Concrete rewrite bindings, checked against the pattern again at replay.
    pub(crate) bindings: Option<Box<crate::variable_map::VariableMap>>,
}

// Information about a rewrite inference.
// Rewrites have two parts, the "pattern" that determines what gets rewritten into what,
// and the "target" which contains the subterm that gets rewritten.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteInfo {
    // Which clauses were used as the sources.
    pub pattern_id: usize,
    pub target_id: usize,
    pub target_left: bool,
    pub path: Box<[crate::term::PathStep]>,
    // Rebuild the literal even if it disappeared during simplification.
    // The rest of the ground target is already available via target_id.
    pub replacement: Box<Term>,
    /// True for a left-to-right use of the pattern equality.
    pub forwards: bool,
}

// Always a contradiction, found by rewriting one side of an inequality into the other.
#[derive(Debug, PartialEq, Eq, Clone)]
pub struct MultipleRewriteInfo {
    pub inequality_id: usize,
    pub active_ids: Vec<usize>,
    pub passive_ids: Vec<u32>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssumptionInfo {
    pub source: Source,

    // If this assumption is the definition of a particular atom, this is the atom.
    pub defined_atom: Option<Atom>,

    // Allocated only if a unit simplifies this assumption before activation.
    pub(crate) original: Option<Box<(Clause, ClauseTrace)>>,
}

/// A single active premise, independent of any later simplification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DirectInfo {
    pub id: usize,
    pub detail: Option<DirectDetail>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DirectDetail {
    Boolean {
        literal: usize,
        left_positive: bool,
    },
    Function {
        literal: usize,
        argument: usize,
    },
    Resolution {
        pivot: usize,
    },
    Factoring {
        second: usize,
        first_forwards: bool,
        second_forwards: bool,
    },
}

impl From<usize> for DirectInfo {
    fn from(id: usize) -> Self {
        Self { id, detail: None }
    }
}

// The rules that can generate new clauses, along with the clause ids used to generate.
#[derive(Debug, PartialEq, Eq, Clone)]
pub enum Rule {
    Assumption(AssumptionInfo),

    // Rules based on multiple source clauses
    Resolution(ResolutionInfo),
    Rewrite(RewriteInfo),

    // Rules with only one source clause
    EqualityFactoring(DirectInfo),
    EqualityResolution(DirectInfo),
    Injectivity(DirectInfo),
    BooleanReduction(DirectInfo),
    Extensionality(DirectInfo),
    Specialization(SpecializationInfo),

    // A contradiction found by repeatedly rewriting identical terms.
    MultipleRewrite(MultipleRewriteInfo),

    // A contradiction between a number of passive clauses.
    PassiveContradiction(u32),
}

impl Rule {
    /// The input whose literal positions a trace follows.
    pub(crate) fn trace_source(&self) -> Option<usize> {
        match self {
            Rule::Resolution(info) => Some(info.long_id),
            Rule::Specialization(info) => Some(info.pattern_id),
            Rule::Rewrite(info) => Some(info.target_id),
            Rule::Extensionality(info)
            | Rule::BooleanReduction(info)
            | Rule::Injectivity(info)
            | Rule::EqualityResolution(info)
            | Rule::EqualityFactoring(info) => Some(info.id),
            _ => None,
        }
    }

    // The ids of the clauses that this rule directly depends on.
    pub fn premises(&self) -> Vec<ProofStepId> {
        match self {
            Rule::Assumption(_) => vec![],
            Rule::Resolution(info) => vec![
                ProofStepId::Active(info.short_id),
                ProofStepId::Active(info.long_id),
            ],
            Rule::Rewrite(info) => vec![
                ProofStepId::Active(info.pattern_id),
                ProofStepId::Active(info.target_id),
            ],
            Rule::EqualityFactoring(rewritten)
            | Rule::EqualityResolution(rewritten)
            | Rule::Extensionality(rewritten)
            | Rule::BooleanReduction(rewritten)
            | Rule::Injectivity(rewritten) => vec![ProofStepId::Active(rewritten.id)],
            Rule::Specialization(info) => vec![ProofStepId::Active(info.pattern_id)],
            Rule::MultipleRewrite(multi_rewrite_info) => {
                let mut answer = vec![ProofStepId::Active(multi_rewrite_info.inequality_id)];
                for id in &multi_rewrite_info.active_ids {
                    answer.push(ProofStepId::Active(*id));
                }
                for id in &multi_rewrite_info.passive_ids {
                    answer.push(ProofStepId::Passive(*id));
                }
                answer
            }
            Rule::PassiveContradiction(n) => (0..*n).map(|id| ProofStepId::Passive(id)).collect(),
        }
    }

    // Human-readable.
    pub fn name(&self) -> &str {
        match self {
            Rule::Assumption(_) => "Assumption",
            Rule::Resolution(_) => "Resolution",
            Rule::Rewrite(_) => "Rewrite",
            Rule::EqualityFactoring(_) => "Equality Factoring",
            Rule::EqualityResolution(_) => "Equality Resolution",
            Rule::Extensionality(_) => "Extensionality",
            Rule::Injectivity(_) => "Injectivity",
            Rule::BooleanReduction(_) => "Boolean Reduction",
            Rule::Specialization(_) => "Specialization",
            Rule::MultipleRewrite(..) => "Multiple Rewrite",
            Rule::PassiveContradiction(..) => "Passive Contradiction",
        }
    }

    pub fn is_rewrite(&self) -> bool {
        matches!(self, Rule::Rewrite(_))
    }

    pub fn is_assumption(&self) -> bool {
        matches!(self, Rule::Assumption(_))
    }

    pub fn is_negated_goal(&self) -> bool {
        match self {
            Rule::Assumption(info) => matches!(info.source.source_type, SourceType::NegatedGoal),
            _ => false,
        }
    }
}

// Shallow search admits one opening inference and reductions that reuse it.
// The origin distinguishes parallel reductions from two independent openings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Shallow {
    Fresh,
    Resolution(usize, usize),
    Rewrite(usize, usize),
    Deep,
}

impl Shallow {
    fn combine(self, other: Self) -> Self {
        match (self, other) {
            (Self::Fresh, x) | (x, Self::Fresh) => x,
            (a, b) if a == b => a,
            _ => Self::Deep,
        }
    }
}

// A proof is made up of ProofSteps.
// Each ProofStep contains an output clause, plus a bunch of information we track about it.
#[derive(Debug, Eq, PartialEq, Clone)]
pub struct ProofStep {
    pub(crate) shallow: Shallow,
    // The proof step is primarily defined by a clause that it proves.
    // Semantically, this clause is implied by the input clauses (activated and existing).
    pub clause: Clause,

    // Whether this clause is the normal sort of true, or just something we're hypothesizing for
    // the sake of the proof.
    pub truthiness: Truthiness,

    // How this clause was generated.
    pub rule: Rule,

    // Clauses that we used for additional simplification.
    pub simplification_rules: Vec<usize>,

    // The number of proof steps that this proof step depends on.
    // The size includes this proof step itself, but does not count assumptions and definitions.
    // Boolean reduction just selects a clause of the same proposition and
    // carries the size of its premise. Assumptions and definitions start at zero.
    // This does not deduplicate among different branches, so it may be an overestimate.
    pub proof_size: u32,

    // Not every proof step counts toward depth.
    // When we use a new long clause to resolve against, that counts toward depth, because
    // it roughly corresponds to "using a theorem".
    // When we use a rewrite backwards, increasing KBO, that also counts toward depth.
    pub depth: u32,

    // A printable proof step is one that we are willing to turn into a line of code in a proof.
    // Unprintable proof steps are things like halfway resolved theorems, or expressions
    // that use anonymous skolem variables.
    pub printable: bool,
    /// Source literal positions for inferences that record them.
    pub trace: Option<Vec<LiteralTrace>>,
}

impl fmt::Display for ProofStep {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{} ; rule = {:?}", self.clause, self.rule)
    }
}

impl ProofStep {
    pub fn is_shallow(&self) -> bool {
        self.shallow != Shallow::Deep || self.finishes_proof()
    }

    pub(crate) fn restrict_variable_pivot(
        &mut self,
        parent: &Clause,
        pivot: &crate::literal::Literal,
    ) {
        if parent.len() > 2 && pivot.left.is_variable() && pivot.right.is_variable() {
            self.shallow = Shallow::Deep;
        }
    }

    fn opening_root(&self, id: usize) -> usize {
        match self.rule {
            Rule::Resolution(_) | Rule::Rewrite(_) => id,
            _ => self.rule.trace_source().unwrap_or(id),
        }
    }

    fn resolution_status(
        long_id: usize,
        long: &Self,
        short_id: usize,
        short: &Self,
        clause: &Clause,
    ) -> Shallow {
        use Shallow::*;
        let long_goal = long.truthiness == Truthiness::Counterfactual;
        let short_goal = short.truthiness == Truthiness::Counterfactual;
        match (long.shallow, short.shallow) {
            (Fresh, Fresh) if long_goal => Fresh,
            (Fresh, Fresh) if short_goal => {
                Resolution(long.opening_root(long_id), short.opening_root(short_id))
            }
            (Fresh, spent)
                if !long_goal && short_goal && clause.atom_count() < long.clause.atom_count() =>
            {
                spent
            }
            (spent, Fresh)
                if long_goal
                    && !short_goal
                    && clause.literals.len() < long.clause.literals.len() =>
            {
                spent
            }
            _ => Deep,
        }
    }

    fn rewrite_status(
        pattern_id: usize,
        pattern: &Self,
        target_id: usize,
        target: &Self,
        simplifying: bool,
    ) -> Shallow {
        use Shallow::*;
        if pattern.shallow != Fresh || target.shallow != Fresh {
            return Deep;
        }
        // Reserve shallow rewrites for opening a definition in the
        // counterfactual. Expanding an arbitrary hypothesis can branch
        // without bringing the refutation closer to the goal.
        if target.truthiness != Truthiness::Counterfactual
            || pattern.truthiness == Truthiness::Counterfactual
            || !matches!(&pattern.rule, Rule::Assumption(info) if matches!(info.source.source_type,
                SourceType::TypeDefinition(..) | SourceType::ConstantDefinition(..)))
        {
            return Deep;
        }
        if !simplifying && target.rule.is_negated_goal() {
            return Fresh;
        }
        Rewrite(
            pattern.opening_root(pattern_id),
            target.opening_root(target_id),
        )
    }

    /// Recover the premise before simplification. A reduced output alone
    /// cannot justify treating that output as an original assumption.
    pub(crate) fn initial_assumption(&self) -> Option<&Clause> {
        let Rule::Assumption(info) = &self.rule else {
            return None;
        };
        match &info.original {
            Some(original) => Some(&original.0),
            None if self.simplification_rules.is_empty() => Some(&self.clause),
            None => None,
        }
    }

    /// Capture an assumption only on its first reduction. An unchanged
    /// premise already has its original clause and an implicit identity map.
    pub(crate) fn trace_assumption(&mut self) {
        if self.trace.is_some() {
            return;
        }
        if let Rule::Assumption(info) = &mut self.rule {
            info.original.get_or_insert_with(|| {
                let positions = ClauseTrace::identity(self.clause.len());
                Box::new((self.clause.clone(), positions))
            });
        }
    }

    /// Compose reductions against the first statement, including
    /// reductions split across the active and passive sets.
    pub(crate) fn reduce_literals(
        &mut self,
        output: Vec<crate::literal::Literal>,
        changes: &[LiteralTrace],
    ) -> (Clause, Option<Vec<LiteralTrace>>) {
        if let Rule::Assumption(info) = &mut self.rule {
            if let Some(original) = &mut info.original {
                original.1.advance(changes);
                return (Clause::apply_trace(output, &mut original.1), None);
            }
        }
        Clause::new_composing_traces(output, self.trace.take(), changes)
    }

    /// Iterate the recorded positions without allocating on an untraced step.
    pub fn literal_trace(&self) -> &[LiteralTrace] {
        self.trace.as_deref().unwrap_or_default()
    }

    /// Build an assumption from a checked fixed proposition, preserving its contextual role.
    pub fn assumption_from_monomorphic(
        proposition: &MonomorphicProposition,
        clause: Clause,
        defined_atom: Option<Atom>,
    ) -> Self {
        Self::assumption_from_proposition(proposition.proposition(), clause, defined_atom)
    }

    // Build an assumption from the proposition's effective role and exact source.
    pub fn assumption_from_proposition(
        proposition: &Proposition,
        clause: Clause,
        defined_atom: Option<Atom>,
    ) -> Self {
        Self::assumption(
            clause,
            proposition.truthiness(),
            &proposition.source,
            defined_atom,
        )
    }

    // Construct a new assumption ProofStep that is not dependent on any other steps.
    // Assumptions are always depth zero, but eventually we may have to revisit that.
    pub fn assumption(
        clause: Clause,
        truthiness: Truthiness,
        source: &Source,
        defined_atom: Option<Atom>,
    ) -> ProofStep {
        let source = source.clone();
        let rule = Rule::Assumption(AssumptionInfo {
            original: None,
            source,
            defined_atom,
        });
        ProofStep {
            shallow: Shallow::Fresh,
            clause,
            truthiness,
            rule,
            simplification_rules: vec![],
            proof_size: 0,
            depth: 0,
            printable: false,
            trace: None,
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_assumption(
        clause: Clause,
        truthiness: Truthiness,
        source: &Source,
        defined_atom: Option<Atom>,
    ) -> ProofStep {
        Self::assumption(clause, truthiness, source, defined_atom)
    }

    // Construct a new ProofStep that is a direct implication of a single activated step,
    // not requiring any other clauses.
    pub fn direct(activated_step: &ProofStep, rule: Rule, clause: Clause) -> ProofStep {
        // Direct implication does not add to depth.
        let depth = activated_step.depth;
        let proof_size =
            activated_step.proof_size + u32::from(!matches!(rule, Rule::BooleanReduction(_)));
        let printable = clause.is_printable();
        ProofStep {
            shallow: activated_step.shallow,
            clause,
            truthiness: activated_step.truthiness,
            rule,
            simplification_rules: vec![],
            proof_size,
            depth,
            printable,
            trace: None,
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_direct(activated_step: &ProofStep, rule: Rule, clause: Clause) -> ProofStep {
        Self::direct(activated_step, rule, clause)
    }

    // Construct a ProofStep that is a specialization of a general pattern.
    pub fn specialization(
        pattern_id: usize,
        pattern_step: &ProofStep,
        clause: Clause,
    ) -> ProofStep {
        Self::specialization_with_inspiration(pattern_id, None, pattern_step, clause)
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_specialization(
        pattern_id: usize,
        pattern_step: &ProofStep,
        clause: Clause,
    ) -> ProofStep {
        Self::specialization(pattern_id, pattern_step, clause)
    }

    pub fn specialization_with_inspiration(
        pattern_id: usize,
        inspiration_id: Option<usize>,
        pattern_step: &ProofStep,
        clause: Clause,
    ) -> ProofStep {
        ProofStep {
            shallow: pattern_step.shallow,
            clause,
            truthiness: pattern_step.truthiness,
            rule: Rule::Specialization(SpecializationInfo {
                pattern_id,
                inspiration_id,
                bindings: None,
            }),
            simplification_rules: vec![],
            proof_size: pattern_step.proof_size + 1,
            depth: pattern_step.depth,
            printable: true,
            trace: None,
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_specialization_with_inspiration(
        pattern_id: usize,
        inspiration_id: Option<usize>,
        pattern_step: &ProofStep,
        clause: Clause,
    ) -> ProofStep {
        Self::specialization_with_inspiration(pattern_id, inspiration_id, pattern_step, clause)
    }

    // Construct a new ProofStep via resolution.
    pub fn resolution(
        long_id: usize,
        long_step: &ProofStep,
        short_id: usize,
        short_step: &ProofStep,
        clause: Clause,
    ) -> ProofStep {
        let rule = Rule::Resolution(ResolutionInfo { short_id, long_id });

        let truthiness = short_step.truthiness.combine(long_step.truthiness);
        let proof_size = short_step.proof_size + long_step.proof_size + 1;

        let depth = if long_step.depth <= short_step.depth {
            if long_step.clause.contains(&clause) {
                // This is just a simplification
                short_step.depth
            } else {
                // This resolution is a new "theorem" that we are using.
                // So we need to add one to depth.
                short_step.depth + 1
            }
        } else {
            // This resolution is essentially continuing to resolve a theorem
            // statement that we have already fetched.
            long_step.depth
        };

        let printable = clause.is_printable();

        ProofStep {
            shallow: Self::resolution_status(long_id, long_step, short_id, short_step, &clause),
            clause,
            truthiness,
            rule,
            simplification_rules: vec![],
            proof_size,
            depth,
            printable,
            trace: None,
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_resolution(
        long_id: usize,
        long_step: &ProofStep,
        short_id: usize,
        short_step: &ProofStep,
        clause: Clause,
    ) -> ProofStep {
        Self::resolution(long_id, long_step, short_id, short_step, clause)
    }

    // Create a replacement for this clause that has extra simplification rules.
    // The long step doesn't have an id because it isn't activated.
    pub fn simplified(
        long_step: ProofStep,
        short_steps: &[(usize, &ProofStep)],
        clause: Clause,
    ) -> ProofStep {
        let mut truthiness = long_step.truthiness;
        let mut simplification_rules = long_step.simplification_rules;
        let mut proof_size = long_step.proof_size;
        let mut depth = long_step.depth;
        let mut shallow = long_step.shallow;
        for (short_id, short_step) in short_steps {
            shallow = shallow.combine(short_step.shallow);
            truthiness = truthiness.combine(short_step.truthiness);
            simplification_rules.push(*short_id);
            proof_size += short_step.proof_size;
            depth = u32::max(depth, short_step.depth);
        }

        let printable = clause.is_printable();

        ProofStep {
            shallow,
            clause,
            truthiness,
            rule: long_step.rule,
            simplification_rules,
            proof_size,
            depth,
            printable,
            trace: None,
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_simplified(
        long_step: ProofStep,
        short_steps: &[(usize, &ProofStep)],
        clause: Clause,
    ) -> ProofStep {
        Self::simplified(long_step, short_steps, clause)
    }

    // Construct a new ProofStep via rewriting.
    // A ground unit is the target. The equality and its replacement can still have variables.
    pub fn rewrite(
        pattern_id: usize,
        pattern_step: &ProofStep,
        target_id: usize,
        target_step: &ProofStep,
        target_left: bool,
        path: &[crate::term::PathStep],
        new_subterm: &Term,
    ) -> ProofStep {
        // Older callers do not supply the orientation. Search already knows it.
        let target = &target_step.clause.literals[0];
        let side = if target_left {
            &target.left
        } else {
            &target.right
        };
        let view = side.application().at_path(path).expect("rewrite position");
        let owned;
        let source = if let Some(t) = view.whole() {
            t
        } else {
            owned = view.to_term_with_result(new_subterm.get_term_type());
            &owned
        };
        let pattern = &pattern_step.clause.literals[0];
        let mut bindings = crate::variable_map::VariableMap::new();
        let forwards = bindings.match_terms(&pattern.left, source)
            && bindings.match_terms(&pattern.right, new_subterm);
        Self::directed_rewrite(
            pattern_id,
            pattern_step,
            target_id,
            target_step,
            target_left,
            path,
            forwards,
            new_subterm,
        )
    }

    pub(crate) fn directed_rewrite(
        pattern_id: usize,
        pattern_step: &ProofStep,
        target_id: usize,
        target_step: &ProofStep,
        target_left: bool,
        path: &[crate::term::PathStep],
        forwards: bool,
        new_subterm: &Term,
    ) -> ProofStep {
        assert_eq!(target_step.clause.literals.len(), 1);
        let target_literal = &target_step.clause.literals[0];
        let (new_literal, _) =
            target_literal.replace_at_path(target_left, path, new_subterm.clone());
        let simplifying = new_literal.extended_kbo_cmp(&target_literal) == Ordering::Less;
        let (clause, trace) = Clause::from_traced_literal(new_literal, false);

        let truthiness = pattern_step.truthiness.combine(target_step.truthiness);

        let rule = Rule::Rewrite(RewriteInfo {
            pattern_id,
            target_id,
            target_left,
            path: path.into(),
            replacement: Box::new(new_subterm.clone()),
            forwards,
        });

        let proof_size = pattern_step.proof_size + target_step.proof_size + 1;

        let dependency_depth = std::cmp::max(pattern_step.depth, target_step.depth);
        let depth = if simplifying {
            dependency_depth
        } else {
            dependency_depth + 1
        };

        let printable = clause.is_printable();

        ProofStep {
            shallow: Self::rewrite_status(
                pattern_id,
                pattern_step,
                target_id,
                target_step,
                simplifying,
            ),
            clause,
            truthiness,
            rule,
            simplification_rules: vec![],
            proof_size,
            depth,
            printable,
            trace: Some(trace),
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_rewrite(
        pattern_id: usize,
        pattern_step: &ProofStep,
        target_id: usize,
        target_step: &ProofStep,
        target_left: bool,
        path: &[crate::term::PathStep],
        new_subterm: &Term,
    ) -> ProofStep {
        Self::rewrite(
            pattern_id,
            pattern_step,
            target_id,
            target_step,
            target_left,
            path,
            new_subterm,
        )
    }

    // A proof step for finding a contradiction via a series of rewrites.
    pub fn multiple_rewrite(
        inequality_id: usize,
        active_ids: Vec<usize>,
        passive_ids: Vec<u32>,
        truthiness: Truthiness,
        depth: u32,
    ) -> ProofStep {
        let rule = Rule::MultipleRewrite(MultipleRewriteInfo {
            inequality_id,
            active_ids,
            passive_ids,
        });

        // proof size is wrong but we don't use it for a contradiction.
        ProofStep {
            shallow: Shallow::Fresh,
            clause: Clause::impossible(),
            truthiness,
            rule,
            simplification_rules: vec![],
            proof_size: 0,
            depth,
            printable: true,
            trace: None,
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_multiple_rewrite(
        inequality_id: usize,
        active_ids: Vec<usize>,
        passive_ids: Vec<u32>,
        truthiness: Truthiness,
        depth: u32,
    ) -> ProofStep {
        Self::multiple_rewrite(inequality_id, active_ids, passive_ids, truthiness, depth)
    }

    // Assumes the provided steps are indexed by passive id, and that we use all of them.
    pub fn passive_contradiction(passive_steps: &[ProofStep]) -> ProofStep {
        let rule = Rule::PassiveContradiction(passive_steps.len() as u32);
        let mut truthiness = Truthiness::Factual;
        let mut depth = 0;
        let mut proof_size = 0;
        for step in passive_steps {
            truthiness = truthiness.combine(step.truthiness);
            depth = std::cmp::max(depth, step.depth);
            proof_size += step.proof_size;
        }

        ProofStep {
            shallow: Shallow::Fresh,
            clause: Clause::impossible(),
            truthiness,
            rule,
            simplification_rules: vec![],
            proof_size,
            depth,
            printable: true,
            trace: None,
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_passive_contradiction(passive_steps: &[ProofStep]) -> ProofStep {
        Self::passive_contradiction(passive_steps)
    }

    // Construct a ProofStep with fake heuristic data for testing
    pub fn mock(s: &str) -> ProofStep {
        Self::mock_from_clause(Clause::parse(s))
    }

    pub fn mock_from_clause(mut clause: Clause) -> Self {
        clause.normalize();
        let truthiness = Truthiness::Factual;
        let rule = Rule::Assumption(AssumptionInfo {
            original: None,
            source: Source::mock(),
            defined_atom: None,
        });
        ProofStep {
            shallow: Shallow::Fresh,
            clause,
            truthiness,
            rule,
            simplification_rules: vec![],
            proof_size: 0,
            depth: 0,
            printable: true,
            trace: None,
        }
    }

    // The ids of the other clauses that this clause depends on.
    pub fn dependencies(&self) -> Vec<ProofStepId> {
        let mut answer = self.rule.premises();
        answer.extend(
            self.simplification_rules
                .iter()
                .copied()
                .map(ProofStepId::Active),
        );
        answer
    }

    pub fn active_dependencies(&self) -> Vec<usize> {
        self.active_dependencies_with_inspiration(false)
    }

    /// Select the dependency policy for proof extraction or search advice.
    /// Inspiration is advice, never an additional mathematical premise.
    pub fn active_dependencies_with_inspiration(&self, include_inspiration: bool) -> Vec<usize> {
        // Keep simplifiers in deduction order. A repeated unit may discharge
        // several literals, while inspiration never justifies a conclusion.
        let mut dependencies: Vec<_> = self
            .rule
            .premises()
            .iter()
            .filter_map(ProofStepId::active_id)
            .chain(self.simplification_rules.iter().copied())
            .collect();
        if include_inspiration {
            if let Rule::Specialization(info) = &self.rule {
                dependencies.extend(info.inspiration_id);
            }
        }
        dependencies
    }

    pub fn depends_on_active(&self, id: usize) -> bool {
        self.simplification_rules.contains(&id)
            || self.rule.premises().contains(&ProofStepId::Active(id))
    }

    // Whether this is the last step of the proof
    pub fn finishes_proof(&self) -> bool {
        self.clause.is_impossible()
    }

    pub fn automatic_reject(&self) -> bool {
        // Cut off degenerate chains before they exhaust the prover stack.
        // Independently limit deductions made solely from library facts.
        self.depth >= 30 || (self.truthiness == Truthiness::Factual && self.proof_size > 2)
    }
}

impl ProofStep {
    pub fn validate_conclusion(
        &self,
        kernel: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<(), &'static str> {
        self.clause
            .validate_in(&self.clause.get_local_context()?, kernel)
    }
}

#[test]
fn a_rewrite_keeps_pattern_only_binders_after_reversing() {
    use crate::{
        acorn_type::AcornType,
        kernel::{kernel_context::KernelContext, local_context::LocalContext},
        term::BOOL,
    };
    let f = AcornType::new_functional(vec![AcornType::Bool; 2], AcornType::Bool);
    let (k, _) = KernelContext::test_constants(&[f, AcornType::Bool, AcornType::Bool], true);
    let local = LocalContext::new(vec![BOOL; 2]);
    let parse = |s| Clause::parse_with_context(s, &local, &k).unwrap();
    let pattern = ProofStep::mock_from_clause(parse("c0(x0, x1) = x1"));
    let target = ProofStep::mock_from_clause(parse("c1 != c2"));
    let left =
        target.clause.literals[0].left == Term::parse_with_context("c1", &local, &k).unwrap();
    let new = Term::parse_with_context("c0(x1, c1)", &local, &k).unwrap();
    let step = ProofStep::directed_rewrite(0, &pattern, 1, &target, left, &[], false, &new);
    step.validate_conclusion(&k).unwrap();
    assert_eq!(step.clause.get_local_context().unwrap().types(), vec![BOOL]);
    assert_eq!(step.clause, parse("c0(x0, c1) != c2"));
    let Rule::Rewrite(info) = step.rule else {
        panic!("missing rewrite")
    };
    assert_eq!(*info.replacement, new);
}

#[test]
fn backward_projection_reconstructs_the_conclusion_scope() {
    use crate::{
        acorn_type::AcornType,
        kernel::{kernel_context::KernelContext, local_context::LocalContext},
        term::BOOL,
    };
    let input = AcornType::new_functional(vec![AcornType::Bool], AcornType::Bool);
    let fun = AcornType::new_functional(vec![input.clone(), AcornType::Bool], AcornType::Bool);
    let (mut k, _) = KernelContext::test_constants(&[fun, AcornType::Bool, AcornType::Bool], true);
    let arg = k.add_type(&input);
    let local = LocalContext::new(vec![arg, BOOL]);
    let ground = LocalContext::empty();
    let pattern = ProofStep::mock_from_clause(
        Clause::parse_with_context("c0(x0, x1) = x1", &local, &k).unwrap(),
    );
    let target =
        ProofStep::mock_from_clause(Clause::parse_with_context("c1 != c2", &ground, &k).unwrap());
    let left =
        target.clause.literals[0].left == Term::parse_with_context("c1", &ground, &k).unwrap();
    let mut tree = crate::rewrite_tree::RewriteTree::new();
    tree.insert_literal(0, &pattern.clause.literals[0]);
    let result = tree.get_rewrites(&Term::parse_with_context("c1", &ground, &k).unwrap(), 0);
    let step =
        ProofStep::directed_rewrite(0, &pattern, 1, &target, left, &[], false, &result[0].term);
    step.validate_conclusion(&k).unwrap();
    assert_eq!(step.clause.get_local_context().unwrap().types(), [arg]);
    let Rule::Rewrite(trace) = step.rule else {
        panic!("missing rewrite")
    };
    assert_eq!(*trace.replacement, result[0].term);
}

#[test]
fn repeated_simplifications_keep_their_premises_separate_from_advice() {
    let pattern = ProofStep::mock("c0(x0) = x0");
    let unit = ProofStep::mock("c1 = c2");
    let step = ProofStep::specialization_with_inspiration(
        2,
        Some(8),
        &pattern,
        Clause::parse("c0(c1) = c1"),
    );
    let reduced = ProofStep::simplified(
        step,
        &[(6, &unit), (6, &unit)],
        Clause::parse("c0(c1) = c2"),
    );
    assert_eq!(reduced.active_dependencies(), vec![2, 6, 6]);
    assert_eq!(
        reduced.active_dependencies_with_inspiration(true),
        vec![2, 6, 6, 8]
    );
    assert!(reduced.depends_on_active(6));
    assert!(!reduced.depends_on_active(8));
}

#[test]
fn mock_steps_handle_raw_repeated_literals() {
    let raw = Clause {
        literals: vec![crate::literal::Literal::parse("c1(x4)"); 2],
    };
    assert!(!raw.is_normalized());
    let step = ProofStep::mock_from_clause(raw);
    assert!(step.clause.is_normalized());
    assert_eq!(step.clause, Clause::parse("c1(x0)"));
}

#[test]
fn shallow_reductions_share_only_the_same_opening() {
    let mut goal = ProofStep::mock("c0");
    goal.truthiness = Truthiness::Counterfactual;
    let fact = ProofStep::mock("c1");
    let a = ProofStep::resolution_status(1, &fact, 2, &goal, &goal.clause);
    assert_eq!(a, Shallow::Resolution(1, 2));
    assert_eq!(a.combine(a), a);
    assert_eq!(a.combine(Shallow::Fresh), a);
    assert_eq!(a.combine(Shallow::Resolution(1, 3)), Shallow::Deep);
    assert_eq!(
        ProofStep::rewrite_status(1, &fact, 2, &goal, false),
        Shallow::Deep
    );
    let mut fact = fact;
    if let Rule::Assumption(info) = &mut fact.rule {
        info.source.source_type = SourceType::TypeDefinition("T".into(), "member".into());
    }
    let b = ProofStep::rewrite_status(1, &fact, 2, &goal, false);
    assert_eq!(b, Shallow::Rewrite(1, 2));
    assert_eq!(a.combine(b), Shallow::Deep);
    goal.shallow = b;
    assert_eq!(
        ProofStep::rewrite_status(1, &fact, 2, &goal, true),
        Shallow::Deep
    );
}

#[test]
fn expanding_a_hypothesis_is_deep_even_for_a_definition() {
    let mut pattern = ProofStep::mock("c0");
    pattern.truthiness = Truthiness::Factual;
    let mut hypothesis = ProofStep::mock("c1");
    hypothesis.truthiness = Truthiness::Hypothetical;
    let opening = ProofStep::rewrite_status(1, &pattern, 2, &hypothesis, false);
    assert_eq!(opening, Shallow::Deep);
    if let Rule::Assumption(info) = &mut pattern.rule {
        info.source.source_type = SourceType::TypeDefinition("T".into(), "member".into());
    }
    assert_eq!(
        ProofStep::rewrite_status(1, &pattern, 2, &hypothesis, false),
        Shallow::Deep
    );
}

#[test]
fn reducing_a_premise_respects_the_rewrite_policy() {
    let fact = ProofStep::mock("c0");
    let mut target = ProofStep::mock("c1");
    target.truthiness = Truthiness::Hypothetical;
    let status = ProofStep::rewrite_status(1, &fact, 2, &target, true);
    assert_eq!(status, Shallow::Deep);
}

#[test]
fn direct_definition_expansion_keeps_the_goal_opening() {
    let mut pattern = ProofStep::mock("c0");
    let mut target = ProofStep::mock("c1");
    target.truthiness = Truthiness::Counterfactual;
    if let Rule::Assumption(info) = &mut pattern.rule {
        info.source.source_type = SourceType::TypeDefinition("T".into(), "x".into());
    }
    if let Rule::Assumption(info) = &mut target.rule {
        info.source.source_type = SourceType::NegatedGoal;
    }
    assert_eq!(
        ProofStep::rewrite_status(1, &pattern, 2, &target, false),
        Shallow::Fresh
    );
    assert_eq!(
        ProofStep::rewrite_status(1, &pattern, 2, &target, true),
        Shallow::Rewrite(1, 2)
    );
}

#[test]
fn only_a_variable_pair_in_a_long_disjunction_requires_deep_resolution() {
    let mut result = ProofStep::mock("c0");
    let pivot = crate::literal::Literal::parse("x0 != x1");
    result.restrict_variable_pivot(&Clause::parse("x0 != x1 or c1"), &pivot);
    assert!(result.is_shallow());
    let long = Clause::parse("x0 != x1 or c1 or c2");
    result.restrict_variable_pivot(&long, &crate::literal::Literal::parse("c1"));
    assert!(result.is_shallow());
    result.restrict_variable_pivot(&long, &pivot);
    assert!(!result.is_shallow());
}
