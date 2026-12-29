// Modified for Venticorn.
//! Independent checking for concrete statements in a proof.
use crate::acorn_type::AcornType;
use crate::acorn_value::AcornValue;
use crate::binding_map::BindingMap;
use crate::block::NodeCursor;
use crate::certificate::Certificate;
use crate::clause::Clause;
use crate::kernel::certificate_step::ParsedStep;
use crate::kernel::generalization_set::GeneralizationSet;
use crate::project::Project;
use std::borrow::Cow;
use std::sync::Arc;

/// An unsuccessful check carries its stage and, when applicable, a source line.
#[derive(Debug, PartialEq, Eq)]
pub enum CheckError {
    Source(String),
    Normalization(String),
    Unsupported(String),
    Unproved(String),
}
impl From<crate::elaboration::ElaborationError> for CheckError {
    fn from(err: crate::elaboration::ElaborationError) -> Self {
        Self::Source(err.to_string())
    }
}

impl std::fmt::Display for CheckError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (stage, message) = match self {
            Self::Source(s) => ("source", s),
            Self::Normalization(s) => ("normalization", s),
            Self::Unsupported(s) => ("unsupported proof", s),
            Self::Unproved(s) => ("unproved", s),
        };
        write!(f, "{stage}: {message}")
    }
}
impl std::error::Error for CheckError {}
use crate::kernel::term_graph::{EqualityGraph, StepId};

/// Borrow generated lines without copying their strings. Only a presentation
/// proof may finish by directly establishing the goal.
struct Replay<'a> {
    direct: Option<&'a [String]>,
    indirect: &'a [String],
    // Only a generator may ask how many candidate lines it needs.
    // Public validation always consumes the complete submission.
    generated: bool,
}

impl<'a> Replay<'a> {
    fn submitted(lines: &'a [String]) -> Self {
        Self {
            direct: None,
            indirect: lines,
            generated: false,
        }
    }
}

impl<'a> From<&'a crate::concrete_proof::ConcreteProof> for Replay<'a> {
    fn from(proof: &'a crate::concrete_proof::ConcreteProof) -> Self {
        Self {
            direct: Some(&proof.direct),
            indirect: &proof.indirect,
            generated: false,
        }
    }
}

mod prefix;
pub(crate) use prefix::ReplayCache;

/// Each candidate consumes fresh lexical inputs. A failed candidate cannot
/// leave graph edges, declarations or counterexamples for the next one.
pub(crate) struct CertificateReplay<'a, 'env> {
    project: &'a Project,
    node: &'a NodeCursor<'env>,
}

impl<'a, 'env> CertificateReplay<'a, 'env> {
    pub(crate) fn new(project: &'a Project, node: &'a NodeCursor<'env>) -> Self {
        Self { project, node }
    }

    // Return the cursor's own obligation to the dispatcher for reporting.
    // It cannot substitute a different proposition during certificate replay.
    pub(crate) fn for_obligation(&self) -> Result<ReplayObligation<'_, 'a, 'env>, CheckError> {
        Ok(ReplayObligation {
            replay: self,
            goal: self.node.goal().map_err(CheckError::Unsupported)?,
        })
    }

    pub(crate) fn check(&mut self, certificate: &Certificate) -> Result<(), CheckError> {
        self.run(certificate, None, None)
    }

    pub(crate) fn check_cached(
        &self,
        certificate: &Certificate,
        cache: &mut ReplayCache<'_>,
    ) -> Result<(), CheckError> {
        self.run(certificate, None, Some(cache))
    }

    pub(crate) fn explain(
        &self,
        certificate: &Certificate,
    ) -> Result<Vec<CertificateStep>, CheckError> {
        let mut steps = Vec::new();
        self.run(certificate, Some(&mut steps), None)?;
        Ok(steps)
    }

    fn run(
        &self,
        certificate: &Certificate,
        trace: Option<&mut Vec<CertificateStep>>,
        cache: Option<&mut ReplayCache<'_>>,
    ) -> Result<(), CheckError> {
        let obligation = self.for_obligation()?;
        let lines = certificate.lines_for(&obligation.goal.name)?;
        Checker::prepare_replay(
            self.project,
            self.node,
            &obligation.goal,
            trace.is_some(),
            cache,
        )?
        .check(self.project, Replay::submitted(lines), trace)
        .map(|_| ())
    }
}

pub(crate) struct ReplayObligation<'r, 'a, 'env> {
    replay: &'r CertificateReplay<'a, 'env>,
    goal: crate::goal::Goal,
}

impl ReplayObligation<'_, '_, '_> {
    pub(crate) fn goal(&self) -> &crate::goal::Goal {
        &self.goal
    }

    pub(crate) fn check_cached(
        &self,
        certificate: &Certificate,
        cache: &mut ReplayCache<'_>,
    ) -> Result<(), CheckError> {
        let lines = certificate.lines_for(&self.goal.name)?;
        let project = self.replay.project;
        Checker::prepare_replay(project, self.replay.node, &self.goal, false, Some(cache))?
            .check(project, Replay::submitted(lines), None)
            .map(|_| ())
    }
}

/// The evidence checked for one submitted line. Mixed clauses share no
/// single source, so only report a location for an unambiguous instance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StepReason {
    Extensionality(usize),
    EqualityFactoring(usize),
    Injectivity(usize),
    BooleanReduction(usize),
    EqualityResolution(usize),
    Simplification,
    PreviousClaim,
    /// The source of the normalized assumption, including a demanded instance.
    Assumption(crate::source::Source),
    Witness,
    WitnessIntroduction(crate::source::Source),
}

impl StepReason {
    fn dependency(&self) -> Option<usize> {
        match self {
            Self::EqualityResolution(id)
            | Self::Extensionality(id)
            | Self::EqualityFactoring(id)
            | Self::Injectivity(id)
            | Self::BooleanReduction(id) => Some(*id),
            _ => None,
        }
    }
}

pub use crate::certificate::CertificateStep;

/// Delay building the filtered lexical scope until a step needs parsing.
/// The checker and symbol tables still belong to a single attempt.
struct ReplayContext<'a, 'env> {
    checker: Checker,
    node: &'a NodeCursor<'env>,
    symbols: crate::kernel::kernel_context::KernelContext,
    negated: AcornValue,
    exact_definition: bool,
    explicit_false: bool,
}

enum Progress {
    Open,
    Closed(usize),
}
impl Progress {
    fn require_closed(self) -> Result<usize, CheckError> {
        match self {
            Self::Closed(n) => Ok(n),
            Self::Open => Err(CheckError::Unproved(
                "no contradiction found under the negated goal".into(),
            )),
        }
    }
}
impl ReplayContext<'_, '_> {
    fn check(
        self,
        project: &Project,
        proof: Replay<'_>,
        trace: Option<&mut Vec<CertificateStep>>,
    ) -> Result<usize, CheckError> {
        // A nested assumption can conflict with an enclosing fact.
        // Check direct evidence independently of the inconsistent graph.
        // Never let a submitted proof hide extra lines behind this rule.
        if !self.explicit_false
            && self.checker.has_contradiction()
            && (proof.generated
                || (proof.indirect.is_empty() && proof.direct.is_none_or(|lines| lines.is_empty())))
            && self.node.has_enclosing_evidence()
        {
            return Ok(0);
        }
        // Only an empty refutation can close by direct conversion here.
        // A submitted line must always check under the original goal.
        let negated = if self.exact_definition
            && proof.direct.is_none()
            && (proof.generated || proof.indirect.is_empty())
        {
            AcornValue::Bool(false)
        } else {
            self.negated
        };
        self.checker
            .replay(
                proof,
                project,
                || self.node.replay_bindings(),
                self.symbols,
                &negated,
                self.explicit_false,
                trace,
            )?
            .require_closed()
    }
}

/// Premises for a single proof attempt. No search result or learned
/// clause is admissible as an initial fact.
///
/// GeneralizationSet checks instances of known clauses. EqualityGraph handles
/// congruence and propagation of ground disjunctions. Witness declarations
/// require matching existential evidence in the current phase, including
/// the negated goal only while checking a refutation.
#[derive(Clone)]
pub struct Checker {
    graph: EqualityGraph,
    generalizations: Arc<GeneralizationSet>,
    indexed: Arc<std::collections::HashSet<Clause>>,
    // A replay branch reads inherited patterns without copying the whole
    // trie on the first goal-specific specialization.
    inherited: Option<(
        Arc<GeneralizationSet>,
        Arc<std::collections::HashSet<Clause>>,
    )>,
    // A graph retires a disjunction after a reduction. Keep its original
    // literals so both sides of a final conflict can still be justified.
    disjunctions: std::collections::HashSet<Clause>,
    // A graph stores only one verdict for a pair. Preserve explicit
    // signed facts as well when a later assertion closes the branch.
    units: std::collections::HashSet<crate::literal::Literal>,
    // Only interactive explanations need source copies or a line history.
    reasons: Option<Arc<Vec<StepReason>>>,
    // The same dense index as reasons. Only requested for explanations.
    clauses: Option<Arc<Vec<Clause>>>,
    last_reason: Option<StepReason>,
    witness_sources: std::collections::HashMap<crate::atom::AtomId, crate::source::Source>,
    next: usize,
}

impl Default for Checker {
    fn default() -> Self {
        Self {
            graph: EqualityGraph::for_checker(),
            generalizations: Arc::new(GeneralizationSet::new()),
            indexed: Default::default(),
            inherited: None,
            disjunctions: std::collections::HashSet::new(),
            units: Default::default(),
            reasons: None,
            clauses: None,
            last_reason: None,
            witness_sources: Default::default(),
            next: 0,
        }
    }
}

impl Checker {
    pub fn new() -> Self {
        Self::default()
    }

    /// Interpret a candidate as a Boolean proposition, never as a declaration.
    pub fn evaluate_source(
        code: &str,
        project: &Project,
        bindings: &BindingMap,
    ) -> Result<AcornValue, CheckError> {
        let expr = crate::expression::Expression::parse_value_string(code)?;
        Ok(bindings.evaluate_value(&expr, Some(&AcornType::Bool), project)?)
    }

    /// Use the same type and constant tables as the checked premises.
    pub fn normalize_line(
        code: &str,
        project: &Project,
        bindings: &BindingMap,
        normalizer: &mut crate::kernel::kernel_context::KernelContext,
    ) -> Result<Vec<Clause>, CheckError> {
        let value = Self::evaluate_source(code, project, bindings)?;
        normalizer
            .normalize_value(&value, true)
            .map_err(CheckError::Normalization)
    }

    /// Validate every part of a line against prior evidence. Interning a
    /// ground term makes congruence visible without asserting the relation.
    pub fn check_line(&mut self, clauses: &[Clause]) -> Result<(), CheckError> {
        self.check_line_with(clauses, |clause| format!("no ground evidence for {clause}"))
    }

    fn check_line_with(
        &mut self,
        clauses: &[Clause],
        describe: impl Fn(&Clause) -> String,
    ) -> Result<(), CheckError> {
        self.last_reason = None;
        if clauses.iter().any(Clause::has_any_variable) {
            return Err(CheckError::Unsupported(
                "expected a ground statement".into(),
            ));
        }
        for clause in clauses {
            self.prepare_terms(clause);
            // A counterexample may entail the opposite of an instance
            // of a universal premise. The instance is still justified.
            // Insert it below so the graph detects that contradiction.
            if self.graph.evaluate_clause(clause) == Some(true) {
                continue;
            }
            if let Some(id) = self.generalization(clause) {
                if clauses.len() == 1 {
                    self.last_reason = self
                        .reasons
                        .as_ref()
                        .and_then(|reasons| reasons.get(id))
                        .cloned();
                }
                continue;
            }
            if !self.disjunctions.contains(clause)
                && !self.graph.contains_disjunction(clause)
                && !self.reduced_disjunct(clause)
                && !self.justified_boolean_pair(clause)
            {
                tracing::trace!(%clause, "missing evidence");
                let why = describe(clause);
                return Err(CheckError::Unproved(why));
            }
        }
        for clause in clauses {
            self.insert_with_reason(clause, Some(StepReason::PreviousClaim));
        }
        Ok(())
    }

    /// The remaining alternatives are justified when every omitted
    /// alternative of a known disjunction has been refuted.
    fn reduced_disjunct(&self, clause: &Clause) -> bool {
        if clause.is_impossible() {
            return false;
        }
        if let [unit] = clause.literals.as_slice() {
            if self.units.contains(unit) {
                return true;
            }
        }
        self.disjunctions.iter().any(|premise| {
            clause.len() < premise.len()
                && clause
                    .literals
                    .iter()
                    .all(|lit| premise.literals.contains(lit))
                && premise.literals.iter().all(|lit| {
                    clause.literals.contains(lit)
                        || self.graph.evaluate_literal(lit) == Some(false)
                        || self.units.contains(&lit.negate())
                })
        })
    }

    // Each direction is a separate obligation. Never feed the first
    // direction back into the graph to help prove the other.
    fn justified_boolean_pair(&self, clause: &Clause) -> bool {
        clause.len() == 1
            && [true, false].into_iter().all(|sign| {
                let Some(row) = clause.boolean_reduction(0, sign) else {
                    return false;
                };
                let part = Clause::new(row);
                self.graph.evaluate_clause(&part) == Some(true)
                    || self.generalization(&part).is_some()
                    || self.disjunctions.contains(&part)
                    || self.graph.contains_disjunction(&part)
                    || self.reduced_disjunct(&part)
            })
    }

    fn prepare_terms(&mut self, clause: &Clause) {
        for literal in &clause.literals {
            self.graph.insert_term(&literal.left);
            self.graph.insert_term(&literal.right);
        }
    }

    /// A direct proof closes a goal by refuting at least one clause of
    /// its negation. Never assume that an unknown proposition is false.
    pub fn check_negated_goal(&mut self, clauses: &[Clause]) -> Result<(), CheckError> {
        for clause in clauses {
            if clause.has_any_variable() {
                continue;
            }
            self.prepare_terms(clause);
            if self.evaluate_clause(clause) == Some(false) {
                return Ok(());
            }
        }
        Err(CheckError::Unproved(
            "no clause of the negated goal was refuted".into(),
        ))
    }

    /// Rebuild the proof context from the selected goal. Do not copy the
    /// prover graph, which may already contain the negated goal and learned facts.
    pub fn check_proof(
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        proof: &crate::concrete_proof::ConcreteProof,
    ) -> Result<(), CheckError> {
        Self::check_at_goal(project, node, proof.into()).map(|_| ())
    }

    /// Replay an external certificate without trusting its goal label or a search result.
    pub fn check_cert(
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        certificate: &crate::certificate::Certificate,
    ) -> Result<(), CheckError> {
        CertificateReplay::new(project, node).check(certificate)
    }

    /// Return explanations only after successful replay of the entire proof.
    pub fn explain_certificate(
        project: &Project,
        node: &NodeCursor<'_>,
        certificate: &Certificate,
    ) -> Result<Vec<CertificateStep>, CheckError> {
        CertificateReplay::new(project, node).explain(certificate)
    }

    /// Replay only under the negated goal, even for an empty sequence.
    pub fn check_refutation(
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        lines: &[String],
    ) -> Result<(), CheckError> {
        Self::check_at_goal(project, node, Replay::submitted(lines)).map(|_| ())
    }

    /// Construct a complete refutation from a generated sequence of candidates.
    /// Discard the unused suffix before exposing the proof to the caller.
    pub(crate) fn finish_certificate(
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        goal: crate::goal::Goal,
        mut candidates: Vec<String>,
        cache: Option<&mut ReplayCache<'_>>,
    ) -> Result<crate::certificate::Certificate, CheckError> {
        let name = goal.name.clone();
        let used = Self::prepare_replay(project, node, &goal, false, cache)?.check(
            project,
            Replay {
                direct: None,
                indirect: &candidates,
                generated: true,
            },
            None,
        )?;
        candidates.truncate(used);
        Ok(crate::certificate::Certificate::new(name, Some(candidates)))
    }

    fn check_at_goal(
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        proof: Replay<'_>,
    ) -> Result<usize, CheckError> {
        let context = node.goal().map_err(CheckError::Unsupported)?;
        Self::prepare_replay(project, node, &context, false, None)?.check(project, proof, None)
    }

    fn usable_premise(fact: &crate::fact::Fact, goal: &crate::source::Source) -> bool {
        use crate::source::SourceType;
        let source = fact.source();
        if matches!(source.source_type, SourceType::NegatedGoal) {
            return false;
        }
        if let SourceType::ConstantDefinition(value, name) = &source.source_type {
            if source.module == goal.module && source.range == goal.range {
                // Induction can use the local predicate's defining equation.
                // Its truth for any argument still needs independent evidence.
                if !matches!(fact, crate::fact::Fact::Definition(_))
                    || !value.get_type().is_functional()
                    || !matches!(&goal.source_type, SourceType::Theorem(Some(goal)) if goal == name)
                {
                    return false;
                }
            }
        }
        true
    }
    fn prepare_replay<'a, 'env>(
        project: &Project,
        node: &'a NodeCursor<'env>,
        context: &crate::goal::Goal,
        explain: bool,
        cache: Option<&mut ReplayCache<'_>>,
    ) -> Result<ReplayContext<'a, 'env>, CheckError> {
        use crate::kernel::kernel_context::KernelContext;
        if context.has_generic() {
            return Err(CheckError::Unsupported("unresolved generic goal".into()));
        }
        let prop = &context.proposition;
        let env = node.goal_env().map_err(CheckError::Unsupported)?;
        if env.bindings.module_id() != node.env().bindings.module_id()
            || node.goal_scope() != &context.proof_scope
        {
            return Err(CheckError::Unsupported("wrong goal scope".into()));
        }
        let prepared = match cache {
            Some(cache) if !explain => {
                cache.prepare(project, node, &context.proof_scope, &prop.source)?
            }
            _ => None,
        };
        let (mut symbols, mut checker, facts) = match prepared {
            Some(ready) => ready,
            None => (
                KernelContext::with_scope(context.proof_scope.clone()),
                Self::seed(&[], explain),
                node.usable_facts(project),
            ),
        };
        let mut steps = Vec::new();
        for fact in facts {
            if !Self::usable_premise(&fact, &prop.source) {
                continue;
            }
            // Rebuild from the lexical facts alone. Resolve checked aliases before
            // asking for specializations, just as when lowering the original goal.
            symbols
                .append_search_fact(fact, &mut steps)
                .map_err(|error| CheckError::Normalization(error.message))?;
        }
        // The goal can be the first use of a concrete instance. Request
        // the relevant premises without admitting the goal as a fact.
        for fact in symbols.monomorphize_for_value(&prop.value) {
            symbols
                .append_monomorphic_fact(fact, &mut steps)
                .map_err(CheckError::Normalization)?;
        }
        let exact_definition = symbols.premises.is_definition_instance(&prop.value);
        let (hypothesis, negated) = prop.value.clone().negate_goal();
        checker.seed_more(&steps, Some(symbols.kernel_context().type_store()));
        if let Some(value) = hypothesis {
            let clauses = symbols
                .normalize_value(&value, true)
                .map_err(CheckError::Normalization)?;
            for clause in clauses {
                checker.insert_typed(&clause, None, Some(symbols.kernel_context().type_store()));
            }
        }
        Ok(ReplayContext {
            checker,
            node,
            symbols,
            negated,
            exact_definition,
            explicit_false: context.inconsistency_okay,
        })
    }

    /// Replay a direct proof in a private context. Only known premises
    /// can justify the first statement. Failed attempts are never reused.
    pub fn check_direct(
        &self,
        proof: &crate::concrete_proof::ConcreteProof,
        project: &Project,
        bindings: &BindingMap,
        normalizer: &crate::kernel::kernel_context::KernelContext,
        negated: &AcornValue,
    ) -> Result<(), CheckError> {
        if !proof.indirect.is_empty() {
            return Err(CheckError::Unsupported(
                "indirect proof steps require a separate branch".into(),
            ));
        }
        self.clone()
            .replay(
                proof.into(),
                project,
                || Cow::Borrowed(bindings),
                normalizer.clone(),
                negated,
                false,
                None,
            )
            .and_then(Progress::require_closed)
            .map(|_| ())
    }

    #[cfg(test)]
    pub(crate) fn check_code(
        &mut self,
        code: &str,
        project: &Project,
        bindings: &mut Cow<'_, BindingMap>,
        premises: &crate::kernel::kernel_context::KernelContext,
        symbols: &mut crate::kernel::kernel_context::KernelContext,
    ) -> Result<(), CheckError> {
        self.check_statement(code, project, bindings, Some(premises), symbols)
            .map(|_| ())
    }

    fn check_statement(
        &mut self,
        code: &str,
        project: &Project,
        bindings: &mut Cow<'_, BindingMap>,
        premises: Option<&crate::kernel::kernel_context::KernelContext>,
        symbols: &mut crate::kernel::kernel_context::KernelContext,
    ) -> Result<Option<String>, CheckError> {
        let step = Certificate::parse_statement(code, project, bindings, premises, symbols)?;
        // The proof stores a typed application. The editor should show
        // its ground claim alongside the reason for the universal premise.
        let display = match &step {
            ParsedStep::Application(application) if self.reasons.is_some() => {
                symbols.clause_source(bindings, application.instance()).ok()
            }
            _ => None,
        };
        self.check_step(step, code, bindings, symbols, premises.unwrap_or(symbols))?;
        Ok(display)
    }

    // The checker consumes resolved symbols. It can neither extend the
    // lexical bindings nor acquire a new source premise during admission.
    fn check_step(
        &mut self,
        step: ParsedStep,
        code: &str,
        bindings: &BindingMap,
        symbols: &crate::kernel::kernel_context::KernelContext,
        premises: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<(), CheckError> {
        let clauses: &[Clause] = match step {
            ParsedStep::Claim(ref clause) => std::slice::from_ref(clause),
            ParsedStep::Conjunction(ref clauses) => clauses,
            ParsedStep::Application(application) => {
                let (premise, instance) = application.into_parts();
                return self.check_application(premise, instance);
            }
            ParsedStep::Witness { ids } => {
                let group = ids
                    .first()
                    .and_then(|id| premises.get_synthetic_info(*id))
                    .filter(|group| group.ids() == ids.as_slice())
                    .ok_or_else(|| CheckError::Unproved("unknown witness group".into()))?;
                for clause in group.clauses() {
                    self.insert_typed(
                        clause,
                        Some(StepReason::Witness),
                        Some(symbols.kernel_context().type_store()),
                    );
                }
                self.last_reason = Some(
                    ids.first()
                        .and_then(|id| self.witness_sources.get(id).cloned())
                        .map(StepReason::WitnessIntroduction)
                        .unwrap_or(StepReason::Witness),
                );
                return Ok(());
            }
        };
        self.check_line_with(clauses, |clause| {
            if clauses.len() == 1 {
                return format!("no ground evidence for claim {code:?}");
            }
            let value = symbols.quote_clause(clause);
            let rendered = crate::code_generator::CodeGenerator::new(bindings)
                .value_to_code(&value)
                .unwrap_or_else(|_| format!("{clause} (internal)"));
            format!("no ground evidence for {rendered:?} in claim {code:?}")
        })
    }

    /// An explicit application must name a universal clause already in
    /// this branch. A true conclusion alone cannot justify its premise.
    fn check_application(
        &mut self,
        mut premise: Clause,
        instance: Clause,
    ) -> Result<(), CheckError> {
        self.last_reason = None;
        if instance.has_any_variable() || !premise.has_any_variable() {
            return Err(CheckError::Unproved("unknown universal premise".into()));
        }
        let inherited = self.inherited.as_ref().map(|(_, index)| index);
        let known = |key: &Clause| {
            self.indexed.contains(key) || inherited.is_some_and(|index| index.contains(key))
        };
        if !known(&premise) {
            // Symbol allocation order can differ between search and
            // replay. Reorder without deleting or deduplicating literals.
            premise.literals.sort();
            premise.normalize_var_ids();
            if !known(&premise) {
                premise.normalize_var_ids_no_flip();
            }
            if !known(&premise) {
                // Reorienting an equality may change first occurrence order.
                // Compare both keys under the same bijective renaming. Keep
                // literal order, types, signs and shared variables intact.
                let original = self
                    .indexed
                    .iter()
                    .chain(inherited.into_iter().flat_map(|index| index.iter()))
                    .filter(|candidate| candidate.len() >= premise.len())
                    .find(|&candidate| {
                        // Late evidence can only remove ground alternatives.
                        // Reject impossible lengths before copying any terms.
                        let mut key = if candidate.len() == premise.len() {
                            candidate.clone()
                        } else {
                            let mut keep = Vec::with_capacity(premise.len());
                            for lit in &candidate.literals {
                                if !lit.has_any_variable()
                                    && self.graph.evaluate_literal(lit) == Some(false)
                                {
                                    continue;
                                }
                                if keep.len() == premise.len() {
                                    return false;
                                }
                                keep.push(lit);
                            }
                            if keep.len() != premise.len() {
                                return false;
                            }
                            let mut literals = keep.into_iter().cloned().collect::<Vec<_>>();
                            literals.sort();
                            Clause { literals }
                        };
                        key.normalize_var_ids_no_flip();
                        key == premise
                    })
                    .ok_or_else(|| CheckError::Unproved("unknown universal premise".into()))?;
                premise = original.clone();
            }
        }
        // Explanations already retain every input and reason in matching
        // order. Only trace requests pay for recovering the source location.
        self.last_reason = self.clauses.as_ref().and_then(|clauses| {
            let index = clauses.iter().position(|input| input == &premise)?;
            self.reasons.as_ref()?.get(index).cloned()
        });
        self.insert_with_reason(&instance, Some(StepReason::PreviousClaim));
        Ok(())
    }

    pub(crate) fn is_disjunction(value: &AcornValue) -> bool {
        let body = match value {
            AcornValue::Exists(_, body) => body.as_ref(),
            other => other,
        };
        matches!(
            body,
            AcornValue::Binary(crate::acorn_value::BinaryOp::Or, _, _)
        )
    }

    fn replay<'a>(
        self,
        proof: Replay<'_>,
        project: &Project,
        make_scope: impl FnOnce() -> Cow<'a, BindingMap>,
        normalizer: crate::kernel::kernel_context::KernelContext,
        negated: &AcornValue,
        explicit_false: bool,
        mut trace: Option<&mut Vec<CertificateStep>>,
    ) -> Result<Progress, CheckError> {
        // A branch that ends in explicit false can already be closed
        // at an intermediate claim. Use the same lexical rule as search.
        // Still check every submitted line, even in a closed branch.
        if self.has_contradiction() && !explicit_false && !matches!(negated, AcornValue::Bool(true))
        {
            return Err(CheckError::Unsupported(
                "inconsistent starting premises".into(),
            ));
        }
        // A direct proof may only reuse witnesses supported by the original
        // premises. Freeze that evidence before inserting any direct lines.
        // An empty certificate can also cite an already established
        // disjunction. Check it before introducing the counterexample.
        let direct = proof.indirect.is_empty()
            && (proof.direct.is_some()
                || matches!(negated, AcornValue::Not(inner) if Self::is_disjunction(inner)));
        let original = if direct {
            let goal = negated.clone().pretty_negate();
            normalizer
                .direct_group(&goal)
                .map_err(CheckError::Normalization)?
                .is_some_and(|group| {
                    group.clauses().iter().all(|clause| {
                        if clause.has_any_variable() {
                            self.indexed.contains(clause)
                                || self
                                    .inherited
                                    .as_ref()
                                    .is_some_and(|(_, index)| index.contains(clause))
                        } else if let [unit] = clause.literals.as_slice() {
                            self.units.contains(unit)
                        } else {
                            self.disjunctions.contains(clause)
                        }
                    })
                })
        } else {
            false
        };
        let mut graph = self;
        let mut symbols = normalizer;
        // A direct step may mention a parameter that occurs only in the
        // goal. Make its identity available without assuming its truth or
        // allocating any of the goal's existential witnesses.
        let mut constants = vec![];
        negated.find_constants(&|_| true, &mut constants);
        for constant in constants {
            symbols
                .term_from_value(
                    &AcornValue::Constant(constant),
                    crate::symbol_table::NewConstantType::Local,
                )
                .map_err(CheckError::Normalization)?;
        }
        let mut make_scope = Some(make_scope);
        let mut lexical_scope = None;
        let mut submitted = std::collections::HashSet::new();
        let mut replay_lines = |graph: &mut Checker,
                                symbols: &mut crate::kernel::kernel_context::KernelContext,
                                premises: Option<&crate::kernel::kernel_context::KernelContext>,
                                lines: &[String],
                                phase: &str|
         -> Result<usize, CheckError> {
            for (i, code) in lines.iter().enumerate() {
                if proof.generated && graph.has_contradiction() {
                    tracing::trace!(phase, used = i, "generated proof closed early");
                    return Ok(i);
                }
                tracing::trace!(phase, step=i+1, %code, "checking certificate line");
                let scope = lexical_scope.get_or_insert_with(|| {
                    let init = make_scope.take().expect("initialize lexical scope once");
                    init()
                });
                let display = graph
                    .check_statement(code, project, scope, premises, symbols)
                    .map_err(|mut err| {
                        let message = match &mut err {
                            CheckError::Source(msg)
                            | CheckError::Unproved(msg)
                            | CheckError::Unsupported(msg)
                            | CheckError::Normalization(msg) => msg,
                        };
                        *message =
                            format!("{phase} line {}: {message} (statement {code:?})", i + 1);
                        err
                    })?;
                if let Some(history) = trace.as_deref_mut() {
                    // This is presentation only. Even repeated lines must have
                    // passed the checker in the current phase.
                    let reason = if !submitted.insert(code.clone()) {
                        StepReason::PreviousClaim
                    } else {
                        graph
                            .last_reason
                            .take()
                            .unwrap_or(StepReason::Simplification)
                    };
                    graph.append_explanation(
                        history,
                        display.as_deref().unwrap_or(code),
                        reason,
                        symbols,
                        scope,
                    );
                }
            }
            Ok(lines.len())
        };
        if let Some(lines) = proof.direct {
            replay_lines(&mut graph, &mut symbols, None, lines, "direct")?;
        }
        if direct {
            let goal = negated.clone().pretty_negate();
            if original {
                return Ok(Progress::Closed(0));
            }
            // A direct goal is a claim. Lowering it as a premise can invent
            // a witness or discard conditions on a possibly empty domain.
            // If a claim needs a witness, fall through to the refutation.
            if let Ok(clauses) = symbols.proof_condition(&goal) {
                if graph.check_line(&clauses).is_ok() {
                    return Ok(Progress::Closed(0));
                }
            }
        }
        // This invocation owns the graph and symbols. Nothing learned after
        // assuming the negation can affect the direct phase or the caller.
        let counterexample = symbols
            .normalize_value(negated, true)
            .map_err(CheckError::Normalization)?;
        for clause in counterexample {
            graph.insert_typed(&clause, None, Some(symbols.kernel_context().type_store()));
        }
        // Only the premise and counterexample lowering above can allocate
        // witness definitions. Checking a line uses read-only proof lowering.
        let used = replay_lines(&mut graph, &mut symbols, None, proof.indirect, "indirect")?;
        let closed = graph.has_contradiction();
        tracing::trace!(closed, used, "finished indirect proof");
        Ok(if closed {
            Progress::Closed(used)
        } else {
            Progress::Open
        })
    }

    /// Construct an isolated branch. Its assumptions must never become
    /// evidence for a direct line or for a future proof.
    pub fn with_counterexample(&self, clauses: &[Clause]) -> Self {
        let mut branch = self.clone();
        for clause in clauses {
            branch.insert_clause(clause);
        }
        branch
    }

    /// Seed from normalized inputs before search. Counterfactual statements
    /// belong to the goal, and derived steps cannot justify themselves.
    pub fn from_assumptions(steps: &[crate::proof_step::ProofStep]) -> Self {
        Self::seed(steps, false)
    }

    fn seed(steps: &[crate::proof_step::ProofStep], explain: bool) -> Self {
        let mut checker = Self::new();
        checker.reasons = explain.then(Default::default);
        checker.clauses = explain.then(Default::default);
        checker.seed_more(steps, None);
        checker
    }

    fn seed_more(
        &mut self,
        steps: &[crate::proof_step::ProofStep],
        types: Option<&crate::type_store::TypeStore>,
    ) {
        use crate::proof_step::Truthiness;
        for step in steps {
            if step.rule.is_assumption()
                && !step.rule.is_negated_goal()
                && step.truthiness != Truthiness::Counterfactual
                && step.simplification_rules.is_empty()
            {
                let reason = if let (true, crate::proof_step::Rule::Assumption(info)) =
                    (self.reasons.is_some(), &step.rule)
                {
                    for atom in step.clause.find_synthetics() {
                        self.witness_sources
                            .entry(atom)
                            .or_insert_with(|| info.source.clone());
                    }
                    Some(StepReason::Assumption(info.source.clone()))
                } else {
                    None
                };
                self.insert_typed(&step.clause, reason, types);
            }
        }
    }

    /// Keep patterns out of the ground congruence graph. Both indexes use
    /// the same sequence of premise identifiers.
    pub fn insert_clause(&mut self, clause: &Clause) -> bool {
        self.insert_with_reason(clause, None);
        true
    }

    /// Append a checked claim or witness and its premises to the same trace.
    /// Follow only recorded one-premise inferences. The chain is strictly
    /// decreasing in admission order, so rendering never needs recursion.
    fn append_explanation(
        &self,
        history: &mut Vec<CertificateStep>,
        statement: &str,
        reason: StepReason,
        symbols: &crate::kernel::kernel_context::KernelContext,
        bindings: &BindingMap,
    ) {
        let first = history.len();
        let mut next = reason.dependency();
        if let (Some(clauses), Some(reasons)) = (&self.clauses, &self.reasons) {
            let mut limit = clauses.len();
            while let Some(id) = next {
                if id >= limit {
                    break;
                }
                let Some(parent) = reasons.get(id) else { break };
                let clause = &clauses[id];
                history.push(CertificateStep::from_evidence(
                    clause,
                    parent.clone(),
                    symbols,
                    bindings,
                ));
                next = parent.dependency();
                limit = id;
            }
            history[first..].reverse();
        }
        history.push(CertificateStep {
            statement: statement.to_owned(),
            reason,
        });
    }

    fn record_clause(&mut self, clause: &Clause) {
        if let Some(clauses) = &mut self.clauses {
            debug_assert_eq!(clauses.len(), self.next);
            Arc::make_mut(clauses).push(clause.clone());
        }
    }

    /// Use canonical rows for both evidence indexes. Several reductions can
    /// reach the same row with different orderings or leftover local slots.
    fn checker_boolean_reductions(clause: &Clause, mut visit: impl FnMut(Clause)) {
        clause.visit_boolean_reductions(|_, _, row| visit(Clause::new(row)));
    }

    fn insert_with_reason(&mut self, clause: &Clause, reason: Option<StepReason>) {
        self.insert_typed(clause, reason, None);
    }

    fn insert_typed(
        &mut self,
        clause: &Clause,
        reason: Option<StepReason>,
        types: Option<&crate::type_store::TypeStore>,
    ) {
        // Keep the work list compact even when the premise has a large source.
        #[derive(Clone, Copy)]
        enum Origin {
            Input,
            Simplified,
            Extensionality(usize),
            EqualityFactoring(usize),
            Injectivity(usize),
            BooleanReduction(usize),
            Resolution(usize),
        }
        use Origin::*;
        // Factoring and Boolean reduction can feed each other. Expand a
        // clause only after its first insertion in the relevant evidence index.
        tracing::trace!(%clause, "inserting premise");
        // Keep raw alternatives until proof matching has succeeded. A
        // discarded variable could require an inhabitant of an empty type.
        // Universal facts arrive with their own checked binder scope.
        // Borrow the existing input for duplicate checks. A repeated ground
        // unit has no new consequences. Keep variable reduction against
        // later ground facts in the application checker.
        if let [literal] = clause.literals.as_slice() {
            if self.units.contains(literal) {
                return;
            }
        }
        if clause.has_any_variable()
            && (self.indexed.contains(clause)
                || self
                    .inherited
                    .as_ref()
                    .is_some_and(|(_, index)| index.contains(clause)))
        {
            return;
        }
        let mut input = clause.clone();
        if (input.len() > 1 || input.literals.first().is_some_and(|l| l.is_impossible()))
            && !input.has_any_variable()
        {
            input.normalize();
        }
        let mut pending = vec![(input, Input)];
        while let Some((current, origin)) = pending.pop() {
            let parent = self.next;
            if current.has_any_variable() {
                if self
                    .inherited
                    .as_ref()
                    .is_some_and(|(_, index)| index.contains(&current))
                    || !Arc::make_mut(&mut self.indexed).insert(current.clone())
                {
                    continue;
                }
                // A ground disjunct refuted by existing facts can be
                // removed uniformly for every substitution. A failed lookup
                // (including a literal with variables) proves nothing.
                if current.len() > 1 {
                    let refuted = |lit: &crate::literal::Literal| {
                        !lit.has_any_variable() && self.graph.evaluate_literal(lit) == Some(false)
                    };
                    if let Some(first) = current.literals.iter().position(refuted) {
                        let mut kept = Vec::with_capacity(current.len() - 1);
                        kept.extend_from_slice(&current.literals[..first]);
                        kept.extend(
                            current.literals[first + 1..]
                                .iter()
                                .filter(|lit| !refuted(lit))
                                .cloned(),
                        );
                        pending.push((Clause::new(kept), Simplified));
                    }
                }
                if current.len() > 1 {
                    pending.extend(
                        current
                            .guarded_extensionalities(types)
                            .into_iter()
                            .map(|row| (row, Extensionality(parent))),
                    );
                }
                let equality = match types {
                    Some(store) => current.extensionality_with(|ty, arg| ty.apply(store, arg)),
                    None => current.extensionality(),
                };
                if let Some(literal) = equality {
                    pending.push((Clause::new(vec![literal]), Extensionality(parent)));
                }
                pending.extend(
                    current
                        .equality_resolutions_in(types)
                        .into_iter()
                        .map(|c| (c, Resolution(parent))),
                );
                pending.extend(
                    current
                        .equality_factorings()
                        .into_iter()
                        .map(|c| (c, EqualityFactoring(parent))),
                );
                pending.extend(
                    current
                        .injectivities_in(types)
                        .into_iter()
                        .map(|c| (c, Injectivity(parent))),
                );
                Self::checker_boolean_reductions(&current, |clause| {
                    pending.push((clause, BooleanReduction(parent)))
                });
                self.record_clause(&current);
                Arc::make_mut(&mut self.generalizations).insert(current, self.next);
            } else {
                if let [unit] = current.literals.as_slice() {
                    if !self.units.insert(unit.clone()) {
                        continue;
                    }
                } else if current.len() > 1 {
                    if !self.disjunctions.insert(current.clone()) {
                        continue;
                    }
                    pending.extend(
                        current
                            .equality_factorings()
                            .into_iter()
                            .map(|c| (c, EqualityFactoring(parent))),
                    );
                }
                pending.extend(
                    current
                        .injectivities_in(types)
                        .into_iter()
                        .map(|c| (c, Injectivity(parent))),
                );
                Self::checker_boolean_reductions(&current, |clause| {
                    pending.push((clause, BooleanReduction(parent)))
                });
                self.record_clause(&current);
                self.graph.insert_clause(&current, StepId(self.next));
                pending.extend(
                    self.graph
                        .take_shortened()
                        .into_iter()
                        .map(|c| (c, Simplified)),
                );
            }
            if let Some(reasons) = &mut self.reasons {
                let reason = match origin {
                    Input => reason.clone().unwrap_or(StepReason::Simplification),
                    Simplified => StepReason::Simplification,
                    Extensionality(id) => StepReason::Extensionality(id),
                    EqualityFactoring(id) => StepReason::EqualityFactoring(id),
                    Injectivity(id) => StepReason::Injectivity(id),
                    BooleanReduction(id) => StepReason::BooleanReduction(id),
                    Resolution(id) => StepReason::EqualityResolution(id),
                };
                debug_assert_eq!(reasons.len(), self.next);
                Arc::make_mut(reasons).push(reason);
            }
            self.next += 1;
        }
    }

    /// An explicit empty clause and contradictory ground relations both close a branch.
    pub fn has_contradiction(&self) -> bool {
        self.graph.has_contradiction()
    }

    fn fork_for_goal(&self) -> Self {
        debug_assert!(self.inherited.is_none());
        let mut branch = self.clone();
        branch.inherited = Some((
            std::mem::take(&mut branch.generalizations),
            std::mem::take(&mut branch.indexed),
        ));
        branch
    }

    fn generalization(&self, clause: &Clause) -> Option<usize> {
        let query = GeneralizationSet::prepare_query(clause)?;
        self.inherited
            .as_ref()
            .and_then(|(tree, _)| tree.find_ordered(&query))
            .or_else(|| self.generalizations.find_ordered(&query))
    }

    /// Unknown is distinct from false, including for unsupported generic clauses.
    pub fn evaluate_clause(&self, clause: &Clause) -> Option<bool> {
        if clause.has_any_variable() {
            return None;
        }
        self.graph
            .evaluate_clause(clause)
            .or_else(|| self.generalization(clause).map(|_| true))
    }

    /// Logical entailment on a branch. Proof lines need their own evidence
    /// even when a previous step has already closed that branch.
    pub fn check_clause(&self, clause: &Clause) -> bool {
        self.graph.check_clause(clause)
            || self.disjunctions.contains(clause)
            || (!clause.has_any_variable() && self.generalization(clause).is_some())
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn ground_insertion_normalizes_before_indexing() {
        let mut c = Checker::new();
        let row = |s| Clause {
            literals: vec![crate::literal::Literal::parse(s); 2],
        };
        c.insert_clause(&row("c0"));
        assert!(c.check_clause(&Clause::parse("c0")));
        assert!(!c.has_contradiction());
        c.insert_clause(&row("c0 != c0"));
        assert!(c.has_contradiction());
    }

    #[test]
    fn only_generated_candidates_can_drop_an_unused_suffix() {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", "theorem goal { true }\n");
        let module = project.expect_ok("main");
        let node = project
            .get_env_by_id(module)
            .unwrap()
            .get_node_by_name("goal");
        let lines = vec!["unknown_name".to_owned()];
        let goal = node.goal().unwrap();
        let submitted =
            crate::certificate::Certificate::new(goal.name.clone(), Some(lines.clone()));
        assert!(Checker::check_cert(&project, &node, &submitted).is_err());
        let generated = Checker::finish_certificate(&project, &node, goal, lines, None).unwrap();
        assert_eq!(generated.proof, Some(vec![]));
        Checker::check_cert(&project, &node, &generated).unwrap();
    }

    #[test]
    fn even_trivial_certificates_require_complete_valid_evidence() {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", "theorem goal { true }\n");
        let module = project.expect_ok("main");
        let node = project
            .get_env_by_id(module)
            .unwrap()
            .get_node_by_name("goal");
        let cert = |lines| crate::certificate::Certificate {
            goal: node.goal().unwrap().name,
            proof: lines,
        };
        let check = |lines| Checker::check_cert(&project, &node, &cert(lines));
        assert!(check(None).is_err());
        assert!(check(Some(vec!["true".into(), "unknown_name".into()])).is_err());
        check(Some(vec!["true".into(), "true".into()])).unwrap();
    }

    #[test]
    fn unproved_claim_identifies_the_missing_conjunct_in_source_names() {
        let project = Project::new_mock();
        let mut bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        bindings.add_unqualified_constant("flag", vec![], AcornType::Bool, None, String::new());
        let mut symbols = crate::kernel::kernel_context::KernelContext::new();
        let value = Checker::evaluate_source("flag", &project, &bindings).unwrap();
        symbols.term_from_value(&value, true).unwrap();
        bindings.add_unqualified_constant("ready", vec![], AcornType::Bool, None, String::new());
        let ready = Checker::evaluate_source("ready", &project, &bindings).unwrap();
        symbols.term_from_value(&ready, true).unwrap();
        let mut scope = Cow::Borrowed(&bindings);
        let mut checker = Checker::new();
        let error = checker
            .check_code("flag", &project, &mut scope, &symbols.clone(), &mut symbols)
            .unwrap_err();
        let CheckError::Unproved(reason) = error else {
            panic!("{error:?}")
        };
        assert_eq!(reason, r#"no ground evidence for claim "flag""#);
        checker.insert_clause(&symbols.clause_from_value(&ready).unwrap());
        let error = checker
            .check_code(
                "ready and flag",
                &project,
                &mut scope,
                &symbols.clone(),
                &mut symbols,
            )
            .unwrap_err();
        assert!(
            matches!(error, CheckError::Unproved(ref why)
            if why.contains(r#""flag""#) && why.contains("ready and flag")),
            "{error:?}"
        );
    }
    #[test]
    fn opposite_predicate_instances_reach_a_finite_checker_closure() {
        use crate::atom::{Atom, Symbol};
        use crate::literal::Literal;
        use crate::term::{Term, BOOL};
        let pred = |id| Term::atom(BOOL, Atom::Symbol(Symbol::GlobalConstant(id)));
        let clause = Clause::new(vec![
            Literal::negative(pred(0)),
            Literal::negative(pred(1)),
            Literal::positive(pred(2)),
        ]);
        let mut checker = Checker::new();
        checker.insert_clause(&clause);
        let seen = checker.next;
        assert!(seen > 0 && seen < 40);
        checker.insert_clause(&clause);
        assert_eq!(checker.next, seen);
        let conclusion = Clause::new(vec![Literal::positive(pred(2))]);
        assert!(!checker.check_clause(&conclusion));
        checker.insert_clause(&Clause::new(vec![Literal::positive(pred(0))]));
        assert!(!checker.check_clause(&conclusion));
        checker.insert_clause(&Clause::new(vec![Literal::positive(pred(1))]));
        assert!(checker.check_clause(&conclusion));
    }
    #[test]
    fn both_boolean_rows_are_required_before_admitting_a_comparison() {
        use crate::atom::{Atom, Symbol};
        use crate::literal::Literal;
        use crate::term::{Term, BOOL};
        let atom = |id| Term::atom(BOOL, Atom::Symbol(Symbol::GlobalConstant(id)));
        let comparison = Clause::new(vec![Literal::equals(atom(0), atom(1))]);
        let mut checker = Checker::new();
        for sign in [true, false] {
            assert!(checker
                .check_line(std::slice::from_ref(&comparison))
                .is_err());
            checker.insert_clause(&Clause::new(comparison.boolean_reduction(0, sign).unwrap()));
        }
        checker.check_line(&[comparison]).unwrap();
    }
    #[test]
    fn boolean_reductions_stop_at_existing_evidence() {
        use crate::atom::Atom;
        use crate::literal::Literal;
        use crate::term::{Term, BOOL};
        let t = |id| Term::atom(BOOL, Atom::Symbol(crate::atom::Symbol::GlobalConstant(id)));
        let clause = Clause::new(vec![
            Literal::equals(t(0), t(1)),
            Literal::equals(t(0), t(2)),
        ]);
        let mut checker = Checker::new();
        checker.insert_clause(&clause);
        let count = checker.next;
        assert!(
            count > 1 && count < 40,
            "unexpected Boolean closure size: {count}"
        );
        for _ in 0..3 {
            checker.insert_clause(&clause);
        }
        assert_eq!(checker.next, count);
        assert!(!checker.check_clause(&Clause::new(vec![Literal::positive(t(0))])));
    }
    #[test]
    fn a_single_observation_cannot_identify_functions() {
        let mut checker = Checker::new();
        let conclusion = Clause::parse("c1 = c2");
        checker.insert_clause(&Clause::parse("c1(c3) = c2(c3)"));
        assert!(!checker.check_clause(&conclusion));
        checker.insert_clause(&Clause::parse("c1(x0) = c2(x0)"));
        assert!(checker.check_clause(&conclusion));
    }
    #[test]
    fn closed_branches_require_lexical_permission_for_intermediate_goals() {
        let mut project = Project::new_mock();
        project.mock(
            "/mock/main.ac",
            "let p: Bool = axiom\naxiom a { p }\naxiom b { not p }\ntheorem goal { true }",
        );
        let module = project.expect_ok("main");
        let node = project
            .get_env_by_id(module)
            .unwrap()
            .get_node_by_name("goal");
        assert!(matches!(
            Checker::check_refutation(&project, &node, &[]),
            Err(CheckError::Unsupported(_))
        ));
    }
    #[test]
    fn a_joint_counterexample_must_cover_the_entire_negated_goal() {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac","type Item: axiom\nlet p: Item -> Bool = axiom\nlet q: Item -> Bool = axiom\naxiom fp { forall(x: Item) { p(x) } }\naxiom fq { forall(x: Item) { q(x) } }\ntheorem goal { forall(x: Item) { p(x) } and forall(y: Item) { q(y) } }");
        let module = project.expect_ok("main");
        let node = project
            .get_env_by_id(module)
            .unwrap()
            .get_node_by_name("goal");
        let proof = |line: &str| {
            Checker::check_refutation(
                &project,
                &node,
                &[line.into(), "p(s0)".into(), "q(s1)".into()],
            )
        };
        proof("let (s0: Item, s1: Item) satisfy { not p(s0) or not q(s1) }").unwrap();
        assert!(proof("let (s0: Item, s1: Item) satisfy { not p(s0) and not q(s1) }").is_err());
    }
    #[test]
    fn only_the_indirect_phase_can_name_a_universal_counterexample() {
        for known in [true, false] {
            let mut project = Project::new_mock();
            let premise = if known {
                "axiom premise { forall(x: Item) { p(x) } }"
            } else {
                ""
            };
            project.mock("/mock/main.ac", &format!("type Item: axiom\nlet p: Item -> Bool = axiom\n{premise}\ntheorem goal {{ forall(x: Item) {{ p(x) }} }}"));
            let module = project.expect_ok("main");
            let node = project
                .get_env_by_id(module)
                .unwrap()
                .get_node_by_name("goal");
            let declaration = String::from("let s0: Item satisfy { not p(s0) }");
            let result =
                Checker::check_refutation(&project, &node, &[declaration.clone(), "p(s0)".into()]);
            if known {
                result.unwrap();
            } else {
                assert!(result.is_err());
            }
            let direct = crate::concrete_proof::ConcreteProof {
                direct: vec![declaration],
                indirect: vec![],
            };
            assert!(Checker::check_proof(&project, &node, &direct).is_err());
            assert!(Checker::check_refutation(
                &project,
                &node,
                &["let s0: Item satisfy { p(s0) and not p(s0) }".into()]
            )
            .is_err());
        }
    }
    #[test]
    fn resolve_reversed_membership_with_the_original_universal_premises() {
        let mut c = evidence(&[
            "m1(x0, x1) != m1(x1, x0) or m1(x1, x0)",
            "m1(x0, x0)",
            "not m1(x0, x1) or m4(x1, x0) = x1",
            "m4(x0, x1) = x1 or m1(x1, x0)",
            "m4(c0, c1) = c1",
            "not m3(m4(c0, c1), c0)",
            "m1(c0, c0)",
            "m1(c1, c0) or m1(c0, c1)",
            "m1(c1, c0) != m1(c0, c1) or m1(c0, c1)",
            "m3(m4(c0, c1), c0) = m1(c0, m4(c0, c1))",
            "not m1(c0, m4(c0, c1))",
            "not m1(c0, c1)",
        ]);
        assert!(!c.has_contradiction());
        c.check_line(&[Clause::parse("m1(c1, c0)")]).unwrap();
        assert!(c.check_line(&[Clause::parse("m1(c0, c1)")]).is_err());
        // The remaining premise forces c0 = c1. This identifies a
        // positive reflexive instance with the denied membership.
        c.insert_clause(&Clause::parse("not m1(c1, c0) or m4(c0, c1) = c0"));
        assert!(c.has_contradiction());
        assert!(c.check_line(&[Clause::parse("c99")]).is_err());
    }
    #[test]
    fn missing_evidence_does_not_copy_history() {
        let mut c = evidence(&["c1", "not c2"]);
        let err = c
            .check_line(&[Clause::parse("c3")])
            .unwrap_err()
            .to_string();
        assert!(err.contains("c3") && !err.contains("c1"), "{err}");
    }
    #[test]
    fn all_eight_rows_are_needed_to_refute_three_atoms() {
        let mut c = crate::checker::Checker::new();
        for bits in 0..8 {
            let row = (0..3)
                .map(|i| format!("{}g{i}", if bits & (1 << i) == 0 { "" } else { "not " }))
                .collect::<Vec<_>>()
                .join(" or ");
            assert!(!c.has_contradiction());
            c.insert_clause(&Clause::parse(&row));
        }
        assert!(c.has_contradiction());
    }
    #[test]
    fn resolve_shortened_ground_clauses_in_every_order() {
        let facts = ["c0 or c1 or c2", "not c0 or c1", "not c2"];
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let mut c = evidence(&order.map(|i| facts[i]));
            c.check_line(&[Clause::parse("c1")]).unwrap();
            assert!(c.check_line(&[Clause::parse("c0")]).is_err());
            assert!(!c.has_contradiction());
        }
        let mut missing = evidence(&facts[..2]);
        assert!(missing.check_line(&[Clause::parse("c1")]).is_err());
    }
    #[test]
    fn adding_consistent_equalities_preserves_a_justified_reduction() {
        let premises = [
            "m4(c4, c5) = c3",
            "c4 != c0",
            "m4(c4, c5) != c3 or m4(c4, m1(c5, c0)) = m1(c3, c0) or c4 = c0",
            "not m0(m1(c5, c0), c1)",
            "m4(c4, m1(c5, c0)) != m1(c3, c0) or not m0(m1(c3, c0), c1) or m0(m1(c5, c0), c1) or c4 = c1",
        ];
        for order in [[0, 1, 2, 3, 4], [3, 4, 2, 1, 0], [4, 0, 2, 3, 1]] {
            let mut c = evidence(&order.map(|i| premises[i]));
            assert!(!c.has_contradiction());
            c.check_line(&[Clause::parse(
                "m4(c4, m1(c5, c0)) != m1(c3, c0) or not m0(m1(c3, c0), c1) or c4 = c1",
            )])
            .unwrap();
        }
    }
    #[test]
    fn drop_only_the_refuted_membership_alternative() {
        let mut c = evidence(&[
            "not m0(m1(c5, c0), c1)",
            "m4(c4, m1(c5, c0)) != m1(c3, c0) or not m0(m1(c3, c0), c1) or m0(m1(c5, c0), c1) or c4 = c1",
        ]);
        c.check_line(&[Clause::parse(
            "m4(c4, m1(c5, c0)) != m1(c3, c0) or not m0(m1(c3, c0), c1) or c4 = c1",
        )])
        .unwrap();
        assert!(c
            .check_line(&[Clause::parse("not m0(m1(c3, c0), c1) or c4 = c1")])
            .is_err());
    }
    #[test]
    fn shortened_membership_clause_survives_the_full_premise_set() {
        let mut checker = evidence(&[
            "c1 != c0",
            "m1(x0, x1) = x0 or m0(x0, x1)",
            "not m0(m1(x0, x1), x2) or not m2(x0, x1, x2) or m0(x0, x2) or x1 = x2",
            "not m2(x0, x1, x2) or not m0(x0, x2) or m0(m1(x0, x1), x2) or x1 = x2",
            "x0 != x1 or m2(x2, x0, x1)",
            "m2(x0, x1, x1)",
            "not m0(m1(x0, x1), x2) or not m0(x0, x2) or m2(x0, x1, x2)",
            "m0(m1(x0, x1), x2) or m2(x0, x1, x2) or m0(x0, x2)",
            "m0(m1(x0, x1), x2) != m2(x0, x1, x2) or m2(x0, x1, x2) or m0(x0, x2)",
            "m0(m1(x0, x1), x2) != m0(x0, x2) or m2(x0, x1, x2) or m0(x0, x2)",
            "m1(x0, x1) != x0 or m2(x0, x1, x2) or m0(x0, x2)",
            "m3 != x0 or m3 = m1(x0, x1)",
            "m1(m3, x0) = m3",
            "m4(x0, x1) != x2 or m4(x0, m1(x1, x3)) = m1(x2, x3) or x3 = x0",
            "m4(x0, m1(x1, x2)) = m1(m4(x0, x1), x2) or x0 = x2",
            "m4(x0, x1) != x2 or x3 != x0 or m1(x2, x3) = m1(x1, x3)",
            "x0 != x1 or m1(m4(x0, x2), x1) = m1(x2, x1)",
            "m1(m4(x0, x1), x0) = m1(x1, x0)",
            "m4(x0, x1) != x2 or m1(x1, x0) = m1(x2, x0)",
            "m1(m4(x0, x1), x0) = m1(x1, x0)",
            "m3 != x0 or not m0(x0, x1)",
            "not m0(m3, x0)",
            "m4(x0, x1) != x2 or not m0(x2, x3) or m0(x1, x3) or x3 = x0",
            "not m0(m4(x0, x1), x2) or m0(x1, x2) or x0 = x2",
            "m4(x0, x1) != x2 or x3 != x0 or m0(x2, x3)",
            "x0 != x1 or m0(m4(x0, x2), x1)",
            "m0(m4(x0, x1), x0)",
            "m4(x0, x1) != x2 or m0(x2, x0)",
            "m0(m4(x0, x1), x0)",
            "m4(x0, x1) != x2 or not m0(x1, x3) or m0(x2, x3)",
            "not m0(x0, x1) or m0(m4(x2, x0), x1)",
            "not m0(m1(x0, x1), x2) or not c2(x0, x1, x2) or m0(x0, x2) or x1 = x2",
            "not c2(x0, x1, x2) or not m0(x0, x2) or m0(m1(x0, x1), x2) or x1 = x2",
            "x0 != x1 or c2(x2, x0, x1)",
            "c2(x0, x1, x1)",
            "not m0(m1(x0, x1), x2) or not m0(x0, x2) or c2(x0, x1, x2)",
            "m0(m1(x0, x1), x2) or c2(x0, x1, x2) or m0(x0, x2)",
            "m0(m1(x0, x1), x2) != c2(x0, x1, x2) or c2(x0, x1, x2) or m0(x0, x2)",
            "m0(m1(x0, x1), x2) != m0(x0, x2) or c2(x0, x1, x2) or m0(x0, x2)",
            "m1(x0, x1) != x0 or c2(x0, x1, x2) or m0(x0, x2)",
            "c2(m3, c0, c1)",
            "m4(c4, c5) = c3",
            "c2(c5, c0, c1)",
            "c1 != c0",
            "c2(c3, c0, c1) or m0(c3, c0)",
            "c2(c3, c0, c1) != m0(c3, c0) or m0(c3, c0)",
            "c4 != c0 or c2(c3, c0, c1)",
            "c4 != c0",
            "not m0(m1(c3, c0), c1) or c4 != c1",
            "m0(m1(c3, c0), c1) or c4 = c1",
            "not m0(m1(c5, c0), c1)",
            "m4(c4, c5) != c3 or m4(c4, m1(c5, c0)) = m1(c3, c0) or c4 = c0",
            "m4(c4, m1(c5, c0)) != m1(c3, c0) or not m0(m1(c3, c0), c1) or m0(m1(c5, c0), c1) or c4 = c1",
        ]);
        assert!(!checker.has_contradiction());
        checker
            .check_line(&[Clause::parse(
                "m4(c4, m1(c5, c0)) != m1(c3, c0) or not m0(m1(c3, c0), c1) or c4 = c1",
            )])
            .unwrap();
        // With the first disjunct refuted, the remaining rows have
        // signs (-,-), (+,+) and (-,+) on membership and c4 = c1.
        // They force c4 = c1 and negative membership at c1.
        for unit in ["c4 = c1", "not m0(m1(c3, c0), c1)"] {
            assert_eq!(checker.evaluate_clause(&Clause::parse(unit)), Some(true));
        }
        // The last fact asserts membership at c4. Congruence closes the
        // branch even before the repeated copy is inserted.
        let last = Clause::parse("m4(c4, m1(c5, c0)) != m1(c3, c0) or m0(m1(c3, c0), c4)");
        for _ in 0..2 {
            checker.insert_clause(&last);
            assert!(checker.has_contradiction());
            assert!(checker.check_line(&[Clause::parse("c99")]).is_err());
        }
    }
    fn evidence(clauses: &[&str]) -> Checker {
        let mut checker = Checker::new();
        for text in clauses {
            checker.insert_clause(&Clause::parse(text));
        }
        checker
    }
    #[test]
    fn ground_resolution_closes_only_the_supported_branches() {
        let mut c = Checker::new();
        c.insert_clause(&Clause::parse("c0 or c1"));
        c.insert_clause(&Clause::parse("not c0 or not c1"));
        assert!(c.check_line(&[Clause::parse("c1")]).is_err());
        c.insert_clause(&Clause::parse("not c0 or c1"));
        c.check_line(&[Clause::parse("c1")]).unwrap();
        c.insert_clause(&Clause::parse("not c1"));
        assert!(c.has_contradiction());
        assert!(c.check_line(&[Clause::parse("c2")]).is_err());
    }
    #[test]
    fn partial_predicate_instances_must_use_one_prefix_everywhere() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("x0(g1(x0, x1)) or g2(x0)"));
        for bad in [
            "g0(c0, g1(g0(c0), c2)) or g2(g0(c1))",
            "g0(c0, g1(g0(c1), c2)) or g2(g0(c0))",
            "not g0(c0, g1(g0(c0), c2)) or g2(g0(c0))",
            "g0(c0, g1(g0(c0), c2))",
        ] {
            assert!(checker.check_line(&[Clause::parse(bad)]).is_err(), "{bad}");
        }
        checker
            .check_line(&[Clause::parse("g2(g0(c0)) or g0(c0, g1(g0(c0), c2))")])
            .unwrap();
    }
    #[test]
    fn a_closed_branch_entails_a_claim_but_cannot_supply_arbitrary_proof_lines() {
        let mut checker = Checker::new();
        let other = Clause::parse("c1");
        assert!(!checker.check_clause(&other));
        checker.insert_clause(&Clause::impossible());
        assert!(checker.check_clause(&other));
        assert_eq!(checker.evaluate_clause(&other), None);
        assert!(checker.check_line(&[other]).is_err());
        let p = Project::new_mock();
        let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let symbols = crate::kernel::kernel_context::KernelContext::new();
        let mut proof = crate::concrete_proof::ConcreteProof {
            direct: vec![],
            indirect: vec![],
        };
        checker
            .check_direct(&proof, &p, &bindings, &symbols, &AcornValue::Bool(true))
            .unwrap();
        assert!(checker
            .check_direct(&proof, &p, &bindings, &symbols, &AcornValue::Bool(false))
            .is_err());
        proof.direct.push("false".into());
        assert!(checker
            .check_direct(&proof, &p, &bindings, &symbols, &AcornValue::Bool(true))
            .is_err());
    }
    #[test]
    fn a_source_disjunction_must_match_before_simplification() {
        let project = Project::new_mock();
        let mut bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        bindings.add_unqualified_constant("flag", vec![], AcornType::Bool, None, String::new());
        let mut symbols = crate::kernel::kernel_context::KernelContext::new();
        let value = Checker::evaluate_source("flag", &project, &bindings).unwrap();
        symbols.term_from_value(&value, true).unwrap();
        let premises = symbols.clone();
        let mut scope = Cow::Borrowed(&bindings);
        let mut checker = Checker::new();
        let rule = AcornValue::forall(
            vec![AcornType::Bool; 2],
            AcornValue::or(
                AcornValue::Variable(0, AcornType::Bool),
                AcornValue::Variable(1, AcornType::Bool),
            ),
        );
        checker.insert_clause(&symbols.clause_from_value(&rule).unwrap());
        checker
            .check_code(
                "flag or flag",
                &project,
                &mut scope,
                &premises,
                &mut symbols,
            )
            .unwrap();
        assert!(checker.check_clause(&symbols.clause_from_value(&value).unwrap()));
    }
    #[test]
    fn checking_an_ordinary_claim_cannot_allocate_a_new_constant() {
        let project = Project::new_mock();
        let mut bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        bindings.add_unqualified_constant("unknown", vec![], AcornType::Bool, None, String::new());
        let mut scope = Cow::Borrowed(&bindings);
        let n = crate::kernel::kernel_context::KernelContext::new();
        let mut scratch = n.clone();
        let mut checker = Checker::new();
        assert!(matches!(
            checker.check_code("unknown", &project, &mut scope, &n, &mut scratch),
            Err(CheckError::Normalization(_))
        ));
        assert_eq!(checker.next, 0);
    }
    #[test]
    fn specialization_may_repeat_a_disjunct_without_proving_either_side_alone() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("not c1(x0,x1) or not c1(x1,x0)"));
        let a = Clause::parse("not c1(c2,c2)").literals.pop().unwrap();
        let repeated = Clause {
            literals: vec![a.clone(), a.clone()],
        };
        let wrong = Clause::parse("not c1(c2,c3)");
        assert!(checker.check_line(&[wrong]).is_err());
        checker.check_line(&[repeated]).unwrap();
        assert!(checker.check_clause(&Clause::new(vec![a])));
    }
    #[test]
    fn injectivity_preserves_the_other_alternatives() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c4(c1) != c4(c2) or c3"));
        assert!(!checker.check_clause(&Clause::parse("c1 != c2")));
        assert!(checker.check_clause(&Clause::parse("c1 != c2 or c3")));
        checker.insert_clause(&Clause::parse("not c3"));
        assert!(checker.check_clause(&Clause::parse("c1 != c2")));
        let mut reversed = Checker::new();
        reversed.insert_clause(&Clause::parse("c4(c1, c2) != c4(c2, c1)"));
        assert!(reversed.check_clause(&Clause::parse("c1 != c2")));

        let mut separate = Checker::new();
        separate.insert_clause(&Clause::parse("c4(c1, c2) != c4(c2, c5)"));
        assert!(!separate.check_clause(&Clause::parse("c2 != c5")));
        assert!(!separate.check_clause(&Clause::parse("c1 != c2")));
    }
    #[test]
    fn a_vacuous_witness_cannot_establish_falsity() {
        let project = Project::new_mock();
        let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut checker = Checker::new();
        let mut scope = Cow::Borrowed(&bindings);
        let mut n = crate::kernel::kernel_context::KernelContext::new();
        let initial = n.clone();
        assert!(checker
            .check_code(
                "let invented: Bool satisfy { false }",
                &project,
                &mut scope,
                &initial,
                &mut n
            )
            .is_err());
        assert!(!scope.name_in_use("invented"));
        let result = checker.check_code(
            "let invented: Bool satisfy { true }",
            &project,
            &mut scope,
            &initial,
            &mut n,
        );
        assert!(result.is_err());
        assert!(!scope.name_in_use("invented"));
        assert!(matches!(scope, Cow::Borrowed(_)));
        assert!(!checker.has_contradiction());
        assert!(checker
            .check_code("not invented", &project, &mut scope, &initial, &mut n)
            .is_err());
    }
    #[test]
    fn a_partial_disjunction_requires_evidence_for_every_removal() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c0 or c1 or c2"));
        let remaining = Clause::parse("c0 or c1");
        assert!(checker
            .check_line(std::slice::from_ref(&remaining))
            .is_err());
        checker.insert_clause(&Clause::parse("not c2"));
        checker.check_line(&[remaining]).unwrap();
        assert!(checker.check_line(&[Clause::parse("c0")]).is_err());
    }
    #[test]
    fn a_factored_instance_names_the_factoring_step() {
        let mut checker = Checker::seed(&[], true);
        checker.insert_clause(&Clause::parse("c3(x0) = c1 or c3(x0) = c2"));
        checker
            .check_line(&[Clause::parse("c2 != c1 or c3(c0) = c1")])
            .unwrap();
        assert_eq!(checker.last_reason, Some(StepReason::EqualityFactoring(0)));
    }

    #[test]
    fn specialize_a_factored_universal_premise() {
        let mut checker = Checker::new();
        let premise = Clause::parse("c3(x0) = c1 or c3(x0) = c2");
        checker.insert_clause(&premise);
        checker
            .check_line(&[Clause::parse("c2 != c1 or c3(c0) = c1")])
            .unwrap();
        assert!(!checker.has_contradiction());
    }
    #[test]
    fn check_factors_without_assuming_either_alternative() {
        let mut checker = Checker::new();
        let premise = Clause::parse("c3 = c1 or c3 = c2");
        checker.insert_clause(&premise);
        let factor = Clause::parse("c2 != c1 or c3 = c1");
        assert!(checker.check_clause(&factor));
        checker.check_line(&[factor]).unwrap();
        assert!(checker.check_line(&[Clause::parse("c3 = c1")]).is_err());
        assert!(checker
            .check_line(&[Clause::parse("c2 != c1 or c3 = c0")])
            .is_err());
        assert!(!checker.has_contradiction());
    }
    #[test]
    fn separate_existentials_do_not_supply_a_shared_witness() {
        let mut project = Project::new_mock();
        project.mock(
            "/mock/main.ac",
            r#"
            type Elem: axiom
            let f: Elem -> Bool = axiom
            let g: Elem -> Bool = axiom
            axiom first { exists(x: Elem) { f(x) } }
            axiom second { exists(x: Elem) { g(x) } }
            theorem goal { exists(x: Elem) { f(x) and g(x) } }
        "#,
        );
        let module = project.expect_ok("main");
        let node = project
            .get_env_by_id(module)
            .unwrap()
            .get_node_by_name("goal");
        let proof = crate::concrete_proof::ConcreteProof {
            direct: vec![],
            indirect: vec![],
        };
        assert!(matches!(
            Checker::check_proof(&project, &node, &proof),
            Err(CheckError::Unproved(_))
        ));
    }
    #[test]
    fn a_scratch_witness_never_authorizes_a_declaration() {
        let mut c = Checker::new();
        let p = Project::new_mock();
        let b = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut scope = Cow::Borrowed(&b);
        let facts = crate::kernel::kernel_context::KernelContext::new();
        let mut scratch = facts.clone();
        scratch
            .normalize_value(
                &AcornValue::exists(
                    vec![AcornType::Bool],
                    AcornValue::Variable(0, AcornType::Bool),
                ),
                true,
            )
            .unwrap();
        let error = c
            .check_code(
                "let picked: Bool satisfy { picked }",
                &p,
                &mut scope,
                &facts,
                &mut scratch,
            )
            .unwrap_err();
        assert!(
            matches!(error,CheckError::Unproved(reason) if reason.contains("no matching existential premise") && reason.contains("let picked: Bool satisfy { picked }"))
        );
        assert!(!scope.name_in_use("picked"));
        assert_eq!(c.next, 0);
    }
    #[test]
    fn declaration_conditions_reuse_the_original_witness_in_local_scope() {
        let mut c = Checker::new();
        let p = Project::new_mock();
        let b = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut n = crate::kernel::kernel_context::KernelContext::new();
        n.normalize_value(
            &AcornValue::exists(
                vec![AcornType::Bool],
                AcornValue::Variable(0, AcornType::Bool),
            ),
            true,
        )
        .unwrap();
        let mut scope = Cow::Borrowed(&b);
        c.check_code(
            "let picked: Bool satisfy { picked }",
            &p,
            &mut scope,
            &n.clone(),
            &mut n,
        )
        .unwrap();
        let expr = crate::expression::Expression::parse_value_string("picked").unwrap();
        assert!(matches!(
            Certificate::evaluate_claim(&expr, &p, &scope),
            Ok(AcornValue::Constant(c)) if c.global_name().synthetic_id()==Some(0)
        ));
        assert!(Certificate::evaluate_claim(&expr, &p, &b).is_err());
        let input = n.clone();
        c.check_code("picked", &p, &mut scope, &input, &mut n)
            .unwrap();
        assert!(c
            .check_code("not picked", &p, &mut scope, &input, &mut n)
            .is_err());
    }
    #[test]
    fn a_witness_group_keeps_the_declared_order_across_claims() {
        let mut checker = Checker::new();
        let project = Project::new_mock();
        let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut symbols = crate::kernel::kernel_context::KernelContext::new();
        let b = AcornType::Bool;
        let condition = AcornValue::and(
            AcornValue::Variable(0, b.clone()),
            AcornValue::Variable(1, b.clone()).negate(),
        );
        symbols
            .normalize_value(&AcornValue::exists(vec![b.clone(), b], condition), true)
            .unwrap();
        let premises = symbols.clone();
        let mut scope = Cow::Borrowed(&bindings);
        checker
            .check_code(
                "let (first: Bool, second: Bool) satisfy { first and not second }",
                &project,
                &mut scope,
                &premises,
                &mut symbols,
            )
            .unwrap();
        for (name, id) in [("first", 0), ("second", 1)] {
            let expr = crate::expression::Expression::parse_value_string(name).unwrap();
            let value = Certificate::evaluate_claim(&expr, &project, &scope).unwrap();
            assert_eq!(
                value.simple_constant_name().unwrap().synthetic_id(),
                Some(id)
            );
            assert!(!bindings.name_in_use(name));
        }
        checker
            .check_code(
                "first and not second",
                &project,
                &mut scope,
                &premises,
                &mut symbols,
            )
            .unwrap();
        assert!(checker
            .check_code("second", &project, &mut scope, &premises, &mut symbols)
            .is_err());
    }

    #[test]
    fn a_vacuous_choice_cannot_change_the_private_scope() {
        let mut c = Checker::new();
        let p = Project::new_mock();
        let b = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut n = crate::kernel::kernel_context::KernelContext::new();
        let mut scope = Cow::Borrowed(&b);
        assert!(c
            .check_code(
                "let s: Bool satisfy { s }",
                &p,
                &mut scope,
                &n.clone(),
                &mut n
            )
            .is_err());
        assert!(matches!(scope, Cow::Borrowed(_)));
        let result = c.check_code(
            "let s: Bool satisfy { true }",
            &p,
            &mut scope,
            &n.clone(),
            &mut n,
        );
        assert!(result.is_err());
        assert!(!scope.name_in_use("s"));
        assert!(matches!(scope, Cow::Borrowed(_)));
        assert!(c
            .check_code("s", &p, &mut scope, &n.clone(), &mut n)
            .is_err());
        assert!(c
            .check_code("not s", &p, &mut scope, &n.clone(), &mut n)
            .is_err());
    }
    #[test]
    fn witness_conditions_use_their_declared_names_and_types() {
        use crate::statement::{Statement, StatementInfo};
        let project = Project::new_mock();
        let mut bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        bindings.add_arbitrary_type("T");
        let mut n = crate::kernel::kernel_context::KernelContext::new();
        let b = AcornType::Bool;
        n.normalize_value(
            &AcornValue::exists(vec![b.clone()], AcornValue::Variable(0, b)),
            true,
        )
        .unwrap();
        let check = |code: &str| {
            let StatementInfo::VariableSatisfy(decl) =
                Statement::parse_str_with_options(code, true)
                    .unwrap()
                    .statement
            else {
                panic!()
            };
            Certificate::witness_declaration(&decl, &project, &bindings, &n).map(|(names, _)| names)
        };
        assert_eq!(
            check("let chosen: Bool satisfy { chosen }").unwrap()[0].0,
            "chosen"
        );
        assert!(check("let chosen: T satisfy { true }").is_err());
        assert!(check("let (a: Bool, b: T) satisfy { true }").is_err());
        assert!(check("let (a: Bool, b: Bool) satisfy { true }").is_err());
        assert!(check("let chosen: Bool satisfy { true }").is_err());
        assert!(check("let chosen: Bool satisfy { not chosen }").is_err());
        assert!(check("let chosen: Bool satisfy { absent }").is_err());
        assert!(check("let (x: Bool, x: Bool) satisfy { x }").is_err());
        assert!(check("let (x: Bool, y: Bool) satisfy { x }").is_err());
        assert!(!bindings.name_in_use("chosen"));
    }
    #[test]
    fn proof_statements_cannot_introduce_axioms() {
        let mut c = Checker::new();
        let p = Project::new_mock();
        let b = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut n = crate::kernel::kernel_context::KernelContext::new();
        let mut scope = Cow::Borrowed(&b);
        for text in [
            "true\nfalse",
            "axiom made_up { true }",
            "let a: Bool = axiom",
            "true }",
            "",
        ] {
            assert!(
                c.check_code(text, &p, &mut scope, &n.clone(), &mut n)
                    .is_err(),
                "{text}"
            );
        }
        c.check_code("true", &p, &mut scope, &n.clone(), &mut n)
            .unwrap();
        assert!(matches!(scope, Cow::Borrowed(_)));
        assert_eq!(c.next, 0);
    }
    #[test]
    fn explanation_orders_dependencies_before_the_checked_statement() {
        let mut checker = Checker::seed(&[], true);
        let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let normalizer = crate::kernel::kernel_context::KernelContext::new();
        checker.clauses = Some(Arc::new(vec![Clause::impossible(), Clause::impossible()]));
        checker.reasons = Some(Arc::new(vec![
            StepReason::PreviousClaim,
            StepReason::Injectivity(0),
        ]));
        let mut steps = Vec::new();
        checker.append_explanation(
            &mut steps,
            "claim",
            StepReason::EqualityResolution(1),
            &normalizer,
            &bindings,
        );
        assert_eq!(steps.len(), 3);
        assert_eq!(steps[0].reason, StepReason::PreviousClaim);
        assert_eq!(steps[1].reason, StepReason::Injectivity(0));
        assert_eq!(steps[2].statement, "claim");
    }

    #[test]
    fn resolution_records_its_own_parent() {
        let mut checker = Checker::seed(&[], true);
        checker.insert_clause(&Clause::parse("x0 != x1 or c2(x0,x1)"));
        checker.check_line(&[Clause::parse("c2(c3,c3)")]).unwrap();
        assert_eq!(checker.last_reason, Some(StepReason::EqualityResolution(0)));
    }
    #[test]
    fn resolution_accepts_only_instances_of_the_unified_diagonal() {
        let mut c = Checker::new();
        let rule = Clause::parse("c1(x0) != c1(x1) or c2(x0,x1)");
        c.insert_clause(&rule);
        assert!(c.check_clause(&Clause::parse("c2(c3,c3)")));
        assert!(!c.check_clause(&Clause::parse("c2(c3,c4)")));
        let count = c.next;
        c.insert_clause(&rule);
        assert_eq!(c.next, count);
        c.insert_clause(&Clause::parse("x0 != c3 or x1 != c4 or c5(x0,x1)"));
        assert!(c.check_clause(&Clause::parse("c5(c3,c4)")));
        assert!(!c.check_clause(&Clause::parse("c5(c4,c3)")));
    }
    #[test]
    fn a_late_conflict_preserves_the_alternative_it_denies() {
        let mut checker = Checker::new();
        for fact in [
            "c1 = c2",
            "c1 = c3 or c2 = c3 or c3 = c4",
            "c1 != c3",
            "c3 != c4",
        ] {
            checker.insert_clause(&Clause::parse(fact));
        }
        assert!(checker.has_contradiction());
        checker.check_line(&[Clause::parse("c2 = c3")]).unwrap();
        checker.check_line(&[Clause::parse("c2 != c3")]).unwrap();
        assert!(checker.check_line(&[Clause::parse("c3 = c5")]).is_err());
    }
    #[test]
    fn a_conflict_justifies_only_the_reduced_alternative() {
        let mut c = Checker::new();
        for text in ["c1 or c2 or c3", "not c1", "not c2", "not c3"] {
            c.insert_clause(&Clause::parse(text));
        }
        assert!(c.has_contradiction());
        c.check_line(&[Clause::parse("c3")]).unwrap();
        assert!(c.check_line(&[Clause::parse("c4")]).is_err());
        assert!(c.check_line(&[Clause::impossible()]).is_err());
    }
    #[test]
    fn a_denied_instance_closes_the_branch_only_with_matching_evidence() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c1(x0,x0)"));
        checker.insert_clause(&Clause::parse("not c1(c2,c2)"));
        assert!(checker.check_line(&[Clause::parse("c1(c2,c3)")]).is_err());
        assert!(!checker.has_contradiction());
        checker.check_line(&[Clause::parse("c1(c2,c2)")]).unwrap();
        assert!(checker.has_contradiction());
    }
    #[test]
    fn indirect_evidence_cannot_be_used_before_the_goal_is_negated() {
        let mut p = Project::new_mock();
        p.mock("/mock/main.ac", "type Elem: axiom\nlet a: Elem = axiom\nlet b: Elem = axiom\nlet f: Elem -> Bool = axiom\naxiom all(x: Elem) { f(x) }\naxiom denied { f(a) implies a != b }\ntheorem goal { a != b }");
        let id = p.expect_ok("main");
        let node = p.get_env_by_id(id).unwrap().get_node_by_name("goal");
        let mut proof = crate::concrete_proof::ConcreteProof {
            direct: vec![],
            indirect: vec!["a = b".into()],
        };
        assert!(Checker::check_proof(&p, &node, &proof).is_err());
        proof.indirect.push("f(a)".into());
        Checker::check_proof(&p, &node, &proof).unwrap();
        proof.direct.push(proof.indirect.remove(0));
        assert!(Checker::check_proof(&p, &node, &proof).is_err());
    }
    #[test]
    fn refutation_needs_a_real_contradiction() {
        let mut c = Checker::new();
        c.insert_clause(&Clause::parse("c0 or c1"));
        assert!(!c
            .with_counterexample(&[Clause::parse("not c0")])
            .has_contradiction());
        for pair in [["not c0", "not c1"], ["not c1", "not c0"]] {
            assert!(c
                .with_counterexample(&pair.map(Clause::parse))
                .has_contradiction());
        }
        assert!(!c.has_contradiction());
    }
    #[test]
    fn counterexample_propagates_only_in_its_own_branch() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c0 or c1"));
        let before = checker.next;
        let branch = checker.with_counterexample(&[Clause::parse("not c0")]);
        assert!(branch.check_clause(&Clause::parse("c1")));
        assert!(!branch.has_contradiction());
        assert_eq!(checker.evaluate_clause(&Clause::parse("c1")), None);
        assert_eq!(checker.next, before);
        assert!(branch.next > before);
    }
    #[test]
    fn refuting_one_part_of_a_counterexample_is_sufficient() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c0"));
        let negated = [Clause::parse("c1"), Clause::parse("not c0")];
        checker.check_negated_goal(&negated).unwrap();
        assert_eq!(checker.evaluate_clause(&negated[0]), None);
        assert!(!checker.has_contradiction());
    }
    #[test]
    fn negated_goal_steps_are_never_premises() {
        let mut step = crate::proof_step::ProofStep::mock("c0");
        let crate::proof_step::Rule::Assumption(info) = &mut step.rule else {
            panic!("expected an assumption")
        };
        info.source.source_type = crate::source::SourceType::NegatedGoal;
        let checker = Checker::from_assumptions(&[step]);
        assert_eq!(checker.evaluate_clause(&Clause::parse("c0")), None);
        assert_eq!(checker.next, 0);
    }
    #[test]
    fn direct_goals_cannot_assume_or_discard_an_unknown_domain() {
        for (source, valid) in [
            ("theorem goal[T] { exists(x: T) { true } }", false),
            ("theorem goal[T] { exists(x: T) { x = x } }", false),
            ("theorem goal[T] { exists(x: T, y: T) { x = y } }", false),
            ("let pair[T]: (T, T) -> Bool = axiom\ntheorem goal[T] { exists(x: T, y: T) { pair(x, y) = pair(y, x) } }", false),
            ("let f[T]: (T, Bool) -> Bool = axiom\ntheorem goal[T] { exists(x: T, y: Bool) { f(x, y) = f(x, true) } }", false),
            ("let f[T]: (T, Bool) -> Bool = axiom\ntheorem goal[T] { exists(x: T, y: Bool, z: Bool) { f(x, y) = f(x, z) } }", false),
            ("let f[T]: (T, Bool) -> Bool = axiom\ntheorem goal[T](t: T) { exists(x: T, y: Bool) { f(x, y) = f(x, true) } }", true),
            ("theorem goal[T] { forall(x: T) { false } }", false),
            ("define pred[T](x: T) -> Bool { axiom }\naxiom all[T](x: T) { pred(x) }\ntheorem goal[T] { exists(y: T) { pred(y) } }", false),
            ("theorem goal[T](z: T) { exists(x: T) { true } }", true),
            ("theorem goal { exists(x: Bool) { true } }", true),
        ] {
            let mut p = Project::new_mock();
            p.mock("/mock/main.ac", source);
            let id = p.expect_ok("main");
            let node = p.get_env_by_id(id).unwrap().get_node_by_name("goal");
            let empty = crate::concrete_proof::ConcreteProof {direct:vec![],indirect:vec![]};
            let cert = crate::certificate::Certificate::new("goal".into(),Some(vec![]));
            for result in [Checker::check_proof(&p, &node, &empty), Checker::check_cert(&p, &node, &cert)] {
                if valid {
                    result.unwrap();
                } else {
                    assert!(matches!(result, Err(CheckError::Unproved(_))), "{source}: {result:?}");
                }
            }
        }
    }
    #[test]
    fn positive_goal_requires_all_conjuncts() {
        let mut p = Project::new_mock();
        p.mock("/mock/main.ac", "let a: Bool = axiom\nlet b: Bool = axiom\naxiom known { a }\ntheorem partial { a and b }");
        let id = p.expect_ok("main");
        let node = p.get_env_by_id(id).unwrap().get_node_by_name("partial");
        let empty = crate::concrete_proof::ConcreteProof {
            direct: vec![],
            indirect: vec![],
        };
        assert!(matches!(
            Checker::check_proof(&p, &node, &empty),
            Err(CheckError::Unproved(_))
        ));
    }
    #[test]
    fn specialization_requires_one_substitution_for_the_entire_line() {
        let mut c = Checker::new();
        c.insert_clause(&Clause::parse("not c0(x0) or c1(x0)"));
        for text in ["c1(c2)", "not c0(c2) or c1(c3)", "c0(c2) or c1(c2)"] {
            assert_eq!(c.evaluate_clause(&Clause::parse(text)), None);
        }
        c.check_line(&[Clause::parse("not c0(c2) or c1(c2)")])
            .unwrap();
        c.insert_clause(&Clause::parse("c0(c2)"));
        assert!(c.check_clause(&Clause::parse("c1(c2)")));
        assert!(!c.check_clause(&Clause::parse("c1(c3)")));
    }
    use super::*;
    #[test]
    fn transitive_equalities_include_function_congruence() {
        let mut checker = Checker::new();
        for text in ["c0 = c1", "c1 = c2", "c3(c0) = c4", "c3(c2) = c5"] {
            checker.insert_clause(&Clause::parse(text));
        }
        assert!(checker.check_clause(&Clause::parse("c0 = c2")));
        assert!(checker.check_clause(&Clause::parse("c4 = c5")));
        assert!(!checker.check_clause(&Clause::parse("c4 != c5")));
    }

    #[test]
    fn explanation_indices_only_advance_for_admitted_clauses() {
        let mut checker = Checker::seed(&[], true);
        let premise = Clause::parse("c0(x0)");
        checker.insert_with_reason(&premise, Some(StepReason::PreviousClaim));
        checker.insert_clause(&premise);
        checker.insert_clause(&Clause::parse("c1"));
        assert_eq!(checker.next, 2);
        assert_eq!(
            checker.reasons.as_deref().unwrap().as_slice(),
            [StepReason::PreviousClaim, StepReason::Simplification]
        );
        assert_eq!(
            checker.clauses.as_deref().unwrap().as_slice(),
            [premise, Clause::parse("c1")]
        );
        assert!(Checker::new().reasons.is_none());
        assert!(Checker::new().clauses.is_none());
    }

    #[test]
    fn goal_local_patterns_do_not_copy_or_mutate_the_prefix_index() {
        let mut prefix = Checker::new();
        let pattern = Clause::parse("c1(x0)");
        prefix.insert_clause(&pattern);
        let mut local = prefix.fork_for_goal();
        local.insert_clause(&pattern);
        assert_eq!(local.next, prefix.next);
        local.insert_clause(&Clause::parse("c2(x0)"));
        assert_eq!(local.next, prefix.next + 1);
        assert!(Arc::ptr_eq(
            &prefix.generalizations,
            &local.inherited.as_ref().unwrap().0
        ));
        assert!(local.check_clause(&Clause::parse("c1(c0)")));
        assert!(local.check_clause(&Clause::parse("c2(c0)")));
        assert!(!prefix.check_clause(&Clause::parse("c2(c0)")));
    }

    #[test]
    fn patterns_stay_out_of_the_ground_graph() {
        let checker = Checker::new();
        let mut branch = checker.clone();
        let generic = Clause::parse("c0(x0)");
        assert!(Arc::ptr_eq(
            &checker.generalizations,
            &branch.generalizations
        ));
        assert!(branch.insert_clause(&generic));
        assert!(!Arc::ptr_eq(
            &checker.generalizations,
            &branch.generalizations
        ));
        assert!(!branch.check_clause(&generic));
        let instance = Clause::parse("c0(c1)");
        assert_eq!(
            branch.generalizations.find_generalization(instance.clone()),
            Some(0)
        );
        assert_eq!(branch.graph.evaluate_clause(&instance), None);
        assert_eq!(checker.generalizations.find_generalization(instance), None);
        assert_eq!(branch.next, 1);
    }

    #[test]
    fn a_counterfactual_step_is_not_a_premise() {
        let mut step = crate::proof_step::ProofStep::mock("c0");
        step.truthiness = crate::proof_step::Truthiness::Counterfactual;
        let checker = Checker::from_assumptions(std::slice::from_ref(&step));
        assert!(!checker.check_clause(&step.clause));
    }

    #[test]
    fn contradictory_assumptions_and_empty_clauses_close_the_branch() {
        let mut original = Checker::new();
        original.insert_clause(&Clause::parse("c0 = c1"));
        for last in [Clause::impossible(), Clause::parse("c0 != c1")] {
            let mut branch = original.clone();
            branch.insert_clause(&last);
            assert!(branch.has_contradiction());
        }
        assert!(!original.has_contradiction());
    }

    #[test]
    fn source_errors_preserve_parse_and_type_diagnostics() {
        let project = Project::new_mock();
        let mut env = crate::environment::Environment::new_test();
        env.add("type Foo: axiom");
        env.add("let item: Foo = axiom");
        assert!(Checker::evaluate_source("item = item", &project, &env.bindings).is_ok());
        for input in ["item", "missing", "item ="] {
            assert!(
                matches!(Checker::evaluate_source(input,&project,&env.bindings),Err(CheckError::Source(message)) if !message.is_empty())
            );
        }
    }

    #[test]
    fn distinguish_trivial_false_and_malformed_lines() {
        let project = Project::new_mock();
        let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut n = crate::kernel::kernel_context::KernelContext::new();
        let mut parse = |code: &str| Checker::normalize_line(code, &project, &bindings, &mut n);
        assert!(parse("true").unwrap().is_empty());
        assert_eq!(parse("false").unwrap(), vec![Clause::impossible()]);
        assert!(parse("unresolved").is_err());
    }

    #[test]
    fn evaluation_distinguishes_false_from_absent_evidence() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c0 = c1"));
        assert_eq!(
            checker.evaluate_clause(&Clause::parse("c0 = c1")),
            Some(true)
        );
        assert_eq!(
            checker.evaluate_clause(&Clause::parse("c0 != c1")),
            Some(false)
        );
        assert_eq!(checker.evaluate_clause(&Clause::parse("c0 != c2")), None);
        assert_eq!(checker.evaluate_clause(&Clause::parse("c0 = x0")), None);
        assert_eq!(checker.evaluate_clause(&Clause::impossible()), Some(false));
    }

    #[test]
    fn one_unknown_conjunct_rejects_the_line_without_adding_evidence() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c0 = c1"));
        let congruent = Clause::parse("c2(c0) = c2(c1)");
        let unknown = Clause::parse("c1 = c3");
        assert!(checker
            .check_line(&[congruent.clone(), unknown.clone()])
            .is_err());
        assert_eq!(checker.next, 1);
        assert_eq!(checker.evaluate_clause(&unknown), None);
        checker.check_line(&[congruent]).unwrap();
        assert_eq!(checker.next, 2);
        assert!(checker.check_line(&[Clause::parse("c0 != c1")]).is_err());
        assert!(!checker.has_contradiction());
    }

    #[test]
    fn goal_check_needs_a_refuted_alternative() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c0 = c1"));
        let unknown = Clause::parse("c0 != c2");
        assert!(checker.check_negated_goal(&[]).is_err());
        assert!(checker
            .check_negated_goal(std::slice::from_ref(&unknown))
            .is_err());
        assert!(checker
            .check_negated_goal(&[Clause::parse("c0 = c1")])
            .is_err());
        checker
            .check_negated_goal(&[unknown, Clause::parse("c0 != c1")])
            .unwrap();
    }

    #[test]
    fn failed_attempts_and_indirect_lines_cannot_supply_premises() {
        let project = Project::new_mock();
        let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let n = crate::kernel::kernel_context::KernelContext::new();
        let checker = Checker::new();
        let mut proof = crate::concrete_proof::ConcreteProof {
            direct: vec!["false".into()],
            indirect: vec![],
        };
        let attempt = |proof: &crate::concrete_proof::ConcreteProof| {
            checker.check_direct(proof, &project, &bindings, &n, &AcornValue::Bool(false))
        };
        assert!(matches!(attempt(&proof), Err(CheckError::Unproved(_))));
        proof.direct = vec!["true".into()];
        proof.indirect = vec!["false".into()];
        assert!(matches!(attempt(&proof), Err(CheckError::Unsupported(_))));
        proof.indirect.clear();
        attempt(&proof).unwrap();
        assert!(!checker.has_contradiction());
    }

    #[test]
    fn requires_a_known_ground_fact() {
        let mut checker = Checker::new();
        let fact = Clause::parse("c0 = c1");
        assert!(!checker.check_clause(&fact));
        assert!(checker.insert_clause(&fact));
        assert!(checker.check_clause(&fact));
        assert!(!checker.check_clause(&Clause::parse("c0 = c2")));
    }
}

#[test]
fn proof_context_excludes_later_facts_and_the_goal_itself() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "let p: Bool = axiom\ntheorem goal { p }\naxiom later { p }",
    );
    let module = project.expect_ok("main");
    let node = project
        .get_env_by_id(module)
        .unwrap()
        .get_node_by_name("goal");
    let mut proof = crate::concrete_proof::ConcreteProof {
        direct: vec![],
        indirect: vec![],
    };
    assert!(matches!(
        Checker::check_proof(&project, &node, &proof),
        Err(CheckError::Unproved(_))
    ));
    proof.direct.push("p".into());
    assert!(matches!(
        Checker::check_proof(&project, &node, &proof),
        Err(CheckError::Unproved(_))
    ));
    proof.direct = vec!["later".into()];
    assert!(Checker::check_proof(&project, &node, &proof).is_err());
}

#[test]
fn check_each_direct_line_before_the_goal() {
    use crate::concrete_proof::ConcreteProof;
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        r#"
        type Elem: axiom
        let a: Elem = axiom
        let b: Elem = axiom
        let c: Elem = axiom
        let d: Elem = axiom
        axiom ab { a = b }
        axiom bc { b = c }
        theorem goal { a = c }
    "#,
    );
    let module = project.expect_ok("main");
    let node = project
        .get_env_by_id(module)
        .unwrap()
        .get_node_by_name("goal");
    let mut proof = ConcreteProof {
        direct: vec!["a = b".into(), "a = c".into()],
        indirect: vec![],
    };
    Checker::check_proof(&project, &node, &proof).unwrap();
    for bad in ["a = d", "a != c", "a = a\nfalse", "a", "unknown", "false"] {
        proof.direct[1] = bad.into();
        assert!(
            Checker::check_proof(&project, &node, &proof).is_err(),
            "{bad}"
        );
    }
    proof.direct.clear();
    Checker::check_proof(&project, &node, &proof).unwrap();
    // d is in the source environment but absent from all proof premises.
    proof.indirect.push("a = d".into());
    assert!(matches!(
        Checker::check_proof(&project, &node, &proof),
        Err(CheckError::Normalization(message)) if message.contains("unrecognized constant")
    ));
    // The negation of the goal is admissible on this branch, so use
    // an unrelated claim in a direct step to test missing evidence.
    proof.indirect.clear();
    proof.direct.push("a != c".into());
    assert!(matches!(
        Checker::check_proof(&project, &node, &proof),
        Err(CheckError::Unproved(_))
    ));
    proof.direct.clear();
    proof.indirect.push("bad input".into());
    assert!(matches!(
        Checker::check_proof(&project, &node, &proof),
        Err(CheckError::Source(_))
    ));
}

#[test]
fn an_induction_predicate_is_not_a_proof_of_its_own_application() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "type Item: axiom\nlet p: Item -> Bool = axiom\ntheorem goal(x: Item) { p(x) }",
    );
    let module = project.expect_ok("main");
    let node = project
        .get_env_by_id(module)
        .unwrap()
        .get_node_by_name("goal");
    for claim in ["goal(x)", "p(x)"] {
        let proof = crate::concrete_proof::ConcreteProof {
            direct: vec![claim.into()],
            indirect: vec![],
        };
        assert!(matches!(
            Checker::check_proof(&project, &node, &proof),
            Err(CheckError::Unproved(_))
        ));
        assert!(Checker::check_refutation(&project, &node, &[claim.into()]).is_err());
    }
    assert!(Checker::check_refutation(&project, &node, &[]).is_err());
}

#[cfg(test)]
#[test]
fn explanations_require_the_complete_proof_and_preserve_specialization_sources() {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "type Elem: axiom\nlet a: Elem = axiom\nlet p: Elem -> Bool = axiom\naxiom all(x:Elem) { p(x) }\ntheorem target { p(a) }");
    let id = project.expect_ok("main");
    let node = project
        .get_env_by_id(id)
        .unwrap()
        .get_node_by_name("target");
    let mut cert = Certificate::new("target".into(), Some(vec!["p(a)".into()]));
    let history = Checker::explain_certificate(&project, &node, &cert).unwrap();
    assert_eq!(history.len(), 1);
    assert_eq!(history[0].statement, "p(a)");
    assert!(
        matches!(&history[0].reason,StepReason::Assumption(source) if source.range.start.line==3)
    );
    cert.proof.as_mut().unwrap().push("p(a)".into());
    let repeated = Checker::explain_certificate(&project, &node, &cert).unwrap();
    assert_eq!(repeated[1].reason, StepReason::PreviousClaim);
    cert.proof.as_mut().unwrap().push("unbound".into());
    assert!(Checker::explain_certificate(&project, &node, &cert).is_err());
}

#[cfg(test)]
#[test]
fn a_witness_explanation_uses_its_existential_premise() {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac","type Elem: axiom\nlet p: Elem -> Bool = axiom\naxiom some { exists(x: Elem) { p(x) } }\ntheorem target { exists(x: Elem) { p(x) } }");
    let id = project.expect_ok("main");
    let node = project
        .get_env_by_id(id)
        .unwrap()
        .get_node_by_name("target");
    let cert = Certificate::new(
        "target".into(),
        Some(vec![
            "let y: Elem satisfy { p(y) }".into(),
            "not p(y)".into(),
        ]),
    );
    let history = Checker::explain_certificate(&project, &node, &cert).unwrap();
    assert!(
        matches!(&history[0].reason,StepReason::WitnessIntroduction(source) if source.range.start.line==2)
    );
}

impl Checker {
    /// Checked ingress for kernel clauses supplied with a separate declaration environment.
    pub fn insert_clause_in(
        &mut self,
        c: &Clause,
        local: &crate::kernel::local_context::LocalContext,
        kernel: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<bool, &'static str> {
        c.validate_in(local, kernel)?;
        Ok(self.insert_clause(c))
    }
    pub fn check_clause_in(
        &self,
        c: &Clause,
        local: &crate::kernel::local_context::LocalContext,
        kernel: &crate::kernel::kernel_context::KernelContext,
    ) -> Result<bool, &'static str> {
        c.validate_in(local, kernel)?;
        Ok(self.check_clause(c))
    }
}
#[test]
fn invalid_declarations_cannot_add_checker_evidence() {
    let mut checker = Checker::new();
    let k = crate::kernel::kernel_context::KernelContext::new();
    let l = crate::kernel::local_context::LocalContext::empty();
    let q = Clause::parse("c0 = c1");
    assert!(checker.insert_clause_in(&q, &l, &k).is_err());
    assert!(checker.check_clause_in(&q, &l, &k).is_err());
    assert!(!checker.check_clause(&q));
}

#[test]
fn checked_generalizations_share_a_binding_across_the_whole_equation() {
    use crate::{
        acorn_type::AcornType,
        kernel::{kernel_context::KernelContext, local_context::LocalContext},
    };
    let f = AcornType::new_functional(vec![AcornType::Bool], AcornType::Bool);
    let (k, _) = KernelContext::test_constants(&[f, AcornType::Bool, AcornType::Bool], true);
    let local = LocalContext::new(vec![crate::term::BOOL]);
    let ground = LocalContext::empty();
    let c = |s| Clause::parse_with_context(s, &local, &k).unwrap();
    let mut checker = Checker::new();
    checker
        .insert_clause_in(&c("c0(x0) = x0"), &local, &k)
        .unwrap();
    assert!(checker
        .check_clause_in(&c("c0(c1) = c1"), &ground, &k)
        .unwrap());
    assert!(!checker
        .check_clause_in(&c("c0(c1) = c2"), &ground, &k)
        .unwrap());
    assert!(checker
        .check_clause_in(&c("c0(x0) = x0"), &ground, &k)
        .is_err());
}

#[cfg(test)]
#[test]
fn typed_checker_cannot_derive_false_by_eliminating_an_empty_type() {
    use crate::{
        acorn_type::{AcornType, TypeParam},
        atom::Atom,
        literal::Literal,
        term::Term,
        type_store::TypeStore,
    };
    let mut store = TypeStore::new();
    let ty = store.add_type(&AcornType::Arbitrary(TypeParam::unconstrained("T")));
    let x = Term::atom(ty, Atom::Variable(0));
    let y = Term::atom(ty, Atom::Variable(1));
    let raw = Clause {
        literals: vec![Literal::new(false, x.clone(), x.clone())],
    };
    let mut guard = Checker::new();
    guard.insert_typed(&raw, None, Some(&store));
    assert!(!guard.has_contradiction());
    let clause = Clause::new(vec![Literal::new(false, x, y)]);
    assert_eq!(clause.equality_resolutions().len(), 1);
    let mut checker = Checker::new();
    checker.insert_typed(&clause, None, Some(&store));
    assert!(!checker.check_clause(&Clause::new(vec![])));
}

#[cfg(test)]
#[test]
fn refutation_can_eliminate_a_pair_when_the_domain_has_a_point() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "theorem goal[T](z: T) { exists(x: T, y: T) { x = y } }",
    );
    let id = project.expect_ok("main");
    let node = project.get_env_by_id(id).unwrap().get_node_by_name("goal");
    Checker::check_refutation(&project, &node, &[]).unwrap();
}

#[cfg(test)]
#[test]
fn explicit_replay_does_not_distribute_an_implication() {
    let project = Project::new_mock();
    let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
    let mut scope = Cow::Borrowed(&bindings);
    let n = crate::kernel::kernel_context::KernelContext::new();
    let mut checker = Checker::new();
    let error = checker
        .check_code(
            "true implies true",
            &project,
            &mut scope,
            &n,
            &mut n.clone(),
        )
        .unwrap_err();
    assert!(
        matches!(error,CheckError::Normalization(ref why) if why.contains("invalid explicit claim")),
        "{error:?}"
    );
}

#[test]
fn reused_certificate_type_names_cannot_escape_the_line() {
    let project = Project::new_mock();
    let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
    let mut scope = Cow::Borrowed(&bindings);
    let premises = crate::kernel::kernel_context::KernelContext::new();
    let mut symbols = premises.clone();
    let mut checker = Checker::new();
    for text in [
        "function[T](x: T) { true }[Bool](true)",
        "function[T](y: T) { true }[Bool](false)",
    ] {
        checker
            .check_code(text, &project, &mut scope, &premises, &mut symbols)
            .unwrap();
        assert!(scope.get_type_for_typename("T").is_none());
    }
    assert!(checker
        .check_code(
            "let leaked: T satisfy { true }",
            &project,
            &mut scope,
            &premises,
            &mut symbols
        )
        .is_err());
    // An explicit type on an earlier line must not be able to fill
    // a missing formal in a later, partly concrete application.
    assert!(checker
        .check_code(
            "function[T, U](a: T, b: U) { true }[Bool, T](true, false)",
            &project,
            &mut scope,
            &premises,
            &mut symbols
        )
        .is_err());
    assert!(matches!(scope, Cow::Borrowed(_)));
}

#[cfg(test)]
#[test]
fn universal_reduction_requires_a_refuted_ground_alternative() {
    let premise = Clause::parse("not m1(x0, c0) or c1");
    let reduced = Clause::parse("not m1(x0, c0)");
    for (fact, expected) in [("not c1", true), ("c1", false), ("not c2", false)] {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse(fact));
        checker.insert_clause(&premise);
        assert_eq!(checker.indexed.contains(&reduced), expected, "{fact}");
        assert!(checker.indexed.contains(&premise));
    }
}

#[test]
fn replay_reports_the_offending_source_and_keeps_the_error_kind() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "let flag: Bool = axiom\ntheorem goal { flag }",
    );
    let module = project.expect_ok("main");
    let node = project
        .get_env_by_id(module)
        .unwrap()
        .get_node_by_name("goal");
    let error = Checker::check_refutation(&project, &node, &["true".into(), "unknown_fact".into()])
        .unwrap_err();
    assert!(
        matches!(error, CheckError::Source(ref s) if s.contains("indirect line 2") && s.contains("unknown_fact")),
        "{error:?}"
    );
}

#[test]
fn extensionality_discharges_two_independent_inputs_together() {
    let conclusion = Clause::parse("c1 = c2");
    for (source, expected) in [
        ("c1(x0, x1) = c2(x0, x1)", true),
        ("c1(x0, x0) = c2(x0, x0)", false),
        ("c1(x0, x1) = c2(x1, x0)", false),
    ] {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse(source));
        assert_eq!(checker.check_clause(&conclusion), expected, "{source}");
    }
}

#[test]
fn explanations_share_a_frozen_prefix_until_the_branch_changes() {
    let mut base = Checker::seed(&[], true);
    base.insert_clause(&Clause::parse("c1"));
    let mut branch = base.fork_for_goal();
    assert!(Arc::ptr_eq(
        base.clauses.as_ref().unwrap(),
        branch.clauses.as_ref().unwrap()
    ));
    assert!(Arc::ptr_eq(
        base.reasons.as_ref().unwrap(),
        branch.reasons.as_ref().unwrap()
    ));
    branch.insert_clause(&Clause::parse("c2"));
    assert_eq!(base.clauses.unwrap().len(), 1);
    assert_eq!(base.reasons.unwrap().len(), 1);
    assert_eq!(branch.reasons.unwrap().len(), 2);
}

#[test]
fn application_keys_preserve_shared_slots_after_reorientation() {
    let mut checker = Checker::new();
    let mut key =
        Clause::parse("not m1(x0, x1) or m2(x0, x2) != m2(x1, x3) or m3(x1, x0) = m3(x2, x3)");
    key.normalize_var_ids_no_flip();
    let mut stored = key.clone();
    let mut swap = vec![0, 1, 3, 2];
    for lit in &mut stored.literals {
        lit.left.normalize_var_ids(&mut swap);
        lit.right.normalize_var_ids(&mut swap);
    }
    assert_ne!(key, stored);
    Arc::make_mut(&mut checker.indexed).insert(stored);
    let instance =
        Clause::parse("not m1(c0, c1) or m2(c0, c2) != m2(c1, c3) or m3(c1, c0) = m3(c2, c3)");
    let mut different = key.clone();
    different.literals[0].positive = !different.literals[0].positive;
    assert!(checker
        .check_application(different, instance.clone())
        .is_err());
    checker.check_application(key, instance).unwrap();
}

#[test]
fn a_visible_example_adds_no_evidence_to_replay() {
    let mut env = crate::environment::Environment::new_test();
    env.add("type Item: axiom\nlet x: Item = axiom\nlet p: Item -> Bool = axiom");
    let project = Project::new_mock();
    let mut checker = Checker::new();
    let mut scope = std::borrow::Cow::Borrowed(&env.bindings);
    let premises = crate::kernel::kernel_context::KernelContext::new();
    let mut table = premises.clone();
    for text in ["p(x)", "function(u: Item) { p(u) }(x)", "p(absent)"] {
        assert!(checker
            .check_code(text, &project, &mut scope, &premises, &mut table)
            .is_err());
    }
    assert!(!checker.has_contradiction());
    assert_eq!(table.witness_counts(), (0, 0));
}

#[test]
fn an_explicit_constant_function_argument_still_requires_its_premise() {
    let project = Project::new_mock();
    let env = crate::environment::Environment::new_test();
    let code = "function(f: Bool -> Bool, x: Bool) { f(x) }(function(y: Bool) { true }, true)";
    let value = Checker::evaluate_source(code, &project, &env.bindings).unwrap();
    let code = env.bindings.value_to_code(&value).unwrap();
    let mut n = crate::kernel::kernel_context::KernelContext::new();
    n.register_value(&value, crate::symbol_table::NewConstantType::Global)
        .unwrap();
    let (key, _) = n.applied_premise(&value).unwrap().unwrap();
    let mut scope = std::borrow::Cow::Borrowed(&env.bindings);
    let mut checker = Checker::new();
    assert!(checker
        .check_code(&code, &project, &mut scope, &n, &mut n.clone())
        .is_err());
    checker.insert_clause(&key);
    checker
        .check_code(&code, &project, &mut scope, &n, &mut n.clone())
        .unwrap();
}

#[test]
fn only_an_explicit_declaration_can_open_a_witness_premise() {
    let project = Project::new_mock();
    let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
    let mut scope = std::borrow::Cow::Borrowed(&bindings);
    let mut premises = crate::kernel::kernel_context::KernelContext::new();
    let mut checker = Checker::new();
    let code = "choose(x: Bool) { x }";
    assert!(Checker::evaluate_source(code, &project, &bindings).is_err());
    assert!(checker
        .check_code(code, &project, &mut scope, &premises, &mut premises.clone())
        .is_err());
    let value = Checker::evaluate_source("exists(x: Bool) { x }", &project, &bindings).unwrap();
    let clauses = premises.normalize_value(&value, true).unwrap();
    let count = premises.witness_counts();
    assert!(checker
        .check_code(code, &project, &mut scope, &premises, &mut premises.clone())
        .is_err());
    for clause in &clauses {
        checker.insert_clause(clause);
    }
    let result = checker.check_code(code, &project, &mut scope, &premises, &mut premises.clone());
    assert!(result.is_err());
    checker
        .check_code(
            "let y: Bool satisfy { y }",
            &project,
            &mut scope,
            &premises,
            &mut premises.clone(),
        )
        .unwrap();
    checker
        .check_code("y", &project, &mut scope, &premises, &mut premises.clone())
        .unwrap();
    for bad in [
        "choose(x: Bool) { function(y: Bool) { not y }(x) }",
        "choose(x: Bool) { not x }",
        "choose(x: Bool) { true }",
        "choose(x: Bool, y: Bool) { x }",
    ] {
        assert!(checker
            .check_code(bad, &project, &mut scope, &premises, &mut premises.clone())
            .is_err());
    }
    assert_eq!(premises.witness_counts(), count);
}

#[test]
fn a_closed_projection_supplies_no_evidence_for_disequality() {
    let project = Project::new_mock();
    let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
    let mut scope = std::borrow::Cow::Borrowed(&bindings);
    let premises = crate::kernel::kernel_context::KernelContext::new();
    let mut table = premises.clone();
    let mut checker = Checker::new();
    let code = "function(x: Bool) { x } != function(x: Bool) { x }";
    assert!(checker
        .check_code(code, &project, &mut scope, &premises, &mut table)
        .is_err());
    assert_eq!(table.witness_counts(), (0, 0));
    assert_eq!(premises.witness_counts(), (0, 0));
}

#[test]
fn late_ground_facts_can_reduce_an_inherited_universal_without_mutating_it() {
    let mut parent = Checker::new();
    let source = Clause::parse("not m1(x0, c0) or c1");
    parent.insert_clause(&source);
    let key = Clause::parse("not m1(x0, c0)");
    let instance = Clause::parse("not m1(c2, c0)");
    for (fact, ok) in [("c1", false), ("not c2", false), ("not c1", true)] {
        let mut child = parent.fork_for_goal();
        child.insert_clause(&Clause::parse(fact));
        assert_eq!(
            child
                .check_application(key.clone(), instance.clone())
                .is_ok(),
            ok
        );
    }
    assert!(parent.check_application(key, instance).is_err());
    assert!(parent.indexed.contains(&source));
}

#[test]
fn every_removed_ground_alternative_must_be_refuted() {
    let mut checker = Checker::new();
    checker.insert_clause(&Clause::parse("not m1(x0, c0) or c1 or c2"));
    checker.insert_clause(&Clause::parse("not c1"));
    let key = Clause::parse("not m1(x0, c0)");
    let instance = Clause::parse("not m1(c3, c0)");
    assert!(checker
        .check_application(key.clone(), instance.clone())
        .is_err());
    checker.insert_clause(&Clause::parse("not c2"));
    checker.check_application(key, instance).unwrap();
}

#[test]
fn unused_existential_slots_are_required_even_when_the_body_mentions_only_one() {
    let project = Project::new_mock();
    let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
    let mut scope = std::borrow::Cow::Borrowed(&bindings);
    let mut premises = crate::kernel::kernel_context::KernelContext::new();
    let value =
        Checker::evaluate_source("exists(a: Bool, b: Bool) { a }", &project, &bindings).unwrap();
    let clauses = premises.normalize_value(&value, true).unwrap();
    let mut checker = Checker::new();
    for c in &clauses {
        checker.insert_clause(c);
    }
    let mut symbols = premises.clone();
    assert!(checker
        .check_code(
            "let chosen: Bool satisfy { chosen }",
            &project,
            &mut scope,
            &premises,
            &mut symbols
        )
        .is_err());
    checker
        .check_code(
            "let (chosen: Bool, spare: Bool) satisfy { chosen }",
            &project,
            &mut scope,
            &premises,
            &mut symbols,
        )
        .unwrap();
    checker
        .check_code("chosen", &project, &mut scope, &premises, &mut symbols)
        .unwrap();
    assert!(checker
        .check_code("spare", &project, &mut scope, &premises, &mut symbols)
        .is_err());
}

#[test]
fn conjunctive_existential_witness_requires_the_entire_condition() {
    let project = Project::new_mock();
    let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
    let mut scope = std::borrow::Cow::Borrowed(&bindings);
    let mut premises = crate::kernel::kernel_context::KernelContext::new();
    let mut checker = Checker::new();
    let value = Checker::evaluate_source(
        "exists(x: Bool, y: Bool) { x and not y }",
        &project,
        &bindings,
    )
    .unwrap();
    for clause in premises.normalize_value(&value, true).unwrap() {
        checker.insert_clause(&clause);
    }
    let mut symbols = premises.clone();
    let mut check = |code| {
        checker
            .check_code(code, &project, &mut scope, &premises, &mut symbols)
            .map(|_| ())
    };
    assert!(check("let (a: Bool, b: Bool) satisfy { a and b }").is_err());
    check("let (a: Bool, b: Bool) satisfy { a and not b }").unwrap();
}

#[test]
fn repeated_premises_allow_only_the_same_witness_condition() {
    let project = Project::new_mock();
    let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
    let mut scope = std::borrow::Cow::Borrowed(&bindings);
    let mut premises = crate::kernel::kernel_context::KernelContext::new();
    let mut checker = Checker::new();
    let value = Checker::evaluate_source("exists(x: Bool) { x }", &project, &bindings).unwrap();
    let clauses = premises.normalize_value(&value, true).unwrap();
    for clause in &clauses {
        checker.insert_clause(clause);
        checker.insert_clause(clause);
    }
    let mut symbols = premises.clone();
    let mut check = |code| {
        checker
            .check_code(code, &project, &mut scope, &premises, &mut symbols)
            .map(|_| ())
    };
    assert!(check("let y: Bool satisfy { not y }").is_err());
    check("let y: Bool satisfy { y }").unwrap();
    check("y").unwrap();
    assert!(check("not y").is_err());
}

#[test]
fn repeated_inputs_preserve_distinct_branches_and_step_ids() {
    let mut checker = Checker::new();
    for input in ["c0", "not m1(x0, c0) or c1", "c1 or c2"] {
        let row = Clause::parse(input);
        checker.insert_clause(&row);
        let next = checker.next;
        checker.insert_clause(&row);
        assert_eq!(checker.next, next);
        assert!(!checker.has_contradiction());
    }
    checker.insert_clause(&Clause::parse("not c0"));
    assert!(checker.has_contradiction());
}

#[test]
fn missing_witness_identity_cannot_introduce_a_fact() {
    let mut checker = Checker::new();
    let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
    let k = crate::kernel::kernel_context::KernelContext::new();
    for ids in [vec![], vec![0]] {
        assert!(matches!(
            checker.check_step(ParsedStep::Witness { ids }, "", &bindings, &k, &k),
            Err(CheckError::Unproved(_))
        ));
    }
}

#[test]
fn witness_members_cannot_be_reordered_or_truncated_at_admission() {
    let mut checker = Checker::new();
    let project = Project::new_mock();
    let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
    let mut k = crate::kernel::kernel_context::KernelContext::new();
    let value = Checker::evaluate_source(
        "exists(a: Bool, b: Bool) { a and not b }",
        &project,
        &bindings,
    )
    .unwrap();
    k.normalize_value(&value, true).unwrap();
    let group = k.find_exact_synthetic_info(&value).unwrap().unwrap();
    let &[a, b] = group.ids() else {
        panic!("expected two witnesses")
    };
    for ids in [vec![b, a], vec![a], vec![a, a]] {
        assert!(matches!(
            checker.check_step(ParsedStep::Witness { ids }, "", &bindings, &k, &k),
            Err(CheckError::Unproved(_))
        ));
    }
    checker
        .check_step(
            ParsedStep::Witness { ids: vec![a, b] },
            "",
            &bindings,
            &k,
            &k,
        )
        .unwrap();
}
