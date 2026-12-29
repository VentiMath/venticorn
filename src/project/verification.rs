// Modified for Venticorn.
// Builder methods live beside the project so the module graph and cache stay private.
use super::*;
use crate::builder::BuildError;
use crate::prover::ProverMode;
use std::rc::Rc;

// Keep both the failing claim and the final explanation. Full input
// remains available in the debug reproduction command.
fn replay_diagnostic(message: &str) -> String {
    let chars = message.chars().count();
    if chars <= 1024 {
        return message.to_owned();
    }
    let start = message.char_indices().nth(640).unwrap().0;
    let end = message.char_indices().nth(chars - 320).unwrap().0;
    format!(
        "{} … ({} characters omitted) … {}",
        &message[..start],
        chars - 960,
        &message[end..]
    )
}

#[test]
fn long_certificate_errors_retain_both_ends_on_character_boundaries() {
    assert_eq!(replay_diagnostic("unknown argument"), "unknown argument");
    let shown = replay_diagnostic(&format!("claim {} wrong type", "λ".repeat(1400)));
    assert!(
        shown.starts_with("claim λ")
            && shown.ends_with("λ wrong type")
            && shown.chars().count() <= 1024
    );
}

/// Single-quote shell arguments, including apostrophes in source text.
fn replay_argument(value: &str) -> String {
    format!("'{}'", value.replace('\'', r#"'\''"#))
}

/// Bind one build to its project without extending the lifetime of the handler.
pub(crate) struct ProjectBuild<'p, 'b, 'a> {
    project: &'p Project,
    replay: crate::checker::ReplayCache<'p>,
    // Adjacent goals often alternate between an outer scope and a rigid one.
    imports: [Option<Processor>; 2],
    reverify: bool,
    check_hashes: bool,
    builder: &'b mut Builder<'a>,
}

impl<'a> Builder<'a> {
    pub(crate) fn bind<'p, 'b>(&'b mut self, project: &'p Project) -> ProjectBuild<'p, 'b, 'a> {
        ProjectBuild {
            project,
            replay: crate::checker::ReplayCache::new(project),
            imports: [None, None],
            reverify: project.usage == super::UsageMode::Check
                || self.reverify
                || self.training_output.is_some(),
            check_hashes: project.check_hashes
                && self.check_hashes
                && self.training_output.is_none(),
            builder: self,
        }
    }

    /// Verify the selected goal or all registered targets.
    pub fn build(&mut self, project: &Project) {
        project.build(self);
    }
}

impl ProjectBuild<'_, '_, '_> {
    // Keep the normalized symbols and their search indices together. Only
    // the private copy can observe local hypotheses or goal-specific demands.
    fn full_processor(
        &mut self,
        node: &NodeCursor,
        scope: &crate::proof_scope::ProofScope,
        include_children: bool,
    ) -> Result<Processor, BuildError> {
        if scope.imports().is_empty() {
            return self
                .project
                .try_prover_at_scope(node, scope, None, include_children);
        }
        let mut processor = if let Some(index) = self
            .imports
            .iter()
            .position(|saved| saved.as_ref().is_some_and(|p| p.proof_scope() == scope))
        {
            self.imports.swap(0, index);
            self.imports[0].as_ref().unwrap().clone()
        } else {
            let imported = Processor::with_imports(self.project, scope, None)?;
            self.imports[1] = self.imports[0].take();
            self.imports[0] = Some(imported.clone());
            imported
        };
        processor.ingest_locals(node, include_children)?;
        Ok(processor)
    }

    /// Verify the selected goal or all targets, recording status and evidence on this builder.
    pub(super) fn run(&mut self) {
        let project = self.project;
        if self.reverify && !project.use_certs {
            self.builder
                .log_global("reverification requires certificate mode".into());
            self.builder.status = BuildStatus::Error;
            self.builder.finish_build(false);
            return;
        }
        if project.use_certs && self.builder.dataset.is_some() {
            self.builder
                .log_global("certificate verification cannot collect training data".into());
            self.builder.status = BuildStatus::Error;
            self.builder.finish_build(false);
            return;
        }
        if let Some((module, line)) = self.builder.single_goal.clone() {
            if let Err(error) = self.build_selected_goal(&module, line) {
                self.builder.log_global(error);
                self.builder.status = BuildStatus::Error;
            }
            self.builder.finish_build(true);
            return;
        }
        // Build in alphabetical order by module name for consistency.
        let mut targets = project.targets.iter().collect::<Vec<_>>();
        targets.sort();
        let summary = if targets.len() > 5 {
            format!("verifying {} modules...", targets.len())
        } else {
            format!(
                "verifying modules: {}",
                targets
                    .iter()
                    .map(|target| target.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        self.builder.log_global(summary);

        // The first phase is the "loading phase". We load modules and look for errors.
        // If there are errors, we won't try to do proving.
        let mut envs = vec![];
        let mut interfaces = vec![];
        if project.reject_axioms {
            // A selected target may report only a secondary import error.
            // Include the primary source diagnostic from its dependency.
            for (id, error) in project.errors() {
                let module = &project.modules[id.index()].descriptor;
                if !error.secondary && !project.targets.contains(module) {
                    self.builder
                        .log_loading_error_at(module, &project.display_path(module), error);
                }
            }
        }
        for target in &targets {
            let module = project.get_module_by_ref(target);
            match module {
                Module::Ok(env) => {
                    // The contract was matched against the selected implementations.
                    // Prove their obligations once, never a second time in the interface.
                    if project.is_interface(target) {
                        interfaces.push(*target);
                        continue;
                    }
                    if project.pending_targets.contains(*target) {
                        self.builder.pending_modules += 1;
                        self.builder.pending_goals += env.goal_count();
                        continue;
                    }
                    // Count the goal tree once. Scheduling, worker totals and
                    // strict checking all use this same immutable environment.
                    let goals = env.goal_count();
                    self.builder.register_module(goals);
                    envs.push((target, env, goals));
                }
                Module::Error(e) => {
                    if e.secondary {
                        if self.builder.log_secondary_errors {
                            self.builder.log_global(format!("import error: {}", e));
                        }
                        self.builder.status = BuildStatus::Error;
                    } else {
                        self.builder
                            .log_loading_error_at(target, &project.display_path(target), e);
                    }
                }
                Module::None => {
                    // Targets are supposed to be loaded already.
                    self.builder
                        .log_global(format!("error: module {} is not loaded", target));
                    self.builder.status = BuildStatus::Error;
                }
                Module::Loading => {
                    // Prefer the diagnostic at the import edge. A stranded
                    // target without a cycle still needs a useful error.
                    if project.circular_import().is_none() {
                        self.builder
                            .log_global(format!("error: module {} did not finish loading", target));
                    }
                    self.builder.status = BuildStatus::Error;
                }
            }
        }

        if self.builder.status.is_error() {
            self.builder.finish_build(false);
            return;
        }

        if project.reject_axioms && project.local_certificates && project.usage == UsageMode::Check
        {
            if let Err(e) = project.check_package_dependencies() {
                self.builder.log_global(e.to_string());
                self.builder.status = BuildStatus::Error;
                self.builder.finish_build(false);
                return;
            }
        }
        if project.use_certs {
            self.builder.start_certificates();
            for interface in interfaces {
                self.builder
                    .finish_certificates(interface, CertificateStore::default());
            }
        } else {
            project.seed_persistent_advice(self.builder);
        }
        self.builder.loading_phase_complete();

        let manifest = if project.use_certs {
            match project.certificate_manifest() {
                Ok(inventory) if self.check_hashes && !self.reverify => inventory,
                Ok(_) => None,
                Err(error) => {
                    self.builder.log_global(format!("error: {error}"));
                    self.builder.status = BuildStatus::Error;
                    self.builder.finish_build(false);
                    return;
                }
            }
        } else {
            None
        };

        if project.use_certs
            && self.builder.check_jobs > 1
            && envs.len() > 1
            && self.builder.training_output.is_none()
            && !self.builder.verbose
            && !self.builder.exit_on_warning
            && self.builder.cert_override.is_none()
            && !self.builder.fresh_certificates
        {
            self.verify_modules(&envs, manifest.as_ref());
            self.builder.finish_build(
                !project.build_stopped.is_cancelled()
                    && self.builder.goals_done == self.builder.goals_total,
            );
            return;
        }

        // The second pass is the "proving phase".
        for (target, env, count) in envs {
            if let Err(error) = self.verify_target(target, env, count, manifest.as_ref()) {
                self.builder.log_build_error(error);
                self.builder.module_proving_complete(target);
            }
            if self.builder.failed_or_stopped_on_warning() {
                self.builder.finish_build(false);
                return;
            }
        }
        self.builder.finish_build(
            !project.build_stopped.is_cancelled()
                && self.builder.goals_done == self.builder.goals_total,
        );
    }

    /// Resolve the selected source line on this build. Earlier and later goals
    /// are not visited, so the result cannot stand in for a completed module.
    // Validate prerequisites separately so a line query still reports
    // only its own goals. An override belongs solely to the selected goal.
    fn verify_prefix(
        &self,
        target: &ModuleRef,
        stop: Option<(Vec<usize>, usize)>,
    ) -> Result<(), String> {
        let project = self.project;
        let env = project
            .get_env_by_ref(target)
            .ok_or_else(|| format!("cannot load {target}"))?;
        let mut check = Builder::new(|_| {});
        check.reverify = self.reverify;
        check.fresh_certificates = self.builder.fresh_certificates;
        check.timeout = self.builder.timeout;
        check.activations = self.builder.activations;
        check.shallow_search = self.builder.shallow_search;
        check.check_hashes = self.builder.check_hashes;
        let mut run = check.bind(project);
        let mut previous = None;
        let mut index = 0;
        for cursor in env.iter_goals() {
            let path = cursor.path();
            if previous.as_ref() == Some(&path) {
                index += 1;
            } else {
                index = 0;
            }
            if stop
                .as_ref()
                .is_some_and(|(end, n)| *end == path && *n == index)
            {
                return Ok(());
            }
            previous = Some(path);
            if run.builder.stop_if_requested(&project.build_stopped) {
                return Err("prerequisite verification cancelled".into());
            }
            let mut goal = cursor.goal()?;
            let line = goal.first_line;
            if !project.use_certs {
                goal.cache_modules = Some(project.cache_modules.clone());
            }
            run.build_line_obligation(target, line, cursor, goal, index)?;
            if !run.builder.status.is_good() {
                return Err(format!(
                    "unverified prerequisite in {target} at line {}",
                    line + 1
                ));
            }
        }
        if stop.is_some() {
            return Err("selected goal missing from verification order".into());
        }
        Ok(())
    }

    fn build_selected_goal(&mut self, target: &ModuleRef, line: u32) -> Result<(), String> {
        let project = self.project;
        let env = project
            .get_env_by_ref(target)
            .ok_or_else(|| format!("cannot load {target}"))?;
        let mut selected = Vec::new();
        if let Some(end) = self.builder.range_end {
            // Preserve the occurrence within a declaration, including earlier
            // obligations whose first line was outside the selected range.
            let mut previous = None;
            let mut sibling = 0;
            for cursor in env.iter_goals() {
                let path = cursor.path();
                if previous.as_ref() == Some(&path) {
                    sibling += 1;
                } else {
                    sibling = 0;
                }
                previous = Some(path);
                let first = cursor.goal()?.first_line;
                if (line..=end).contains(&first) {
                    selected.push((sibling, first, cursor));
                }
            }
        } else {
            let path = env.path_for_line(line).map_err(|error| {
                format!("no proposition for line {} in {target}: {error}", line + 1)
            })?;
            let node = NodeCursor::from_path(env, &path);
            selected.extend(
                node.terminal_goals()
                    .enumerate()
                    .map(|(idx, cursor)| (idx, line, cursor)),
            );
        }
        if let Some(number) = self.builder.goal_index {
            if number.get() > selected.len() {
                return Err(format!(
                    "goal {number} is out of range for this location (found {})",
                    selected.len()
                ));
            }
            let one = selected.swap_remove(number.get() - 1);
            selected.clear();
            selected.push(one);
        }
        let count = selected.len();
        if count == 0 {
            return Err(format!("no proof obligation for line {}", line + 1));
        }
        if self.builder.cert_override.is_some() && count != 1 {
            return Err("--cert requires exactly one obligation on the selected line".into());
        }
        let (index, _, first) = &selected[0];
        for id in project.all_proof_dependencies(env.module_id) {
            self.verify_prefix(&project.modules[id.index()].descriptor, None)?;
        }
        self.verify_prefix(target, Some((first.path(), *index)))?;
        self.builder.goals_total =
            i32::try_from(count).map_err(|_| "too many obligations on one line")?;
        self.builder.loading_phase_complete();
        for (index, line, cursor) in selected {
            if self.builder.stop_if_requested(&project.build_stopped) {
                break;
            }
            let mut goal = cursor.goal()?;
            if !project.use_certs {
                goal.cache_modules = Some(project.cache_modules.clone());
            }
            self.build_line_obligation(target, line, cursor, goal, index)?;
            if self.builder.failed_or_stopped_on_warning() {
                break;
            }
        }
        Ok(())
    }

    fn build_line_obligation(
        &mut self,
        target: &ModuleRef,
        line: u32,
        node: NodeCursor,
        goal: Goal,
        index: usize,
    ) -> Result<(), String> {
        let project = self.project;
        let mut certificates = if let Some(cert) = &self.builder.cert_override {
            if cert.goal != goal.name {
                return Err("certificate name does not match the selected goal".into());
            }
            Some(ModuleCertificates {
                candidates: CertificateStore {
                    certs: vec![cert.clone()],
                }
                .into_worklist(),
                output: CertificateStore::default(),
            })
        } else {
            project.use_certs.then(|| ModuleCertificates {
                candidates: if self.builder.fresh_certificates {
                    Default::default()
                } else {
                    project.certificate_worklist(target).unwrap_or_default()
                },
                output: CertificateStore::default(),
            })
        };
        if self.reverify {
            if let Some(proofs) = certificates
                .as_mut()
                .filter(|_| self.builder.cert_override.is_none())
            {
                let pending = &mut proofs.candidates;
                // Repeated display names are ordered by the same postorder traversal
                // as a full build. Skip earlier entries without checking unrelated goals.
                let env = project
                    .get_env_by_ref(target)
                    .ok_or_else(|| format!("cannot load {target}"))?;
                let path = node.path();
                let mut occurrence = 0;
                let mut siblings = 0;
                for earlier in env.iter_goals() {
                    if earlier.path() == path {
                        if siblings == index {
                            break;
                        }
                        siblings += 1;
                    }
                    if earlier.goal()?.name == goal.name {
                        occurrence += 1;
                    }
                }
                pending.skip_occurrences(&goal.name, occurrence);
            }
            self.builder.module_proving_started(target);
            if let Err(error) = self.require_certificate(
                &node,
                &goal,
                certificates
                    .as_mut()
                    .expect("certificate mode checked at build start"),
            ) {
                self.builder.log_build_error(error);
            }
            self.builder.module_proving_complete(target);
            return Ok(());
        }
        let mut context = ModuleVerification {
            target,
            hash: None,
            reuse_enabled: false,
            hints_enabled: false,
            goal_index: 0,
            goals: &[],
            certificates: certificates.as_mut(),
        };
        let prover = if !project.use_certs
            && !self.check_hashes
            && project.cache_policy != CachePolicy::Disabled
        {
            project.filtered_processor_for_node(target,&node)?.ok_or_else(||format!("no usable cached premises for {target} at line {}. Run verification with --cache first.",line+1))?
        } else {
            project.try_prover_for_node(&node, false)?
        };
        self.builder.module_proving_started(target);
        if self.builder.verbose {
            self.builder
                .log_global(format!("proving {} ...", goal.name));
        }
        if let Err(error) = self.prove(Rc::new(prover), None, &node, goal, &mut context) {
            self.builder.log_build_error(error);
        }
        self.builder.module_proving_complete(target);
        Ok(())
    }

    // A short hinted attempt never mutates the full prover. Only bounded search
    // misses retry; errors, cancellation, inconsistency and unusable successes
    // remain terminal and are reported by the normal proof-acceptance path.
    pub(super) fn search_goal(
        &mut self,
        mut prover: Processor,
        guided: Option<Processor>,
        goal: &Goal,
    ) -> Result<Option<GoalSearch>, BuildError> {
        let project = self.project;
        // Check both setups before choosing a subset or accepting an immediate result.
        if let Some(message) = prover
            .error()
            .or_else(|| guided.as_ref().and_then(Processor::error))
        {
            return Err(BuildError::goal(goal, message));
        }
        let mut fallback = false;
        if !prover.has_immediate_outcome() {
            if let Some(mut guided) = guided {
                if self.builder.stop_if_requested(&project.build_stopped) {
                    return Ok(None);
                }
                self.builder.hinted_searches += 1;
                let start = std::time::Instant::now();
                let mut params = crate::prover::ProverParams::from(ProverMode::Guided);
                params.shallow_only = self.builder.shallow_search;
                let outcome = guided.search(params);
                let elapsed = start.elapsed();
                if self.builder.stop_if_requested(&project.build_stopped) {
                    self.builder.search_attempt_finished(&guided, elapsed);
                    return Ok(None);
                }
                if outcome.allows_full_retry() {
                    self.builder.search_attempt_finished(&guided, elapsed);
                    fallback = true;
                } else {
                    return Ok(Some(GoalSearch {
                        processor: guided,
                        outcome,
                        elapsed,
                        hinted: true,
                    }));
                }
            }
        }
        if self.builder.stop_if_requested(&project.build_stopped) {
            return Ok(None);
        }
        if fallback {
            self.builder.hint_fallbacks += 1;
        }
        let start = std::time::Instant::now();
        let params = if self.builder.single_goal.is_some() {
            ProverMode::Interactive
        } else {
            ProverMode::Verification
        };
        let mut params = crate::prover::ProverParams::from(params);
        params.shallow_only = self.builder.shallow_search;
        if let Some(seconds) = self.builder.timeout {
            params.seconds = seconds;
        }
        if let Some(count) = self.builder.activations {
            params.activation_limit = count;
        }
        let outcome = prover.search(params);
        let elapsed = start.elapsed();
        if self.builder.trace_steps {
            for line in prover.activation_trace() {
                self.builder.log_global(line);
            }
        }
        if self.builder.stop_if_requested(&project.build_stopped) {
            self.builder.search_attempt_finished(&prover, elapsed);
            return Ok(None);
        }
        Ok(Some(GoalSearch {
            processor: prover,
            outcome,
            elapsed,
            hinted: false,
        }))
    }

    fn require_certificate(
        &mut self,
        node: &NodeCursor,
        goal: &Goal,
        proofs: &mut ModuleCertificates,
    ) -> Result<(), BuildError> {
        if !self.replay_certificate(node, goal, proofs, None)? {
            return Err(BuildError::goal(goal, "no valid saved certificate"));
        }
        Ok(())
    }

    // A miss may fall back to search only in generation mode.
    // Returns true when the goal was handled or verification was interrupted.
    fn replay_certificate(
        &mut self,
        node: &NodeCursor,
        goal: &Goal,
        proofs: &mut ModuleCertificates,
        obligation: Option<&crate::checker::ReplayObligation<'_, '_, '_>>,
    ) -> Result<bool, BuildError> {
        let project = self.project;
        if self.builder.stop_if_requested(&project.build_stopped) {
            return Ok(true);
        }
        tracing::trace!(goal=%goal.name,line=goal.first_line+1,"replaying certificate");
        let candidates = &mut proofs.candidates;
        let replay = crate::processor::CertificateReplay::new(project, node);
        let checked = if self.reverify {
            let module = self.builder.module();
            candidates.check_next(&goal.name, |cert| {
                let result = match obligation {
                    Some(item) => item.check_cached(cert, &mut self.replay),
                    None => replay.check_cached(cert, &mut self.replay),
                };
                result.map_err(|error| {
                    if tracing::enabled!(tracing::Level::DEBUG) {
                        let json = serde_json::to_string(cert).expect("strings serialize to JSON");
                        tracing::debug!(
                            "Reproduce with venticorn reverify {} --line {} --cert {}",
                            replay_argument(&module.to_string()),
                            goal.first_line + 1,
                            replay_argument(&json)
                        );
                    }
                    BuildError::goal(
                        goal,
                        format!(
                            "saved certificate failed to verify: {}",
                            replay_diagnostic(&error.to_string())
                        ),
                    )
                })
            })?
        } else {
            candidates.take_matching(&goal.name, |cert| {
                !project.build_stopped.is_cancelled()
                    && replay.check_cached(cert, &mut self.replay).is_ok()
            })
        };
        if self.builder.stop_if_requested(&project.build_stopped) {
            return Ok(true);
        }
        let Some(cert) = checked else {
            return Ok(false);
        };
        if let Some(writer) = self.builder.training_output.as_mut() {
            let context = crate::goal_context::GoalContext::from_project_and_goal(project, goal)
                .ok_or_else(|| BuildError::goal(goal, "cannot render training context"))?;
            writer(&context, &cert).map_err(|e| {
                BuildError::goal(goal, format!("cannot write training record: {e}"))
            })?;
        }
        self.builder.log_certificate(&cert);
        if !self.reverify || !self.builder.discard_replayed_proofs {
            proofs.output.certs.push(cert);
        }
        self.builder.certificate_finished(goal);
        Ok(true)
    }

    fn prove(
        &mut self,
        prover: Rc<Processor>,
        guided: Option<Rc<Processor>>,
        node: &NodeCursor,
        goal_context: Goal,
        context: &mut ModuleVerification,
    ) -> Result<bool, BuildError> {
        let project = self.project;
        if self.builder.stop_if_requested(&project.build_stopped) {
            return Ok(false);
        }
        tracing::debug!(goal=%goal_context.name, line=goal_context.first_line+1, "processing goal");
        let target = context.target;
        if let Some(proofs) = context.certificates.as_deref_mut() {
            if self.replay_certificate(node, &goal_context, proofs, None)? {
                return Ok(!self.builder.failed_or_stopped_on_warning());
            }
        }
        debug_assert!(!self.reverify);
        // A block can change scope after its children. Rebuild the goal's
        // search inputs only after independent replay has missed.
        let (prover, guided) = if prover.proof_scope() != &goal_context.proof_scope {
            (
                self.full_processor(node, &goal_context.proof_scope, true)?,
                if context.hints_enabled {
                    self.guided_at_scope(node, &goal_context.proof_scope, true, context)?
                } else {
                    None
                },
            )
        } else {
            (Rc::unwrap_or_clone(prover), guided.map(Rc::unwrap_or_clone))
        };
        if self.builder.verbose {
            self.builder.log_global(format!(
                "Goal {} — {}",
                goal_context.name, goal_context.proposition.value
            ));
        }
        let prover = prover.with_goal(&goal_context)?;
        let guided = guided.map(|p| p.with_goal(&goal_context)).transpose()?;
        let previous_fallbacks = self.builder.hint_fallbacks;
        let Some(search) = self.search_goal(prover, guided, &goal_context)? else {
            return Ok(false);
        };
        if self.builder.hint_fallbacks != previous_fallbacks {
            // A retry is not evidence that either attempt proved the goal.
            // This belongs in the log, never in the editor's diagnostic list.
            self.builder.log_global(format!(
                "{}, line {}: filtered search required full search",
                project.display_path(target),
                goal_context.first_line + 1
            ));
        }
        if self.builder.verbose && matches!(search.outcome, Outcome::Exhausted) {
            self.builder.log_global("search exhausted".into());
        }
        // Resolution may exhaust the queue on two non-unit clauses.
        // Ask the independent checker whether the unnegated claim is
        // already in scope. Never turn a timeout or setup error into success.
        let direct = if matches!(search.outcome, Outcome::Exhausted)
            && crate::checker::Checker::is_disjunction(&goal_context.proposition.value)
        {
            let cert =
                crate::certificate::Certificate::new(goal_context.name.clone(), Some(vec![]));
            search
                .processor
                .check_cert(project, node, &cert)
                .ok()
                .map(|_| cert)
        } else {
            None
        };
        let accepted = if let Some(cert) = direct {
            self.builder.finish_search_with(
                &search.processor,
                &goal_context,
                Outcome::Success,
                search.elapsed,
                Some(&mut |_| {
                    if let Some(proofs) = context.certificates.as_deref_mut() {
                        proofs.output.certs.push(cert.clone());
                    }
                    Ok(())
                }),
            )
        } else if let Some(proofs) = context.certificates.as_deref_mut() {
            let output = &mut proofs.output;
            let verbose = self.builder.verbose;
            self.builder.finish_search_with(
                &search.processor,
                &goal_context,
                search.outcome,
                search.elapsed,
                Some(&mut |prover| {
                    let cert = prover.checked_certificate(project, node, Some(&mut self.replay))?;
                    if verbose {
                        // Check the exact exported sequence as an external certificate.
                        prover.check_cert(project, node, &cert)?;
                    }
                    output.certs.push(cert);
                    Ok(())
                }),
            )
        } else {
            self.builder.finish_search(
                &search.processor,
                &goal_context,
                search.outcome,
                search.elapsed,
            )
        };
        if accepted && context.certificates.is_some() {
            self.builder.certs_created += 1;
        }
        if accepted && self.builder.found_proof {
            if let Some(proof) = search.processor.get_proof() {
                search
                    .processor
                    .print_proof(project, &node.bindings_for_codegen(), &proof);
            } else if let Some(cert) = context
                .certificates
                .as_ref()
                .and_then(|p| p.output.certs.last())
            {
                self.builder.log_global(format!(
                    "Checked direct proof for {}
{}",
                    cert.goal,
                    cert.proof.as_deref().unwrap_or_default().join("\n")
                ));
            }
        }
        if accepted && self.builder.verbose && !project.use_certs {
            if let Some(proof) = search.processor.get_proof() {
                match proof.to_code(&node.bindings_for_codegen()) {
                    Ok(code) => self
                        .builder
                        .log_global(format!("Success!\n\ngenerated code:\n{}", code.join("\n"))),
                    Err(error) => {
                        return Err(BuildError::goal(
                            &goal_context,
                            format!("error generating code: {error}"),
                        ))
                    }
                }
                match search.processor.check_concrete(project, node) {
                    Ok(lines) => self
                        .builder
                        .log_global(format!("checked refutation:\n{}", lines.join("\n"))),
                    Err(error) => self
                        .builder
                        .log_global(format!("independent replay failed: {error}")),
                }
            }
        }
        if accepted && self.builder.verbose {
            if let Some(cert) = context
                .certificates
                .as_ref()
                .and_then(|proofs| proofs.output.certs.last())
            {
                self.builder.log_certificate(cert);
            }
        }
        if accepted && search.hinted {
            self.builder.hinted_successes += 1;
        }
        if context.hints_enabled {
            let theorem_name = node.top_block_name();
            let theorem: &str = &theorem_name;
            let mut premises = if accepted {
                project.collect_theorem_premises(&search.processor)
            } else {
                None
            };
            if let Some(premises) = &mut premises {
                if let Some(names) = premises.get_mut(target) {
                    // The current block admits its own definition while proving it.
                    // That name cannot select an earlier fact for a future search.
                    names.remove(theorem);
                    if names.is_empty() {
                        premises.remove(target);
                    }
                }
            }
            self.builder.record_theorem_premises(theorem, premises);
        }
        Ok(!self.builder.failed_or_stopped_on_warning())
    }
    // Skip prover construction only if every current obligation in the block
    // matches completed typed evidence, including its complete enclosing scope.
    fn reuse_verified_block(
        &mut self,
        node: &NodeCursor,
        context: &mut ModuleVerification,
    ) -> Option<bool> {
        let project = self.project;
        if self.builder.stop_if_requested(&project.build_stopped) {
            return Some(false);
        }
        if !context.reuse_enabled {
            return None;
        }
        let hash = context.hash?;
        let end = context.goal_index + node.node().num_goals();
        let goals = &context.goals[context.goal_index..end];
        if !goals.iter().enumerate().all(|(offset, goal)| {
            self.builder.previous_cache().matches_prefix(
                context.target,
                hash,
                goal,
                context.goal_index + offset,
            )
        }) {
            return None;
        }
        if !goals.is_empty() {
            project.retain_theorem_premises(
                context.target,
                Some(&node.top_block_name()),
                self.builder,
            );
        }
        for goal in goals {
            if self.builder.stop_if_requested(&project.build_stopped) {
                return Some(false);
            }
            self.builder.cached_goal_finished(goal);
            context.goal_index += 1;
        }
        Some(true)
    }

    fn guided_at_scope(
        &self,
        node: &NodeCursor,
        scope: &crate::proof_scope::ProofScope,
        include_children: bool,
        context: &ModuleVerification,
    ) -> Result<Option<Processor>, BuildError> {
        debug_assert!(context.hints_enabled);
        let Some(premises) = Project::cached_premises(self.builder, context.target, node) else {
            return Ok(None);
        };
        self.project
            .make_filtered_processor(node, premises, scope, include_children)
    }

    // Check children before the containing goal. Only earlier siblings
    // are in scope at the point a child is visited.
    fn verify_build_node(
        &mut self,
        prover: Rc<Processor>,
        guided: Option<Rc<Processor>>,
        node: &mut NodeCursor,
        context: &mut ModuleVerification,
    ) -> Result<bool, BuildError> {
        let project = self.project;
        if self.builder.stop_if_requested(&project.build_stopped) {
            return Ok(false);
        }
        if !node.requires_verification() {
            return Ok(true);
        }
        // Descendants share a stable prefix. Only extending that prefix
        // with a sibling fact or starting a search requires a private copy.
        let changed = prover.proof_scope() != node.entry_scope();
        let mut prover = if changed {
            Rc::new(self.full_processor(node, node.entry_scope(), false)?)
        } else {
            prover
        };
        let mut guided = if !context.hints_enabled {
            None
        } else if changed {
            self.guided_at_scope(node, node.entry_scope(), false, context)?
                .map(Rc::new)
        } else {
            guided
        };
        if node.num_children() > 0 {
            node.descend(0);
            loop {
                if !self.verify_build_node(Rc::clone(&prover), guided.clone(), node, context)? {
                    return Ok(false);
                }
                if let Some(fact) = node.get_fact() {
                    if let Some(guided) = &mut guided {
                        Rc::make_mut(guided).ingest_fact(fact.clone())?;
                    }
                    Rc::make_mut(&mut prover).ingest_fact(fact)?;
                }
                if !node.has_next() {
                    break;
                }
                node.next();
            }
            node.ascend();
        }
        let mut goals = node.terminal_goals().peekable();
        while let Some(cursor) = goals.next() {
            let node = &cursor;
            // A child completion callback can cancel before its parent is reached.
            if self.builder.stop_if_requested(&project.build_stopped) {
                return Ok(false);
            }
            let goal = project.cache_goal_context(&node);
            let reused = context.reuse_enabled
                && context.hash.is_some_and(|hash| {
                    self.builder.previous_cache().matches_prefix(
                        context.target,
                        hash,
                        &goal,
                        context.goal_index,
                    )
                });
            context.goal_index += 1;
            if reused {
                let theorem = context.hints_enabled.then(|| node.top_block_name());
                project.retain_theorem_premises(context.target, theorem.as_deref(), self.builder);
                self.builder.cached_goal_finished(&goal);
            } else {
                if goals.peek().is_none() {
                    return self.prove(prover, guided, node, goal, context);
                }
                if !self.prove(Rc::clone(&prover), guided.clone(), node, goal, context)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    // On failure the caller reports the diagnostic while the module is still active.
    // Workers borrow only the immutable project. Never send a proof context
    // or an event handler between threads. Start large modules first so the
    // last worker is less likely to be left with an entire large proof file.
    fn verify_modules(
        &mut self,
        modules: &[(&&ModuleRef, &Environment, usize)],
        manifest: Option<&crate::manifest::Manifest>,
    ) {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let project = self.project;
        let count = self.builder.check_jobs.min(modules.len());
        let mut order: Vec<_> = modules
            .iter()
            .enumerate()
            .map(|(i, (_, _, goals))| (i, *goals))
            .collect();
        // Start large proof files early. Keep the actual goal counts for
        // progress, and preserve source order at publication.
        let root = project
            .persistent_cache
            .as_ref()
            .and_then(|cache| cache.certificate_root(false));
        order.sort_by_cached_key(|&(i, goals)| {
            let bytes = root
                .as_deref()
                .and_then(|r| crate::build_cache::CertificateCache::saved_size(r, modules[i].0))
                .unwrap_or(0);
            std::cmp::Reverse((
                bytes.saturating_add((goals as u64).saturating_mul(128)),
                goals,
            ))
        });
        let next = AtomicUsize::new(0);
        let reverify = self.reverify;
        let check_hashes = self.check_hashes;
        let (timeout, activations, shallow, slow) = (
            self.builder.timeout,
            self.builder.activations,
            self.builder.shallow_search,
            self.builder.log_when_slow,
        );
        let operation = self.builder.operation;
        let timed = self.builder.module_timings.is_some();
        let declarations = self.builder.include_declarations;
        let discard = self.builder.discard_replayed_proofs;
        // Workers can finish out of order. Drain contiguous results on the
        // caller thread so event delivery and failure order remain stable.
        let (send, receive) = std::sync::mpsc::sync_channel(count);
        let mut pending: Vec<_> = (0..modules.len()).map(|_| None).collect();
        let mut first = 0;
        std::thread::scope(|scope| {
            for _ in 0..count {
                let send = send.clone();
                let order = &order;
                let next = &next;
                scope.spawn(move || {
                    while let Some(&(i, goals)) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
                        if project.build_stopped.is_cancelled() {
                            break;
                        }
                        let (target, env, _) = modules[i];
                        let mut events = vec![];
                        let mut worker = Builder::new(|e| events.push(e));
                        worker.reverify = reverify;
                        worker.timeout = timeout;
                        worker.activations = activations;
                        worker.shallow_search = shallow;
                        worker.log_when_slow = slow;
                        worker.discard_replayed_proofs = discard;
                        worker.include_declarations = declarations;
                        worker.module_timings = timed.then(Vec::new);
                        worker.check_hashes = check_hashes;
                        worker.operation = operation;
                        worker.metrics.goals_total = goals as i32;
                        worker.start_certificates();
                        if let Err(error) = worker
                            .bind(project)
                            .verify_target(target, env, goals, manifest)
                        {
                            worker.log_build_error(error);
                            worker.module_proving_complete(target);
                        }
                        let done = worker.metrics.goals_done == goals as i32;
                        worker.finish_build(done);
                        let certs = worker.take_selection_proofs();
                        let (metrics, status) = (worker.metrics, worker.status);
                        let times = worker.module_timings.take();
                        drop(worker);
                        if send
                            .send((i, (metrics, status, certs, events, times)))
                            .is_err()
                        {
                            break;
                        }
                    }
                });
            }
            drop(send);
            for (i, result) in receive {
                pending[i] = Some(result);
                while let Some(slot) = pending.get_mut(first).and_then(Option::take) {
                    if self.builder.stop_if_requested(&project.build_stopped) {
                        return;
                    }
                    let (metrics, status, certs, events, times) = slot;
                    if let (Some(out), Some(mut times)) = (&mut self.builder.module_timings, times)
                    {
                        out.append(&mut times);
                    }
                    self.builder.accept_module(metrics, status, certs, events);
                    if self.builder.failed_or_stopped_on_warning() {
                        return;
                    }
                    first += 1;
                }
            }
            if !project.build_stopped.is_cancelled() {
                assert_eq!(first, modules.len(), "missing module result");
            }
        });
    }

    fn verify_target(
        &mut self,
        target: &ModuleRef,
        env: &Environment,
        count: usize,
        manifest: Option<&crate::manifest::Manifest>,
    ) -> Result<(), BuildError> {
        if self.builder.module_timings.is_none() {
            return self.verify_target_inner(target, env, count, manifest);
        }
        let before = self.builder.metrics;
        let start = std::time::Instant::now();
        let result = self.verify_target_inner(target, env, count, manifest);
        let current = self.builder.metrics;
        self.builder
            .module_timings
            .as_mut()
            .unwrap()
            .push(crate::builder::ModuleTiming {
                module: target.to_string(),
                elapsed: start.elapsed(),
                goals: current.goals_done - before.goals_done,
                checked: current.cached_certs - before.cached_certs,
                searches: current.searches_total - before.searches_total,
            });
        result
    }

    fn verify_target_inner(
        &mut self,
        target: &ModuleRef,
        env: &Environment,
        count: usize,
        manifest: Option<&crate::manifest::Manifest>,
    ) -> Result<(), BuildError> {
        let project = self.project;
        let dependencies = if project.use_certs {
            Vec::new()
        } else {
            env.proof_dependencies()
                .into_iter()
                .map(|id| project.modules[id.index()].descriptor.clone())
                .collect()
        };
        let goals = if self.reverify {
            Vec::new()
        } else {
            env.iter_goals()
                .map(|node| project.cache_goal_context(&node))
                .collect::<Vec<_>>()
        };
        debug_assert!(self.reverify || count == goals.len());
        let hash = if project.use_certs {
            None
        } else {
            project.get_module_hash(env.module_id)
        };
        if !self.reverify && !self.check_hashes && self.builder.single_goal.is_none() {
            self.builder.log_global(format!("reproving: {target}"));
        }
        self.builder.module_proving_started_with_metadata(
            target,
            dependencies,
            hash.cloned(),
            Some(count),
        );
        if self.builder.stop_if_requested(&project.build_stopped) {
            self.builder.module_proving_complete(target);
            return Ok(());
        }
        let saved = if self.builder.fresh_certificates {
            None
        } else {
            project.saved_certificates(target)
        };
        let mut certificates = project.use_certs.then(ModuleCertificates::default);
        let reuse_requested = !project.use_certs
            && self.check_hashes
            && project.cache_policy != CachePolicy::Disabled
            && self.builder.dataset.is_none();
        let dependencies_verified = reuse_requested
            && project
                .all_proof_dependencies(env.module_id)
                .into_iter()
                .all(|id| {
                    let Some(dependency) = project.get_env_by_id(id) else {
                        return false;
                    };
                    self.builder.previous_cache().matches(
                        &project.modules[id.index()].descriptor,
                        project.get_module_hash(id),
                        &dependency
                            .iter_goals()
                            .map(|node| project.cache_goal_context(&node))
                            .collect::<Vec<_>>(),
                    )
                });
        let reuse_enabled = dependencies_verified;
        if self.builder.stop_if_requested(&project.build_stopped) {
            self.builder.module_proving_complete(target);
            return Ok(());
        }
        // Declaration ranges come from this parse, independently of proof reuse.
        if self.builder.include_declarations {
            for node in &env.nodes {
                if node.is_structural() {
                    self.builder
                        .log_verified(node.first_line(), node.last_line());
                    if self.builder.stop_if_requested(&project.build_stopped) {
                        self.builder.module_proving_complete(target);
                        return Ok(());
                    }
                }
            }
        }
        // A matching manifest is a scheduling hint. Even on an exact hit
        // every proof must replay in the current environment. Keep the store
        // intact until the entire pass succeeds so repair can retry duplicates.
        if let Some(store) = saved.as_ref() {
            if store.certs.len() == goals.len()
                && manifest.is_some_and(|m| project.sources_match(env.module_id, m))
                && env.iter_goals().zip(&store.certs).all(|(node, cert)| {
                    !project.build_stopped.is_cancelled()
                        && crate::processor::CertificateReplay::new(project, &node)
                            .check_cached(cert, &mut self.replay)
                            .is_ok()
                })
            {
                for (goal, cert) in goals.iter().zip(&store.certs) {
                    if self.builder.stop_if_requested(&project.build_stopped) {
                        self.builder.module_proving_complete(target);
                        return Ok(());
                    }
                    self.builder.log_certificate(cert);
                    self.builder.certificate_finished(goal);
                }
                self.builder.module_proving_complete(target);
                self.builder.modules_cached += 1;
                self.builder.finish_certificates(target, saved.unwrap());
                return Ok(());
            }
        }
        if let Some(proofs) = &mut certificates {
            proofs.candidates = saved
                .map(CertificateStore::into_worklist)
                .unwrap_or_default();
        }
        if self.reverify {
            // In read-only mode the checker reconstructs all facts from the
            // selected cursor. Never prepare a search graph or a hint fallback.
            let proofs = certificates
                .as_mut()
                .expect("certificate mode checked at build start");
            if !self.builder.discard_replayed_proofs {
                proofs.output.certs.reserve(count);
            }
            for node in env.iter_goals() {
                if self.builder.stop_if_requested(&project.build_stopped) {
                    break;
                }
                let replay = crate::processor::CertificateReplay::new(project, &node);
                let item = replay.for_obligation().expect("parsed goal");
                if !self.replay_certificate(&node, item.goal(), proofs, Some(&item))? {
                    return Err(BuildError::goal(item.goal(), "no valid saved certificate"));
                }
                if self.builder.failed_or_stopped_on_warning() {
                    break;
                }
            }
        } else if reuse_enabled && self.builder.previous_cache().matches(target, hash, &goals) {
            self.builder.modules_cached += 1;
            // Retain one complete hint per theorem, not one clone per nested goal.
            for node in &env.nodes {
                if node.num_goals() > 0 {
                    project.retain_theorem_premises(target, Some(&node.block_name()), self.builder);
                }
            }
            for goal in &goals {
                if self.builder.stop_if_requested(&project.build_stopped) {
                    break;
                }
                self.builder.cached_goal_finished(goal);
            }
        } else if !env.nodes.is_empty() {
            let mut context = ModuleVerification {
                target,
                hash,
                reuse_enabled,
                hints_enabled: !project.use_certs
                    && project.cache_policy != CachePolicy::Disabled
                    && self.builder.dataset.is_none(),
                goal_index: 0,
                goals: &goals,
                certificates: certificates.as_mut(),
            };
            let mut node = NodeCursor::new(env, 0);
            let mut prover = Rc::new(self.full_processor(&node, node.entry_scope(), false)?);
            loop {
                if prover.proof_scope() != node.entry_scope() {
                    prover = Rc::new(self.full_processor(&node, node.entry_scope(), false)?);
                }
                let keep_going = match self.reuse_verified_block(&node, &mut context) {
                    Some(keep_going) => keep_going,
                    None => {
                        let guided = if context.hints_enabled && node.node().num_goals() > 0 {
                            self.guided_at_scope(&node, node.entry_scope(), false, &context)?
                        } else {
                            None
                        };
                        self.verify_build_node(
                            Rc::clone(&prover),
                            guided.map(Rc::new),
                            &mut node,
                            &mut context,
                        )?
                    }
                };
                if !keep_going {
                    break;
                }
                if !node.has_next() {
                    break;
                }
                if let Some(fact) = node.get_fact() {
                    Rc::make_mut(&mut prover).ingest_fact(fact)?;
                }
                node.next();
            }
        }

        self.builder.module_proving_complete(target);
        if let Some(entries) = certificates {
            self.builder.unused_certs += entries.candidates.unused();
            self.builder.finish_certificates(target, entries.output);
        }
        Ok(())
    }
}

#[test]
fn revisiting_an_import_prefix_drops_sibling_hypotheses() {
    let mut project = Project::new_mock();
    project.mock("/mock/base.ac", "let flag: Bool = axiom");
    project.mock(
        "/mock/main.ac",
        "import base\nif base.flag {\n base.flag\n}\nif not base.flag {\n base.flag\n}\n",
    );
    let id = project.expect_ok("main");
    let nodes: Vec<_> = project.get_env_by_id(id).unwrap().iter_goals().collect();
    assert_eq!(nodes.len(), 2);
    let mut builder = project.builder(|_| {});
    let mut build = builder.bind(&project);
    for (i, expected) in [
        (0, Outcome::Success),
        (1, Outcome::Exhausted),
        (0, Outcome::Success),
    ] {
        let node = &nodes[i];
        let mut processor = build.full_processor(node, node.goal_scope(), true).unwrap();
        processor.try_set_goal(&node.goal().unwrap()).unwrap();
        assert_eq!(processor.verification_search(), expected);
    }
    assert!(build.imports[0].is_some());
    assert!(build.imports[1].is_none());
}

#[test]
fn the_same_imports_do_not_grant_the_same_local_authority() {
    let mut project = Project::new_mock();
    project.mock("/mock/base.ac", "let flag: Bool = axiom");
    project.mock("/mock/main.ac", "import base\ntheorem goal { base.flag }");
    let id = project.expect_ok("main");
    let node = project.get_env_by_id(id).unwrap().get_node_by_name("goal");
    let outer = node.goal_scope();
    let mut inner = outer.clone();
    inner.record_nullary(crate::acorn_type::Datatype::new(id, "Local".into()));
    assert_eq!(outer.imports(), inner.imports());
    assert_ne!(outer, &inner);
    let mut builder = project.builder(|_| {});
    let mut build = builder.bind(&project);
    for scope in [outer, &inner, outer] {
        let saved = build.full_processor(&node, scope, false).unwrap();
        assert_eq!(saved.proof_scope(), scope);
    }
    assert_eq!(build.imports[1].as_ref().unwrap().proof_scope(), &inner);
}
