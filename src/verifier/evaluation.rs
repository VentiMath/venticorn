//! Search experiments never update the certificate store or confer verification.
use super::*;
use crate::module::ModuleRef;
use crate::processor::Processor;
use crate::prover::{Outcome, ProverParams};
use std::time::Instant;

#[derive(clap::Args)]
pub struct Evaluation {
    target: Option<String>,
    /// Stop on the first unsuccessful search.
    #[arg(long)]
    fail_fast: bool,
    /// Seconds allowed per search.
    #[arg(long, default_value_t = 5.0)]
    timeout: f32,
    /// Nonfactual activation budget per search.
    #[arg(long,default_value_t=2000,value_parser=clap::value_parser!(i32).range(1..))]
    activations: i32,
    #[arg(long)]
    shallow: bool,
    #[arg(long)]
    timing: bool,
}

#[derive(Default)]
struct Score {
    attempts: usize,
    successes: usize,
    failures: std::collections::BTreeMap<String, usize>,
    seconds: f64,
}
impl Evaluation {
    pub fn run(&self, library: Option<&Path>) -> Result<(), String> {
        if !self.timeout.is_finite() || self.timeout <= 0.0 {
            return Err("expected a positive finite timeout".into());
        }
        let config = ProjectConfig {
            cache_policy: CachePolicy::ReadOnly,
            use_certs: true,
            verify: false,
            check_hashes: false,
        };
        let mut verifier = Verifier::with_config(config, self.target.clone(), false);
        verifier.library = library.map(Path::to_owned);
        let start = std::env::current_dir().map_err(|e| e.to_string())?;
        let prepared = verifier.prepare(&start)?;
        if let Some(e) = prepared.load_failure {
            return Err(e);
        }
        let project = prepared.project.as_ref();
        if let Some((_, error)) = project.errors().first() {
            return Err(error.to_string());
        }
        let mut targets: Vec<_> = project.lint_targets().collect();
        targets.sort();
        let mut score = Score::default();
        let started = Instant::now();
        for target in targets {
            self.module(project, target, &mut score)?;
            if self.fail_fast && !score.failures.is_empty() {
                break;
            }
        }
        println!(
            "Evaluation  {}/{} solved  failures {:?}",
            score.successes, score.attempts, score.failures
        );
        if self.timing {
            println!(
                "Load {:.4}s  evaluation {:.4}s  search {:.4}s",
                prepared.timings.total().as_secs_f64(),
                started.elapsed().as_secs_f64(),
                score.seconds
            );
        }
        Ok(())
    }
    fn module(
        &self,
        project: &Project,
        target: &ModuleRef,
        score: &mut Score,
    ) -> Result<(), String> {
        let env = project
            .get_env_by_ref(target)
            .ok_or_else(|| format!("cannot load {target}"))?;
        let Some(mut saved) = project.certificate_worklist(target) else {
            return Ok(());
        };
        let params = ProverParams {
            seconds: self.timeout,
            activation_limit: self.activations,
            shallow_only: self.shallow,
        };
        for node in env.iter_goals() {
            let goal = node.goal()?;
            // Match repeated names by occurrence. Never feed a stored proof to search.
            let Some(cert) = saved.check_next(&goal.name, |_| Ok::<_, String>(()))? else {
                continue;
            };
            if !cert.proof.is_some_and(|lines| !lines.is_empty()) {
                continue;
            }
            let mut processor = Processor::with_imports(project, &goal.proof_scope, None)?;
            processor.ingest_locals(&node, true)?;
            let mut processor = processor.with_goal(&goal)?;
            let start = Instant::now();
            let outcome = processor.search(params);
            score.seconds += start.elapsed().as_secs_f64();
            score.attempts += 1;
            match outcome {
                Outcome::Success => {
                    processor
                        .checked_certificate(project, &node, None)
                        .map_err(|e| format!("{target} {}: {e}", goal.name))?;
                    score.successes += 1;
                }
                Outcome::Error(error) => return Err(error),
                Outcome::Interrupted => return Err("evaluation interrupted".into()),
                other => {
                    *score.failures.entry(other.to_string()).or_default() += 1;
                    if self.fail_fast {
                        break;
                    }
                }
            }
        }
        Ok(())
    }
}
