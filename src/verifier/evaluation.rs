//! Search experiments never update the certificate store or confer verification.
use super::*;
use crate::module::ModuleRef;
use crate::processor::Processor;
use crate::prover::{Outcome, ProverParams};
use std::time::Instant;

#[derive(clap::Args)]
pub struct Evaluation {
    target: Option<String>,
    /// Record activated clauses from successful searches as JSONL. Use .gz for gzip output.
    #[arg(long)]
    trace_out: Option<std::path::PathBuf>,
    /// Choose the activation ordering for this experiment.
    #[arg(long, value_enum)]
    policy: Option<crate::saturation::scorer::Policy>,
    /// Maximum number of module searches in flight.
    #[arg(short = 'j', long)]
    jobs: Option<std::num::NonZeroUsize>,
    /// Counts of consecutive anonymous propositions to omit, e.g. 0,1,2.
    #[arg(long,default_value="0,1",value_parser=parse_modes)]
    skip: Modes,
    /// Stop on the first unsuccessful search.
    #[arg(long)]
    fail_fast: bool,
    /// Seconds allowed per search.
    #[arg(long, default_value_t = 1.0)]
    timeout: f32,
    /// Nonfactual activation budget per search.
    #[arg(long,default_value_t=2000,value_parser=clap::value_parser!(i32).range(1..))]
    activations: i32,
    #[arg(long)]
    shallow: bool,
    #[arg(long)]
    timing: bool,
}

#[derive(Clone)]
struct Modes(Vec<usize>);
fn parse_modes(raw: &str) -> Result<Modes, String> {
    let raw = raw.trim();
    let split = if raw.len() > 1 && raw.starts_with('0') && !raw.contains(',') {
        raw.chars().map(|c| c.to_string()).collect::<Vec<_>>()
    } else {
        raw.split(',').map(|s| s.trim().to_owned()).collect()
    };
    let mut modes = Vec::new();
    for value in split {
        let n = value
            .parse::<usize>()
            .map_err(|_| "expected nonnegative skip counts")?;
        if !modes.contains(&n) {
            modes.push(n);
        }
    }
    Ok(Modes(modes))
}
#[derive(Default)]
struct Score {
    work: crate::saturation::prover::SearchMeasurement,
    ineligible: usize,
    attempts: usize,
    successes: usize,
    inconsistent: usize,
    failures: std::collections::BTreeMap<String, usize>,
    seconds: f64,
}
impl Evaluation {
    pub fn run(&self, library: Option<&Path>) -> Result<(), String> {
        let mut target = self.target.clone();
        let (first, last) = parse_location(&mut target, None, None);
        if first == Some(0) || last.is_some_and(|end| end < first.unwrap_or(1)) {
            return Err("expected a positive line or ordered range".into());
        }
        if !self.timeout.is_finite() || self.timeout <= 0.0 {
            return Err("expected a positive finite timeout".into());
        }
        let config = ProjectConfig {
            cache_policy: CachePolicy::ReadOnly,
            use_certs: true,
            verify: false,
            check_hashes: false,
        };
        let mut verifier = Verifier::with_config(config, target, false);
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
        let output = self
            .trace_out
            .as_deref()
            .map(TraceOutput::create)
            .transpose()
            .map_err(|e| format!("cannot create trace file: {e}"))?;
        for &skip in &self.skip.0 {
            let mut score = Score::default();
            let started = Instant::now();
            self.evaluate(project, &targets, skip, &mut score, output.as_ref())?;
            println!(
                "Evaluation skip {skip}  {}/{} solved  failures {:?}",
                score.successes, score.attempts, score.failures
            );
            if score.inconsistent > 0 {
                println!("{} inconsistent outcomes included", score.inconsistent);
            }
            if skip > 0 {
                println!("{} ineligible", score.ineligible);
            }
            let work = &score.work;
            println!("{} activations  {} nonfactual selections  {} generated  {} rejected  {} simplified away  {} submitted  peak queue {}",work.activations,work.nonfactual,work.generated,work.rejected,work.simplified,work.submitted,work.peak);
            if self.timing {
                println!(
                    "Worker seconds  active inference {:.4}  queue insertion {:.4}",
                    work.inference.as_secs_f64(),
                    work.enqueue.as_secs_f64()
                );
                println!(
                    "Load {:.4}s  evaluation {:.4}s  search {:.4}s",
                    prepared.timings.total().as_secs_f64(),
                    started.elapsed().as_secs_f64(),
                    score.seconds
                );
            }
            if self.fail_fast && !score.failures.is_empty() {
                break;
            }
        }
        if let Some(output) = output {
            output
                .finish()
                .map_err(|e| format!("cannot flush trace file: {e}"))?;
        }
        Ok(())
    }
    fn evaluate(
        &self,
        project: &Project,
        targets: &[&ModuleRef],
        skip: usize,
        total: &mut Score,
        output: Option<&TraceOutput>,
    ) -> Result<(), String> {
        use std::sync::{
            atomic::{AtomicUsize, Ordering},
            OnceLock,
        };
        let count = self
            .jobs
            .or_else(|| std::thread::available_parallelism().ok())
            .map_or(1, |n| n.get())
            .min(targets.len());
        if count <= 1 || self.fail_fast {
            for target in targets {
                self.module(project, target, skip, total, output)?;
                if self.fail_fast && !total.failures.is_empty() {
                    break;
                }
            }
            return Ok(());
        }
        let mut order: Vec<_> = (0..targets.len()).collect();
        // Use the number of source goals as an upper bound. Never read
        // certificate files a second time solely to compute a schedule.
        order.sort_by_cached_key(|&i| {
            std::cmp::Reverse(
                project
                    .get_env_by_ref(targets[i])
                    .map_or(0, |e| e.goal_count()),
            )
        });
        let next = AtomicUsize::new(0);
        let results: Vec<_> = targets.iter().map(|_| OnceLock::new()).collect();
        std::thread::scope(|scope| {
            for _ in 0..count {
                scope.spawn(|| {
                    while let Some(&i) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
                        let mut score = Score::default();
                        let result = self
                            .module(project, targets[i], skip, &mut score, output)
                            .map(|_| score);
                        assert!(results[i].set(result).is_ok());
                    }
                });
            }
        });
        for result in results {
            let score = result.into_inner().expect("module evaluated")?;
            total.work.merge(score.work);
            total.seconds += score.seconds;
            total.attempts += score.attempts;
            total.successes += score.successes;
            total.inconsistent += score.inconsistent;
            total.ineligible += score.ineligible;
            for (key, n) in score.failures {
                *total.failures.entry(key).or_default() += n;
            }
        }
        Ok(())
    }
    fn module(
        &self,
        project: &Project,
        target: &ModuleRef,
        skip: usize,
        score: &mut Score,
        output: Option<&TraceOutput>,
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
        let mut target_text = self.target.clone();
        let (first, last) = parse_location(&mut target_text, None, None);
        for node in env.iter_goals() {
            let goal = node.goal()?;
            // Match repeated names by occurrence. Never feed a stored proof to search.
            let Some(cert) = saved.check_next(&goal.name, |_| Ok::<_, String>(()))? else {
                continue;
            };
            // Consume the occurrence even for a skipped line, so a later
            // anonymous goal cannot accidentally inherit its predecessor's record.
            if let Some(from) = first {
                let line = goal.first_line + 1;
                if line < from || line > last.unwrap_or(from) {
                    continue;
                }
            }
            let Some(lines) = cert.proof else {
                continue;
            };
            if skip == 0 && lines.is_empty() {
                continue;
            }
            let Some(locals) = node.evaluation_facts(skip) else {
                score.ineligible += 1;
                continue;
            };
            let mut processor =
                Processor::with_policy(project, &goal.proof_scope, None, self.policy)?;
            processor.ingest_prefix(locals.into_iter())?;
            let mut processor = processor.with_goal(&goal)?;
            if output.is_some() {
                processor.enable_trace();
            }
            let start = Instant::now();
            let (outcome, work) = processor.measured_search(params);
            score.work.merge(work);
            score.seconds += start.elapsed().as_secs_f64();
            score.attempts += 1;
            let success = matches!(outcome, Outcome::Success | Outcome::Inconsistent);
            match outcome {
                Outcome::Success => {
                    processor
                        .checked_certificate(project, &node, None)
                        .map_err(|e| format!("{target} {}: {e}", goal.name))?;
                    score.successes += 1;
                }
                Outcome::Inconsistent => {
                    score.successes += 1;
                    score.inconsistent += 1;
                }
                Outcome::Error(error) => return Err(error),
                Outcome::Interrupted => return Err("evaluation interrupted".into()),
                ref other => {
                    *score.failures.entry(other.to_string()).or_default() += 1;
                    if self.fail_fast {
                        break;
                    }
                }
            }
            if let Some(writer) = output.filter(|_| success) {
                use clap::ValueEnum;
                let policy = self
                    .policy
                    .and_then(|p| p.to_possible_value())
                    .map(|v| v.get_name().to_owned())
                    .unwrap_or_else(|| {
                        if cfg!(feature = "onnx") {
                            "onnx".into()
                        } else {
                            "handcrafted".into()
                        }
                    });
                let meta = TraceSearch {
                    module: target.to_string(),
                    goal: &goal.name,
                    goal_first_line: goal.first_line + 1,
                    goal_last_line: goal.last_line + 1,
                    skip,
                    policy,
                    outcome: outcome.to_string(),
                };
                writer
                    .write(&meta, &processor)
                    .map_err(|e| format!("cannot write trace: {e}"))?;
            }
        }
        Ok(())
    }
}

#[test]
fn evaluation_has_a_short_independent_deadline() {
    use clap::Parser;
    #[derive(Parser)]
    struct Args {
        #[command(flatten)]
        options: Evaluation,
    }
    assert_eq!(Args::parse_from(["eval"]).options.timeout, 1.0);
    for policy in ["onnx", "handcrafted", "depth-first", "onnx-no-shallow"] {
        assert!(Args::parse_from(["eval", "--policy", policy])
            .options
            .policy
            .is_some());
    }
    assert!(Args::try_parse_from(["eval", "--policy", "unknown"]).is_err());
    assert_eq!(
        Args::parse_from(["eval", "--timeout", "2.5"])
            .options
            .timeout,
        2.5
    );
}

#[test]
fn evaluation_target_splits_an_inclusive_range() {
    let mut target = Some("group.laws:7-10".to_string());
    assert_eq!(parse_location(&mut target, None, None), (Some(7), Some(10)));
    assert_eq!(target.as_deref(), Some("group.laws"));
}

#[derive(serde::Serialize)]
struct TraceSearch<'a> {
    module: String,
    goal: &'a str,
    goal_first_line: u32,
    goal_last_line: u32,
    skip: usize,
    policy: String,
    outcome: String,
}
#[derive(serde::Serialize)]
struct TraceRow<'a> {
    schema: &'static str,
    #[serde(flatten)]
    search: &'a TraceSearch<'a>,
    activation_index: usize,
    used_in_final_proof: bool,
    #[serde(flatten)]
    step: &'a crate::saturation::prover::Activation,
}
use std::fs::File;
use std::io::{self, BufWriter, Write};
const TRACE_SCHEMA: &str = "acorn-activated-step-trace-v2";
const TRACE_FEATURE_VECTOR: [&str; 9] = [
    "is_contradiction",
    "atom_count",
    "is_counterfactual",
    "is_hypothetical",
    "is_factual",
    "is_assumption",
    "is_negated_goal",
    "proof_size",
    "depth",
];
enum TraceStream {
    Plain(BufWriter<File>),
    Gzip(flate2::write::GzEncoder<BufWriter<File>>),
}
struct TraceOutput(std::sync::Mutex<TraceStream>);
impl TraceOutput {
    fn create(path: &Path) -> io::Result<Self> {
        let gzip = path.extension().is_some_and(|ext| ext == "gz");
        let meta_path = match path
            .file_name()
            .and_then(|s| s.to_str())
            .and_then(|s| s.strip_suffix(".jsonl.gz"))
        {
            Some(base) => path.with_file_name(format!("{base}.meta.json")),
            None => path.with_extension("meta.json"),
        };
        let file = File::create_new(path)?;
        let save_metadata = || -> io::Result<()> {
            let mut meta = File::create_new(meta_path)?;
            let data =
                serde_json::json!({"schema": TRACE_SCHEMA, "feature_vector":TRACE_FEATURE_VECTOR});
            serde_json::to_writer(&mut meta, &data)?;
            meta.flush()
        };
        if let Err(e) = save_metadata() {
            drop(file);
            let _ = std::fs::remove_file(path);
            return Err(e);
        }
        let file = BufWriter::new(file);
        Ok(Self(std::sync::Mutex::new(if gzip {
            TraceStream::Gzip(flate2::write::GzEncoder::new(
                file,
                flate2::Compression::fast(),
            ))
        } else {
            TraceStream::Plain(file)
        })))
    }
    fn write(&self, search: &TraceSearch<'_>, processor: &Processor) -> io::Result<()> {
        let mut out = self
            .0
            .lock()
            .map_err(|_| io::Error::other("trace interrupted"))?;
        let out: &mut dyn Write = match &mut *out {
            TraceStream::Plain(w) => w,
            TraceStream::Gzip(w) => w,
        };
        for (activation_index, (step, used_in_final_proof)) in
            processor.labeled_activations().enumerate()
        {
            serde_json::to_writer(
                &mut *out,
                &TraceRow {
                    schema: TRACE_SCHEMA,
                    search,
                    activation_index,
                    used_in_final_proof,
                    step,
                },
            )?;
            out.write_all(b"\n")?;
        }
        Ok(())
    }
    fn finish(self) -> io::Result<()> {
        match self
            .0
            .into_inner()
            .map_err(|_| io::Error::other("trace interrupted"))?
        {
            TraceStream::Plain(mut file) => file.flush(),
            TraceStream::Gzip(writer) => writer.finish()?.flush(),
        }
    }
}
