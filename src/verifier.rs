//! Verification entry point shared by the command-line tools.
mod evaluation;
use crate::builder::{BuildEvent, BuildMetrics, BuildStatus};
use crate::maybe_owned::MaybeOwned;
use crate::persistent_cache::CachePolicy;
use crate::project::{Project, ProjectConfig};
pub use evaluation::Evaluation;
use std::path::Path;
use std::process::ExitCode;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifierMode {
    /// Bypass cached proofs and hints.
    Full,
    /// Reuse completed builds and save verified results.
    Standard,
    /// Reprove every goal with any available premise hints.
    Filtered,
}

impl VerifierMode {
    pub fn config(self) -> ProjectConfig {
        match self {
            Self::Full => ProjectConfig::fresh(),
            Self::Standard | Self::Filtered => ProjectConfig {
                check_hashes: self == Self::Standard,
                use_certs: false,
                ..ProjectConfig::default()
            },
        }
    }
}

/// Elapsed wall time for disjoint phases of a verification run.
#[derive(Clone, Copy, Debug, Default)]
pub struct VerifierTimings {
    /// Discovery and project setup, including cache initialization.
    pub setup: std::time::Duration,
    /// Parsing and elaborating targets and their imports.
    pub load: std::time::Duration,
    /// Traversing obligations, checking certificates and any new searches.
    pub verification: std::time::Duration,
}
impl VerifierTimings {
    pub fn total(&self) -> std::time::Duration {
        self.setup + self.load + self.verification
    }

    pub fn certificates_per_second(&self, checked: usize) -> Option<f64> {
        (!self.verification.is_zero() && checked != 0)
            .then(|| checked as f64 / self.verification.as_secs_f64())
    }
}

/// A successful verification with source ranges in delivery order.
#[derive(Debug)]
pub struct VerifierOutput {
    pub status: BuildStatus,
    pub metrics: BuildMetrics,
    pub events: Vec<BuildEvent>,
    pub timings: VerifierTimings,
}

impl VerifierOutput {
    /// Count reported ranges independently of the number of searches.
    pub fn num_verified(&self) -> usize {
        self.events
            .iter()
            .filter(|event| event.verified.is_some())
            .count()
    }
}

#[derive(Clone, Default)]
struct RunOptions {
    include_pending: bool,
    timing: bool,
    check_jobs: Option<std::num::NonZeroUsize>,
    strict: bool,
    training_dir: Option<std::path::PathBuf>,
    line: Option<u32>,
    range_end: Option<u32>,
    certificate: Option<crate::certificate::Certificate>,
    print_proof: bool,
    shallow: bool,
    trace_steps: bool,
    found_proof: bool,
    goal_index: Option<std::num::NonZeroUsize>,
    activations: Option<i32>,
    dataset: bool,
    fail_fast: bool,
    force_search: bool,
    update_version: bool,
    timeout: Option<f32>,
}

/// Configuration for one verification run. Each invocation discovers its
/// project afresh and keeps the resulting evidence local to that run.
pub struct Verifier {
    config: ProjectConfig,
    target: Option<String>,
    named_module: bool,
    library: Option<std::path::PathBuf>,
    append_to: Option<std::path::PathBuf>,
    options: RunOptions,
}

/// Targets are registered before the builder borrows the project. Retain
/// load failures so full builds can still emit localized elaboration diagnostics.
/// Execution consumes the run. The event handler borrows the project only
/// until the builder returns, so owned projects are released on every exit.
struct PreparedVerification<'p> {
    project: MaybeOwned<'p, Project>,
    options: RunOptions,
    targeted: bool,
    filtered: bool,
    load_failure: Option<String>,
    timings: VerifierTimings,
}

impl Verifier {
    /// A target may be a module or file. An absent target selects the entire library.
    pub fn new(mode: VerifierMode, target: Option<String>, dataset: bool) -> Self {
        Self::with_config(mode.config(), target, dataset)
    }

    pub fn with_config(config: ProjectConfig, target: Option<String>, dataset: bool) -> Self {
        Self {
            config,
            target,
            named_module: false,
            library: None,
            append_to: None,
            options: RunOptions {
                dataset,
                ..Default::default()
            },
        }
    }

    /// Bound parallel module checks and certificate generation. Single-goal checks stay serial.
    pub fn with_check_jobs(mut self, jobs: std::num::NonZeroUsize) -> Self {
        self.options.check_jobs = Some(jobs);
        self
    }
    /// Stop verification at the first unsuccessful goal, including a search warning.
    pub fn with_fail_fast(mut self, enabled: bool) -> Self {
        self.options.fail_fast = enabled;
        self
    }

    /// Override the full search time per goal, in seconds. Checked before project loading.
    pub fn with_timeout(mut self, seconds: Option<f32>) -> Self {
        self.options.timeout = seconds;
        self
    }

    /// Reject explicit axioms throughout the selected dependency closure.
    pub fn with_strict(mut self, enabled: bool) -> Self {
        self.options.strict = enabled;
        self
    }

    /// Deliver proof output through the same handler as other build messages.
    pub fn with_print_proof(mut self, enabled: bool) -> Self {
        self.options.print_proof = enabled && !self.options.found_proof;
        self
    }

    /// Compatibility spelling for final proof output.
    pub fn with_verbose(self, enabled: bool) -> Self {
        self.with_print_proof(enabled)
    }

    /// Show the search derivation after successful verification.
    pub fn with_found_proof(mut self, enabled: bool) -> Self {
        self.options.found_proof = enabled;
        self
    }

    /// Include activated clauses in output for a single selected line.
    pub fn with_activation_trace(mut self, enabled: bool) -> Self {
        self.options.trace_steps = enabled;
        self
    }

    /// Restrict new proof searches, including guided attempts, to shallow inferences.
    pub fn with_shallow(mut self, enabled: bool) -> Self {
        self.options.shallow = enabled;
        self
    }

    /// Bound nonfactual activations for a full search.
    pub fn with_activations(mut self, count: Option<i32>) -> Self {
        self.options.activations = count;
        self
    }

    /// Select an obligation within a single line, retaining sibling order.
    pub fn with_goal_index(mut self, goal: Option<std::num::NonZeroUsize>) -> Self {
        self.options.goal_index = goal;
        self
    }

    /// Supply proof lines for one selected obligation in strict replay mode.
    pub fn with_certificate(mut self, cert: crate::certificate::Certificate) -> Self {
        self.options.certificate = Some(cert);
        self
    }

    /// Include goals whose starting lines fall in this inclusive interval.
    pub fn with_range_end(mut self, end: Option<u32>) -> Self {
        self.options.range_end = end;
        self
    }
    /// Check only the goal at a one-based source line in the selected target.
    pub fn with_line(mut self, line: u32) -> Self {
        self.options.line = Some(line);
        self
    }

    /// Enable training data collection for the standalone verification tool.
    pub fn with_dataset(mut self, enabled: bool) -> Self {
        self.options.dataset = enabled;
        self
    }

    /// Interpret the target as a module even if its last component is named ac.
    pub fn for_module(mode: VerifierMode, module: String, dataset: bool) -> Self {
        Self {
            named_module: true,
            ..Self::new(mode, Some(module), dataset)
        }
    }

    /// Consume the command configuration when executing the CLI.
    pub fn run(self) -> ExitCode {
        match std::env::current_dir() {
            Ok(start) => self.run_from(&start),
            Err(error) => {
                eprintln!("error loading library: {}", error);
                ExitCode::FAILURE
            }
        }
    }

    /// Start discovery and resolve relative file arguments at the supplied directory.
    pub fn run_from(self, start: &Path) -> ExitCode {
        match self.verify_from(start) {
            Ok(_) => ExitCode::SUCCESS,
            Err(message) => {
                eprintln!("{}", message);
                ExitCode::FAILURE
            }
        }
    }

    /// Run a verification from an explicit directory without terminating the process.
    pub fn verify_from(&self, start: &Path) -> Result<(BuildStatus, BuildMetrics), String> {
        self.prepare(start)?
            .execute(
                |project, event| {
                    if let Some(message) = event.formatted_log(project) {
                        println!("{message}");
                    }
                },
                true,
            )
            .map(|(status, metrics, _)| (status, metrics))
    }

    /// Capture events instead of printing progress or aggregate statistics.
    pub fn verify_with_events(&self, start: &Path) -> Result<VerifierOutput, String> {
        self.prepare(start)?.capture()
    }

    /// Verify all registered targets of a loaded project using its existing policy.
    /// This does not discover a library, register new targets or take ownership.
    pub fn verify_loaded(project: &Project) -> Result<VerifierOutput, String> {
        PreparedVerification {
            project: MaybeOwned::Borrowed(project),
            options: RunOptions::default(),
            targeted: false,
            filtered: project.uses_hints_only(),
            load_failure: None,
            timings: Default::default(),
        }
        .capture()
    }

    /// Validate input policy before discovery or any reads from standard input.
    /// Load the selected sources and imports without entering the checker.
    pub fn profile_load(&self, start: &Path) -> Result<(VerifierTimings, usize), String> {
        let prepared = self.prepare(start)?;
        if let Some(error) = prepared.load_failure {
            return Err(error);
        }
        let project = prepared.project.as_ref();
        if let Some((id, err)) = project.errors().first() {
            return Err(format!(
                "{}: {err}",
                project
                    .module_source_path(*id)
                    .unwrap_or_else(|| "source".to_string())
            ));
        }
        let count = project.iter_modules().count();
        std::hint::black_box(project);
        Ok((prepared.timings, count))
    }

    fn prepare(&self, start: &Path) -> Result<PreparedVerification<'static>, String> {
        if self.options.goal_index.is_some()
            && (self.options.line.is_none() || self.options.range_end.is_some())
        {
            return Err("--goal requires a single line".into());
        }
        if self.options.found_proof && (self.options.range_end.is_some() || self.config.verify) {
            return Err(
                "--print-proof requires a single selected line and an active proof search".into(),
            );
        }
        if self.options.shallow && self.config.verify {
            return Err("--shallow requires an active proof search".into());
        }
        if self.options.trace_steps
            && (self.options.line.is_none()
                || self.options.range_end.is_some()
                || self.config.verify)
        {
            return Err("--verbose requires a single line and an active proof search".into());
        }
        if self
            .options
            .activations
            .is_some_and(|n| n <= 0 || self.config.verify)
        {
            return Err("--activations requires a positive count and an active search".into());
        }
        if let Some(t) = self.options.timeout {
            if !t.is_finite() || t <= 0.0 || self.config.verify {
                return Err(
                    "--timeout requires positive finite seconds and an active proof search".into(),
                );
            }
        }
        if self.options.force_search
            && self.config.cache_policy == CachePolicy::ReadWrite
            && (self.options.line.is_some() || self.target.as_deref() == Some("-"))
        {
            return Err("--save-results requires complete modules".into());
        }
        if let Some(end) = self.options.range_end {
            if !self.options.line.is_some_and(|start| start <= end)
                || self.options.certificate.is_some()
            {
                return Err(
                    "expected an ascending line range without a certificate override".into(),
                );
            }
        }
        if let Some(cert) = &self.options.certificate {
            if !self.config.verify || self.options.line.is_none() || cert.proof.is_none() {
                return Err("--cert requires reverify, a line, and a proof".into());
            }
        }
        let from_stdin = !self.named_module && self.target.as_deref() == Some("-");
        if let Some(line) = self.options.line {
            crate::builder::Builder::editor_line(line)?;
            if self.target.is_none() || from_stdin || self.options.dataset {
                return Err(
                    "--line requires a target module or file without data collection".into(),
                );
            }
        }
        if self.config.verify && from_stdin {
            return Err("--verify needs a named source with saved certificates".into());
        }
        if self.append_to.is_some() && !from_stdin {
            return Err("--append-to requires '-' as the target".into());
        }
        let config = if from_stdin {
            self.config.for_stdin()
        } else {
            self.config
        };
        let filtered = config.uses_hints_only();
        let setup_start = std::time::Instant::now();
        let mut project = Project::with_library(start, self.library.as_deref(), config)
            .map_err(|error| format!("error loading library: {}", error))?;
        let writes = config.use_certs
            && config.cache_policy == CachePolicy::ReadWrite
            && !config.verify
            && self.options.line.is_none();
        if self.options.update_version && !writes {
            return Err("--update-version requires a writable verification run".into());
        }
        project.check_project_format(writes, self.options.update_version)?;
        project.local_certificates |= self.options.update_version;
        project.reject_axioms = self.options.strict;
        if self.options.strict {
            project.check_hashes = false;
        }
        let setup = setup_start.elapsed();
        let load_start = std::time::Instant::now();
        let targeted = self.target.is_some();
        let mut load_failure = None;
        let infer_line = self.options.found_proof && self.options.line.is_none();
        if infer_line && (from_stdin || !targeted) {
            return Err(
                "--print-proof requires an explicit line or a target with exactly one goal".into(),
            );
        }
        if let Some(target) = &self.target {
            if from_stdin {
                let text = self.read_stdin(start)?;
                if let Err(error) = project.add_stdin_target(text) {
                    load_failure = Some(format!("error loading standard input: {error}"));
                }
            } else if !self.named_module && target.ends_with(".ac") {
                if self.options.include_pending && self.options.line.is_none() {
                    project
                        .load_pending(Some(&start.join(target)))
                        .map_err(|e| e.to_string())?;
                }
                project
                    .add_target_by_path(&start.join(target))
                    .map_err(|error| format!("error loading file: {}", error))?;
            } else if let Err(error) = project.try_add_target_by_name(target) {
                load_failure = Some(format!("error loading module {target}: {error}"));
            }
        } else {
            project
                .load_sources(self.options.check_jobs.map_or(1, |n| n.get()))
                .map_err(|error| format!("error loading project: {}", error))?;
        }

        if self.options.include_pending && self.options.line.is_none() && !targeted {
            project.load_pending(None).map_err(|e| e.to_string())?;
        }

        if targeted {
            if let Some((module, error)) = project.circular_import() {
                return Err(format!(
                    "{}, line {}: {error}Build failed.",
                    project.display_path(module),
                    error.range().start.line + 1
                ));
            }
        }

        let mut options = self.options.clone();
        if infer_line {
            if let Some(error) = load_failure {
                return Err(error);
            }
            let target = project.only_target()?;
            let env = project
                .get_env_by_ref(target)
                .ok_or_else(|| format!("cannot load {target}"))?;
            let mut goals = env.iter_goals();
            let err = "--print-proof requires exactly one goal without a line selection";
            let goal = goals.next().ok_or(err)?.goal()?;
            if goals.next().is_some() {
                return Err(err.into());
            }
            options.line = Some(goal.first_line + 1);
        }
        Ok(PreparedVerification {
            project: MaybeOwned::Owned(Box::new(project)),
            options,
            targeted,
            filtered,
            load_failure,
            timings: VerifierTimings {
                setup,
                load: load_start.elapsed(),
                ..Default::default()
            },
        })
    }

    fn read_stdin(&self, start: &Path) -> Result<String, String> {
        use std::io::{IsTerminal, Read};
        let mut input = std::io::stdin().lock();
        if input.is_terminal() {
            return Err("pipe source into verify - to read standard input".into());
        }
        let mut text = match &self.append_to {
            Some(path) => {
                let mut base = std::fs::read_to_string(start.join(path)).map_err(|e| {
                    format!("error reading --append-to file {}: {e}", path.display())
                })?;
                if !base.is_empty() && !base.ends_with('\n') {
                    base.push('\n');
                }
                base
            }
            None => String::new(),
        };
        input
            .read_to_string(&mut text)
            .map_err(|e| format!("error reading standard input: {e}"))?;
        Ok(text)
    }
}

impl PreparedVerification<'_> {
    fn capture(self) -> Result<VerifierOutput, String> {
        let mut events = Vec::new();
        let (status, metrics, timings) = self.execute(|_, event| events.push(event), false)?;
        Ok(VerifierOutput {
            status,
            metrics,
            events,
            timings,
        })
    }

    fn execute(
        mut self,
        mut handler: impl FnMut(&Project, BuildEvent),
        print_stats: bool,
    ) -> Result<(BuildStatus, BuildMetrics, VerifierTimings), String> {
        let project = self.project.as_ref();
        let mut builder =
            crate::builder::Builder::for_project(project, |event| handler(project, event));
        builder.include_declarations = !print_stats;
        builder.discard_replayed_proofs = self.options.line.is_none();
        builder.module_timings = (self.options.timing && print_stats).then(Vec::new);
        builder.check_jobs = self.options.check_jobs.map_or(1, |n| n.get());
        builder.log_when_slow = self.filtered;
        builder.verbose = self.options.print_proof;
        builder.exit_on_warning = self.options.fail_fast;
        builder.timeout = self.options.timeout;
        builder.activations = self.options.activations;
        builder.shallow_search = self.options.shallow;
        builder.trace_steps = self.options.trace_steps;
        builder.found_proof = self.options.found_proof;
        builder.goal_index = self.options.goal_index;
        builder.fresh_certificates = self.options.force_search;
        builder.operation = if self.options.force_search {
            "reproved"
        } else if self.options.training_dir.is_some() {
            "reverified"
        } else {
            "verified"
        };
        builder.cert_override = self.options.certificate.clone();
        builder.log_secondary_errors = self.targeted;
        if let Some(line) = self.options.line {
            if let Some(error) = self.load_failure.take() {
                return Err(error);
            }
            builder.select_target_line(line, project)?;
            builder.range_end = self
                .options
                .range_end
                .map(crate::builder::Builder::editor_line)
                .transpose()?;
        }
        if let Some(dir) = self.options.training_dir.as_ref() {
            builder
                .set_training_output_dir(dir)
                .map_err(|err| format!("cannot open training output {}: {err}", dir.display()))?;
        }
        if self.options.dataset {
            builder.create_dataset();
        }

        let start = std::time::Instant::now();
        project.build(&mut builder);
        self.timings.verification = start.elapsed();
        if print_stats {
            builder.metrics.print_stats(builder.status);
            if self.options.timing {
                if let Some(mut times) = builder.module_timings.take() {
                    times.sort_by_key(|m| std::cmp::Reverse(m.elapsed));
                    for m in times.iter().take(10) {
                        println!(
                            "Module {}  {:.4}s  {} goals  {} certificates  {} searches",
                            m.module,
                            m.elapsed.as_secs_f64(),
                            m.goals,
                            m.checked,
                            m.searches
                        );
                    }
                }
                let t = self.timings;
                println!("Timing (wall seconds)  setup {:.4}  load {:.4}  verification {:.4}  total {:.4}",t.setup.as_secs_f64(),t.load.as_secs_f64(),t.verification.as_secs_f64(),t.total().as_secs_f64());
                if builder.metrics.searches_total == 0 {
                    if let Some(rate) =
                        t.certificates_per_second(builder.metrics.cached_certs as usize)
                    {
                        println!("{rate:.1} certificates/second during verification");
                    }
                }
            }
        }
        let succeeded = builder.status.is_good();
        let fell_back = self.filtered && builder.metrics.hint_fallbacks > 0;
        if let Some(dataset) = builder.dataset {
            dataset.save();
        }
        if !succeeded {
            return Err(self
                .load_failure
                .unwrap_or_else(|| "verification failed".into()));
        }
        if self.options.update_version {
            project.update_project_format()?;
        }
        if print_stats && fell_back {
            eprintln!(
                "Warning: {} filtered searches required full search.",
                builder.metrics.hint_fallbacks
            );
        }
        Ok((builder.status, builder.metrics, self.timings))
    }
}

#[derive(Default, clap::Args)]
pub struct VerificationArgs {
    #[clap(skip)]
    include_pending: bool,
    /// Discover and check new proofs without using saved evidence.
    #[clap(long,conflicts_with_all=["cache","filtered","certs","verify","generate_training","no_cache","read_only","ignore_hash"])]
    force_search: bool,
    /// Upgrade the source project format after successful verification.
    #[clap(long, global = true)]
    update_version: bool,
    /// Save fresh checked proofs for complete modules.
    #[clap(long, requires = "force_search")]
    save_results: bool,
    /// Limit a single source line to one obligation, counting from one.
    #[clap(long)]
    goal: Option<std::num::NonZeroUsize>,
    /// Display the proof found for a single goal.
    #[clap(long)]
    print_proof: bool,

    /// Report wall time for setup, source loading and verification.
    #[clap(long)]
    timing: bool,
    /// Maximum workers for loading sources and verifying certificate modules.
    #[clap(short = 'j', long)]
    jobs: Option<std::num::NonZeroUsize>,
    /// Check unchanged modules even when their source hashes match.
    #[clap(long = "ignore-hash")]
    ignore_hash: bool,

    /// Read existing certificates without saving changes.
    #[clap(long = "read-only")]
    read_only: bool,

    /// Stop after the first verification warning.
    #[clap(long)]
    fail_fast: bool,

    // Source policy belongs to the read-only check command.
    #[clap(skip)]
    strict: bool,

    /// Replay saved certificates read-only and export each checked proof to a new file.
    #[clap(long,value_name="DIR",conflicts_with_all=["cache","filtered","no_cache","append_to"])]
    generate_training: Option<std::path::PathBuf>,

    /// Select the library root or source directory, overriding VENTICORN_LIBRARY.
    #[clap(long = "lib", value_name = "DIR", global = true)]
    library: Option<std::path::PathBuf>,

    /// Verify a module, an .ac file or piped source (-). Append :LINE or :START-END for a selection.
    /// Piped source is verified without caching.
    target: Option<String>,
    #[clap(value_name = "LINE", requires = "target")]
    position: Option<u32>,

    /// Verify piped input after the contents of FILE in memory. Requires target -.
    #[clap(
        long,
        value_name = "FILE",
        requires = "target",
        conflicts_with = "module"
    )]
    append_to: Option<std::path::PathBuf>,

    /// Verify one module (compatible with the positional module argument).
    #[clap(long, conflicts_with = "target")]
    module: Option<String>,

    /// Reuse validated proof results and save completed builds for future runs.
    #[clap(long, conflicts_with = "no_cache")]
    cache: bool,

    /// Reprove every goal using saved premise hints. Warn if full search was needed.
    #[clap(long, visible_alias="nohash", conflicts_with_all = ["cache", "no_cache"])]
    filtered: bool,

    /// Restrict new proof searches to shallow inferences.
    #[clap(long)]
    shallow: bool,

    /// Show activated clauses and the final contradiction for one source line.
    #[clap(long)]
    verbose: bool,

    /// Limit nonfactual activations in each full search.
    #[clap(long,value_name="COUNT",value_parser=clap::value_parser!(i32).range(1..))]
    activations: Option<i32>,

    /// Override the time allowed for each full proof search.
    #[clap(long, value_name = "SECONDS")]
    timeout: Option<f32>,

    /// Search afresh and check certificates without loading or saving proofs.
    #[clap(long, visible_alias = "full")]
    no_cache: bool,

    /// Check proofs individually without the whole-module replay shortcut.
    #[clap(long, visible_alias = "concrete", conflicts_with_all = ["cache", "filtered"])]
    certs: bool,

    /// Check saved certificates without searching for or writing proofs.
    #[clap(long="reverify", visible_alias="verify",conflicts_with_all=["cache","filtered","no_cache","append_to"])]
    verify: bool,
}

/// Accept module:start-end, module:line and file:line as well as the two separate line forms.
/// A drive prefix or a colon in a directory name belongs to the path.
pub fn parse_location(
    target: &mut Option<String>,
    position: Option<u32>,
    flag: Option<u32>,
) -> (Option<u32>, Option<u32>) {
    let fail =
        |msg: &str| -> ! { clap::Error::raw(clap::error::ErrorKind::ValueValidation, msg).exit() };
    let mut line = flag;
    let mut end = None;
    if let Some(pos) = position {
        if line.replace(pos).is_some() {
            fail("specify a line only once");
        }
    }
    if let Some(name) = target {
        if let Some((base, suffix)) = name.rsplit_once(':') {
            let suffix = match suffix.split_once('-') {
                Some((first, last)) if first.bytes().all(|b| b.is_ascii_digit()) => {
                    end = Some(last.parse().unwrap_or_else(|_| fail("invalid range end")));
                    first
                }
                _ => suffix,
            };
            if suffix.bytes().all(|b| b.is_ascii_digit()) {
                if base.is_empty() || line.is_some() {
                    fail("expected one target and one line");
                }
                line = Some(
                    suffix
                        .parse()
                        .unwrap_or_else(|_| fail("invalid source line")),
                );
                name.truncate(base.len());
            }
        }
    }
    (line, end)
}

impl VerificationArgs {
    pub fn with_position(mut self, position: Option<u32>) -> Self {
        self.position = position;
        self
    }
    pub fn take_location(&mut self, flag: Option<u32>) -> (Option<u32>, Option<u32>) {
        let target = if self.module.is_some() {
            &mut self.module
        } else {
            &mut self.target
        };
        parse_location(target, self.position.take(), flag)
    }

    pub fn library(&self) -> Option<&std::path::Path> {
        self.library.as_deref()
    }

    /// Inspect one saved proof using the same target resolution as verification.
    pub fn select(
        self,
        start: &Path,
        target: String,
        line: u32,
    ) -> Result<Vec<crate::project::SelectedGoal>, String> {
        match self.inspect_line(start, target, line)? {
            crate::project::Selection::Goals(goals) => Ok(goals),
            crate::project::Selection::Citation(_) => Err(format!("no goal at line {line}")),
        }
    }

    /// Resolve a citation or a list of obligations using one read-only snapshot.
    pub fn inspect_line(
        self,
        start: &Path,
        target: String,
        line: u32,
    ) -> Result<crate::project::Selection, String> {
        if target == "-" {
            return Err("selection requires a module or file".into());
        }
        let index = crate::builder::Builder::editor_line(line)?;
        let mut verifier = Self {
            target: Some(target),
            library: self.library,
            ..Self::default()
        }
        .verifier();
        verifier.config.cache_policy = CachePolicy::ReadOnly;
        let prepared = verifier.prepare(start)?;
        if let Some(error) = prepared.load_failure {
            return Err(error);
        }
        let project = prepared.project.as_ref();
        if let Some(citation) = project.select_citation(project.only_target()?, index) {
            return Ok(crate::project::Selection::Citation(citation));
        }
        let goals = project.select_goals(project.only_target()?, index)?;
        if goals.is_empty() {
            return Err(format!("no goal at line {line}"));
        }
        Ok(crate::project::Selection::Goals(goals))
    }

    /// Construct a read-only replay without inheriting any search flags.
    pub fn replay(self, target: Option<String>, training_dir: Option<std::path::PathBuf>) -> Self {
        Self {
            library: self.library,
            timing: self.timing,
            target,
            generate_training: training_dir,
            verify: true,
            include_pending: true,
            ..Self::default()
        }
    }

    /// Check source policy even when a stored certificate and its hash match.
    pub fn strict_replay(mut self, enabled: bool) -> Self {
        self.strict = enabled;
        self
    }

    pub fn replay_timing(mut self, enabled: bool) -> Self {
        self.timing |= enabled;
        self
    }

    pub fn replay_jobs(mut self, jobs: Option<std::num::NonZeroUsize>) -> Self {
        self.jobs = jobs;
        self
    }

    pub fn verifier(self) -> Verifier {
        self.verifier_for_run(false)
    }

    /// Line searches and dataset collection need actual search output.
    pub fn verifier_for_run(self, search_output: bool) -> Verifier {
        let replay = self.verify || self.generate_training.is_some();
        let fresh = self.force_search
            || search_output
            || self.target.as_deref() == Some("-")
            || self.cache
            || self.filtered
            || self.no_cache
            || replay;
        let mut config = if fresh {
            ProjectConfig::fresh()
        } else {
            ProjectConfig::default()
        };
        // Disabling storage should preserve the default proof check. Line
        // inspection and dataset collection need the raw search output.
        config.use_certs |=
            self.force_search || self.certs || replay || (self.no_cache && !search_output);
        if self.save_results {
            config.cache_policy = CachePolicy::ReadWrite;
        }
        if self.filtered || self.cache || (self.certs && !self.no_cache) {
            config.cache_policy = CachePolicy::ReadWrite;
            config.check_hashes = self.cache;
        }
        if self.ignore_hash || self.strict {
            config.check_hashes = false;
        }
        if self.read_only && config.cache_policy == CachePolicy::ReadWrite {
            config.cache_policy = CachePolicy::ReadOnly;
        }
        if replay {
            config.verify = true;
            config.cache_policy = CachePolicy::ReadOnly;
        }
        let named_module = self.module.is_some();
        let mut verifier = Verifier::with_config(config, self.module.or(self.target), false);
        verifier.named_module = named_module;
        verifier.library = self.library;
        verifier.options.strict = self.strict;
        verifier.options.timing = self.timing;
        verifier.options.include_pending = self.include_pending && self.generate_training.is_none();
        verifier.options.goal_index = self.goal;
        verifier.options.found_proof = self.print_proof;
        verifier.options.force_search = self.force_search;
        verifier.options.update_version = self.update_version;
        verifier.options.check_jobs = self.jobs.or_else(|| {
            if replay || verifier.target.is_none() {
                std::thread::available_parallelism().ok()
            } else {
                None
            }
        });
        verifier.options.fail_fast = self.fail_fast;
        verifier.options.timeout = self.timeout;
        verifier.options.activations = self.activations;
        verifier.options.shallow = self.shallow;
        verifier.options.trace_steps = self.verbose;
        verifier.options.training_dir = self.generate_training;
        verifier.append_to = self.append_to;
        verifier
    }
}

/// Install optional diagnostics on stderr, keeping stdout available for the protocol.
pub fn init_tracing() {
    if let Ok(filter) = tracing_subscriber::EnvFilter::try_from_default_env() {
        let _ = tracing_subscriber::fmt()
            .with_env_filter(filter)
            .with_writer(std::io::stderr)
            .with_ansi(false)
            .try_init();
    }
}

#[test]
fn throughput_uses_only_verification_time_and_omits_empty_samples() {
    use std::time::Duration;
    let mut times = VerifierTimings::default();
    assert_eq!(times.certificates_per_second(1), None);
    times.setup = Duration::from_secs(1);
    times.load = Duration::from_secs(2);
    times.verification = Duration::from_secs(3);
    assert_eq!(times.certificates_per_second(0), None);
    assert_eq!(times.certificates_per_second(12), Some(4.0));
    assert_eq!(times.total(), Duration::from_secs(6));
}

#[test]
fn bare_verification_prepares_modules_in_parallel() {
    let v = VerificationArgs::default().verifier();
    assert_eq!(
        v.options.check_jobs,
        std::thread::available_parallelism().ok()
    );
    let jobs = std::num::NonZeroUsize::new(2);
    let v = VerificationArgs::default().replay_jobs(jobs).verifier();
    assert_eq!(v.options.check_jobs, jobs);
}
