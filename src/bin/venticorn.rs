//! Verify a library, write reference pages or serve the editor.
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

use clap::{CommandFactory, FromArgMatches, Parser, Subcommand};
use std::path::PathBuf;
use std::process::ExitCode;
use venticorn::doc_generator::DocGenerator;
use venticorn::project::Project;
use venticorn::server::{run_server, ServerArgs};
use venticorn::verifier::{parse_location, VerificationArgs};

#[derive(Parser)]
#[command(
    about = "Verify Venticorn theorems and search for proofs",
    long_about = "Verify a library, a module or an .ac file. With no target, Venticorn checks the entire library.\n\nUse --line with a target to search for a proof at a specific line."
)]
struct Args {
    #[command(subcommand)]
    command: Option<Command>,

    /// Print the release version and exit before library discovery.
    #[arg(short, long)]
    version: bool,

    /// Start the language server with the installed extension directory.
    #[arg(long, hide = true, conflicts_with_all = ["target", "module", "library", "generate_training", "cache", "no_cache", "filtered", "certs", "verify"])]
    extension_root: Option<PathBuf>,

    /// Workspace directory for language server discovery.
    #[arg(long, hide = true, requires = "extension_root")]
    workspace_root: Option<PathBuf>,

    /// Search or verify a saved proof at a one-based line in a module or file.
    #[arg(long, conflicts_with_all = ["extension_root", "certs"])]
    line: Option<u32>,

    /// Write Markdown reference pages into a directory containing _category_.json.
    #[arg(long, value_name = "DIR", conflicts_with_all = ["version", "target", "module", "line", "library", "generate_training", "cache", "no_cache", "filtered", "certs", "verify", "extension_root", "workspace_root"])]
    doc_root: Option<PathBuf>,

    #[command(flatten)]
    verification: VerificationArgs,
}

#[derive(Subcommand)]
enum Command {
    /// Export library declarations as JSON Lines with an index.
    Export {
        /// Directory for index.json and per-module JSON Lines files.
        #[arg(long, default_value = "export")]
        output_dir: PathBuf,
        /// Include only this module.
        #[arg(long)]
        module: Option<String>,
        #[command(flatten)]
        options: venticorn::exporter::ExportOptions,
    },
    /// Report unused named imports in a module, file or the current library.
    Lint { target: Option<String> },
    /// List library modules in import order without verifying them.
    List,
    /// List citation statements in source order without running proof search.
    Citations,
    /// Remove redundant proof steps in a module, or the whole library if omitted.
    Clean { module: Option<String> },
    /// Start the language server.
    Serve(ServerArgs),
    /// Write library reference pages.
    Docs { dir: PathBuf },
    /// Export checked proofs for training.
    Training { dir: PathBuf },
    /// Verify a library, module, file or piped source.
    Verify {
        #[command(flatten)]
        options: VerificationArgs,
        /// Search a single goal by its one-based source line.
        #[arg(long, conflicts_with = "certs")]
        line: Option<u32>,
    },
    /// Inspect a saved proof at a one-based line without running search.
    Select {
        /// Select one obligation at this line, counting from one.
        #[arg(long)]
        goal: Option<std::num::NonZeroUsize>,
        /// Module name or source file.
        target: String,
        /// Source line counting from one.
        position: Option<u32>,
        #[arg(long)]
        line: Option<u32>,
    },
    /// Search for fresh proofs. Saving the results requires --save-results.
    Reprove {
        /// Visit modules in reverse alphabetical order on a whole-project run.
        #[arg(long)]
        reverse: bool,
        /// Restrict one selected line to the given one-based obligation.
        #[arg(long)]
        goal: Option<std::num::NonZeroUsize>,
        /// Save checked certificates for whole modules after successful search.
        #[arg(long = "save-results")]
        save_results: bool,
        target: Option<String>,
        position: Option<u32>,
        /// Stop after the first unsuccessful goal.
        #[arg(long)]
        fail_fast: bool,
        /// Restrict new proof searches to shallow inferences.
        #[arg(long)]
        shallow: bool,

        /// Show activated clauses and the final contradiction for one source line.
        #[arg(long)]
        verbose: bool,
        /// Show the detailed derivation found for a single goal.
        #[arg(long)]
        print_proof: bool,
        /// Limit nonfactual activations in each full search.
        #[arg(long,value_name="COUNT",value_parser=clap::value_parser!(i32).range(1..))]
        activations: Option<i32>,
        /// Override the time allowed for each full proof search.
        #[arg(long, value_name = "SECONDS")]
        timeout: Option<f32>,
        #[arg(long, requires = "target")]
        line: Option<u32>,
    },
    /// Check saved proofs without running search.
    #[command(visible_alias = "check")]
    Reverify {
        /// Report wall times and certificate throughput.
        #[arg(long)]
        timing: bool,
        /// Maximum workers for independent module checks.
        #[arg(short = 'j', long)]
        jobs: Option<std::num::NonZeroUsize>,
        /// Reject the axiom keyword throughout the selected dependency graph.
        #[arg(long)]
        strict: bool,
        /// Module name or file to replay. Omit to check the whole library.
        target: Option<String>,
        position: Option<u32>,
        /// Check only the selected one-based source line.
        #[arg(long, requires = "target")]
        line: Option<u32>,
        /// Replay a JSON certificate for this single goal without using the saved entry.
        #[arg(long)]
        cert: Option<String>,
    },
}

fn main() -> ExitCode {
    venticorn::verifier::init_tracing();
    let mut command = Args::command();
    let matches = command.get_matches_mut();
    if matches.subcommand().is_some()
        && command.get_arguments().any(|arg| {
            let id = arg.get_id();
            id != "library"
                && matches.value_source(id.as_str()) == Some(clap::parser::ValueSource::CommandLine)
        })
    {
        command
            .error(
                clap::error::ErrorKind::ArgumentConflict,
                "place command options after the command name",
            )
            .exit();
    }
    let mut args = Args::from_arg_matches(&matches).unwrap_or_else(|error| error.exit());
    let mut supplied = None;
    match args.command {
        Some(Command::Export {
            output_dir,
            module,
            options,
        }) => {
            return match venticorn::exporter::export(
                args.verification.library(),
                &output_dir,
                module.as_deref(),
                options,
            ) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("Could not export library. {e}");
                    ExitCode::FAILURE
                }
            };
        }
        Some(Command::Lint { target }) => {
            let result = load_for_inspection(args.verification.library(), target.as_deref())
                .and_then(|project| venticorn::lint::lint_project_targets(&project));
            return match result {
                Ok(warnings) if warnings.is_empty() => ExitCode::SUCCESS,
                Ok(warnings) => {
                    for warning in warnings {
                        println!("{warning}");
                    }
                    ExitCode::FAILURE
                }
                Err(error) => {
                    eprintln!("{error}");
                    ExitCode::FAILURE
                }
            };
        }
        Some(Command::Citations) => {
            return match list_citations(args.verification.library()) {
                Ok(()) => ExitCode::SUCCESS,
                Err(message) => {
                    eprintln!("Could not list citations. {message}");
                    ExitCode::FAILURE
                }
            };
        }
        Some(Command::List) => {
            let result = std::env::current_dir()
                .map_err(|e| e.to_string())
                .and_then(|start| {
                    let project = match args.verification.library() {
                        Some(path) => Project::from_library_root(start.join(path)),
                        None => Project::new_from_directory_search(&start),
                    }
                    .map_err(|e| e.to_string())?;
                    project.source_modules().map_err(|e| e.to_string())
                });
            return match result {
                Ok(names) => {
                    for name in names {
                        println!("{name}");
                    }
                    ExitCode::SUCCESS
                }
                Err(message) => {
                    eprintln!("Could not list modules. {message}");
                    ExitCode::FAILURE
                }
            };
        }
        Some(Command::Clean { module }) => {
            let result = std::env::current_dir()
                .map_err(|e| e.to_string())
                .and_then(|start| {
                    venticorn::cleaner::clean(
                        &start,
                        args.verification.library(),
                        module.as_deref(),
                    )
                });
            return match result {
                Ok(stats) => {
                    println!("Removed {} proof steps, kept {}", stats.removed, stats.kept);
                    ExitCode::SUCCESS
                }
                Err(message) => {
                    eprintln!("Could not clean module. {message}");
                    ExitCode::FAILURE
                }
            };
        }
        Some(Command::Serve(options)) => return serve(options),
        Some(Command::Docs { dir }) => args.doc_root = Some(dir),
        Some(Command::Training { dir }) => {
            args.verification = args.verification.replay(None, Some(dir))
        }
        Some(Command::Verify { options, line }) => {
            args.verification = options;
            args.line = line;
        }
        Some(Command::Select {
            goal,
            target,
            position,
            line,
        }) => {
            let mut name = Some(target);
            let (Some(line), None) = parse_location(&mut name, position, line) else {
                eprintln!("select requires a single line");
                return ExitCode::FAILURE;
            };
            let target = name.unwrap();
            let selected = std::env::current_dir()
                .map_err(|e| e.to_string())
                .and_then(|start| args.verification.inspect_line(&start, target, line));
            return match selected {
                Ok(venticorn::project::Selection::Citation(citation)) => {
                    if goal.is_some() {
                        eprintln!("--goal only applies to proof obligations");
                        return ExitCode::FAILURE;
                    }
                    println!("{}", citation.selection_text);
                    println!("{}", citation.expansion);
                    if let Some(site) = citation.theorem_location {
                        println!("{} at line {}", site.uri, site.range.start.line + 1);
                    }
                    ExitCode::SUCCESS
                }
                Ok(venticorn::project::Selection::Goals(goals)) => {
                    let multiple = goals.len() > 1;
                    if let Some(number) = goal {
                        if number.get() > goals.len() {
                            eprintln!(
                                "goal {number} is out of range for this location (found {})",
                                goals.len()
                            );
                            return ExitCode::FAILURE;
                        }
                    }
                    let selected = goal;
                    for (index, goal) in goals.into_iter().enumerate() {
                        if selected.is_some_and(|n| n.get() != index + 1) {
                            continue;
                        }
                        if multiple {
                            print!("Goal {}: ", index + 1);
                        }
                        println!("{}", goal.name);
                        match goal.steps {
                            None => println!("No checked proof available."),
                            Some(steps) if steps.is_empty() => {
                                println!("Verified without additional proof steps.")
                            }
                            Some(steps) => {
                                for (i, step) in venticorn::interfaces::display_proof_steps(steps)
                                    .iter()
                                    .enumerate()
                                {
                                    println!("{}. {}  [{}]", i + 1, step.statement, step.reason);
                                }
                            }
                        }
                    }
                    ExitCode::SUCCESS
                }
                Err(message) => {
                    eprintln!("{message}");
                    ExitCode::FAILURE
                }
            };
        }
        Some(Command::Reprove {
            reverse,
            goal,
            save_results,
            mut target,
            position,
            fail_fast,
            timeout,
            activations,
            shallow,
            verbose,
            print_proof,
            line,
        }) => {
            let (line, end) = parse_location(&mut target, position, line);
            let verifier = args
                .verification
                .reprove(target)
                .with_reprove_output(save_results)
                .with_reverse_targets(reverse)
                .with_goal_index(goal)
                .with_range_end(end)
                .with_fail_fast(fail_fast)
                .with_shallow(shallow)
                .with_activation_trace(verbose)
                .with_found_proof(print_proof)
                .with_activations(activations)
                .with_timeout(timeout);
            return match line {
                Some(line) => verifier
                    .with_line(line)
                    .with_print_proof(!print_proof)
                    .run(),
                None => verifier.run(),
            };
        }
        Some(Command::Reverify {
            timing,
            jobs,
            strict,
            target,
            position,
            line,
            cert,
        }) => {
            if let Some(json) = cert {
                match serde_json::from_str::<venticorn::certificate::Certificate>(&json) {
                    Ok(c) => supplied = Some(c),
                    Err(e) => {
                        eprintln!("Invalid certificate JSON: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            args.verification = args
                .verification
                .replay(target, None)
                .strict_replay(strict)
                .replay_jobs(jobs)
                .replay_timing(timing)
                .with_position(position);
            args.line = line;
        }
        None => {}
    }
    if args.version {
        println!("{}", env!("CARGO_PKG_VERSION"));
        return ExitCode::SUCCESS;
    }
    if let Some(root) = args.doc_root {
        return match generate_docs(&root, args.verification.library()) {
            Ok(count) => {
                println!("Generated {count} reference pages in {}", root.display());
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!(
                    "Could not generate documentation in {}: {error}",
                    root.display()
                );
                ExitCode::FAILURE
            }
        };
    }
    if let Some(root) = args.extension_root {
        return serve(ServerArgs {
            workspace_root: args.workspace_root,
            extension_root: Some(root),
        });
    }
    let (line, end) = args.verification.take_location(args.line);
    args.line = line;
    let mut verifier = args
        .verification
        .verifier_for_run(args.line.is_some())
        .with_range_end(end);
    if let Some(cert) = supplied {
        verifier = verifier.with_certificate(cert);
    }
    if let Some(line) = args.line {
        return verifier.with_line(line).with_print_proof(true).run();
    }
    verifier.run()
}

fn load_for_inspection(
    library: Option<&std::path::Path>,
    target: Option<&str>,
) -> Result<Project, String> {
    let start = std::env::current_dir().map_err(|e| e.to_string())?;
    let mut project = match library {
        Some(path) => Project::from_library_root(start.join(path)),
        None => Project::new_from_directory_search(&start),
    }
    .map_err(|e| e.to_string())?;
    project.set_cache_policy(venticorn::persistent_cache::CachePolicy::Disabled);
    match target {
        Some("-") => return Err("lint requires a file or a module".into()),
        Some(path) if path.ends_with(".ac") => project
            .add_target_by_path(&start.join(path))
            .map_err(|e| e.to_string())?,
        Some(name) => project
            .try_add_target_by_name(name)
            .map_err(|e| e.to_string())?,
        None => project.add_src_targets().map_err(|e| e.to_string())?,
    }
    let errors = project.errors();
    if !errors.is_empty() {
        return Err(errors
            .into_iter()
            .map(|(id, error)| {
                let path = project.path_from_module_id(id).unwrap_or_default();
                format!("{}: {error}", path.display())
            })
            .collect::<Vec<_>>()
            .join("\n"));
    }
    Ok(project)
}
fn list_citations(library: Option<&std::path::Path>) -> Result<(), String> {
    use std::io::{self, Write};
    let project = load_for_inspection(library, None)?;
    let mut out = io::stdout().lock();
    for c in project.citation_statements() {
        if let Err(e) = writeln!(out, "{}:{}: {}", c.path, c.line, c.text) {
            if e.kind() == io::ErrorKind::BrokenPipe {
                break;
            }
            return Err(e.to_string());
        }
    }
    Ok(())
}

fn generate_docs(
    root: &std::path::Path,
    library: Option<&std::path::Path>,
) -> Result<usize, Box<dyn std::error::Error>> {
    let mut project = match library {
        Some(dir) => Project::from_library_root(dir.to_owned()),
        None => Project::new_local(),
    }
    .map_err(|error| error.to_string())?;
    project
        .add_src_targets()
        .map_err(|error| error.to_string())?;
    Ok(DocGenerator::new(&project)
        .warn_missing_docs()
        .generate(root)?)
}

#[tokio::main]
async fn serve(args: ServerArgs) -> ExitCode {
    run_server(args).await
}
