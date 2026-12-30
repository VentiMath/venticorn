//! Standalone verification command.
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

use clap::Parser;
use venticorn::verifier::VerificationArgs;

#[derive(Parser)]
struct Args {
    #[command(flatten)]
    verification: VerificationArgs,

    /// Collect training data from fresh proof searches.
    #[arg(long, conflicts_with_all = ["certs","verify","generate_training"])]
    dataset: bool,
    #[arg(long)]
    line: Option<u32>,
}

fn main() -> std::process::ExitCode {
    venticorn::verifier::init_tracing();
    if venticorn::trace_project::run_if_selected(true) {
        return std::process::ExitCode::SUCCESS;
    }
    let mut args = Args::parse();
    let (line, end) = args.verification.take_location(args.line);
    let verifier = args
        .verification
        .verifier_for_run(args.dataset || line.is_some())
        .with_dataset(args.dataset);
    match line {
        Some(i) => verifier
            .with_range_end(end)
            .with_line(i)
            .with_print_proof(true)
            .run(),
        None => verifier.run(),
    }
}
