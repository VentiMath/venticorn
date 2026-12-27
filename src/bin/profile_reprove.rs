// Modified for Venticorn.
// Run one fresh proof search per goal, independent of any saved certificates.
use clap::Parser;
use std::process::ExitCode;
use venticorn::verifier::{Verifier, VerifierMode};

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[derive(Parser)]
struct Args {
    /// Target a different module or source file for a smaller profile.
    #[arg(default_value = "real.double_sum")]
    target: String,
}

fn main() -> ExitCode {
    Verifier::new(VerifierMode::Full, Some(Args::parse().target), false).run()
}
