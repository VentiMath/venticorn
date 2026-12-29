// Modified for Venticorn.
// Build with cargo build --profile fastdev --bin profile_verify.
// Pass a module name or a file to measure one verification run.
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

use clap::Parser;
use std::process::ExitCode;
use venticorn::persistent_cache::CachePolicy;
use venticorn::project::ProjectConfig;
use venticorn::verifier::{Verifier, VerifierMode};

#[derive(Parser)]
struct Args {
    /// Omit the target to profile the entire library.
    target: Option<String>,
    /// Check saved proofs without searching or updating the store.
    #[arg(long)]
    reverify: bool,

    /// Read existing proofs and search on misses without writing updates.
    #[arg(long, conflicts_with_all=["reverify","certs","no_cache"])]
    read_only: bool,

    /// Generate and check missing certificates, reusing saved proofs when possible.
    #[arg(long, conflicts_with = "reverify")]
    certs: bool,
    /// Profile fresh search with all caches disabled.
    #[arg(long, conflicts_with_all=["certs","reverify"])]
    no_cache: bool,
}

fn main() -> ExitCode {
    let args = Args::parse();
    let config = if args.reverify || args.certs || args.read_only {
        ProjectConfig {
            use_certs: true,
            verify: args.reverify,
            cache_policy: if args.reverify || args.read_only {
                CachePolicy::ReadOnly
            } else {
                CachePolicy::ReadWrite
            },
            check_hashes: false,
        }
    } else if args.no_cache {
        VerifierMode::Full.config()
    } else {
        ProjectConfig::default()
    };
    let mut verifier = Verifier::with_config(config, args.target, false);
    if args.reverify {
        if let Ok(jobs) = std::thread::available_parallelism() {
            verifier = verifier.with_check_jobs(jobs);
        }
    }
    verifier.run()
}
