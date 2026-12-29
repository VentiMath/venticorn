//! Single-pass, read-only certificate replay for use with a native profiler.
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

use clap::Parser;
use venticorn::{persistent_cache::CachePolicy, project::ProjectConfig, verifier::Verifier};

#[derive(Parser)]
struct Args {
    /// A module or file. Omit for the full library.
    target: Option<String>,
}

fn main() -> std::process::ExitCode {
    let args = Args::parse();
    let config = ProjectConfig {
        cache_policy: CachePolicy::ReadOnly,
        verify: true,
        use_certs: true,
        check_hashes: false,
    };
    Verifier::with_config(config, args.target, false)
        .with_check_jobs(
            std::thread::available_parallelism().unwrap_or(std::num::NonZeroUsize::MIN),
        )
        .run()
}
