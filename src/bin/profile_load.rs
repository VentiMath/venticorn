//! Project discovery and source loading for use with a native profiler.
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

use clap::Parser;
use venticorn::{persistent_cache::CachePolicy, project::ProjectConfig, verifier::Verifier};

#[derive(Parser)]
struct Args {
    /// A module or file. Omit for the full library.
    target: Option<String>,
}

fn main() -> Result<(), String> {
    let args = Args::parse();
    let config = ProjectConfig {
        cache_policy: CachePolicy::ReadOnly,
        verify: true,
        use_certs: true,
        check_hashes: false,
    };
    let start = std::env::current_dir().map_err(|e| e.to_string())?;
    let (times, count) = Verifier::with_config(config, args.target, false).profile_load(&start)?;
    println!(
        "Loaded {count} modules  setup {:.4}s  load {:.4}s  total {:.4}s",
        times.setup.as_secs_f64(),
        times.load.as_secs_f64(),
        times.total().as_secs_f64()
    );
    Ok(())
}
