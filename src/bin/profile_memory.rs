//! Sample process memory around loading. Keep shared references distinct from byte counts.
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;
use clap::Parser;
use venticorn::project::{Project, ProjectConfig};

#[derive(Parser)]
struct Args {
    /// Load this module or source file and its dependencies.
    target: Option<String>,
    /// How many of the largest source environments to list.
    #[arg(long, default_value_t = 10)]
    top: usize,
}

fn sample(label: &str) {
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        for row in status
            .lines()
            .filter(|l| l.starts_with("VmRSS:") || l.starts_with("VmHWM:"))
        {
            println!("{label}  {row}");
        }
    } else if let Ok(out) = std::process::Command::new("ps")
        .args(["-o", "rss=", "-p", &std::process::id().to_string()])
        .output()
    {
        if let Ok(kib) = String::from_utf8_lossy(&out.stdout).trim().parse::<u64>() {
            println!("{label}  resident {kib} KiB");
        }
    }
}
fn main() -> Result<(), String> {
    let args = Args::parse();
    let start = std::env::current_dir().map_err(|e| e.to_string())?;
    sample("start");
    let mut p =
        Project::local_with_config(&start, ProjectConfig::fresh()).map_err(|e| e.to_string())?;
    sample("setup");
    match args.target {
        Some(t) if t.ends_with(".ac") => p
            .add_target_by_path(&start.join(t))
            .map_err(|e| e.to_string())?,
        Some(t) => p.try_add_target_by_name(&t).map_err(|e| e.to_string())?,
        None => p.add_src_targets().map_err(|e| e.to_string())?,
    }
    if let Some((_, e)) = p.errors().first() {
        return Err(e.to_string());
    }
    sample("loaded");
    let mut rows = vec![];
    for (name, id) in p.iter_modules() {
        let Some(env) = p.get_env_by_id(id) else {
            continue;
        };
        let mut stack = vec![env];
        let (mut nodes, mut names, mut classes, mut members) = (0, 0, 0, 0);
        while let Some(scope) = stack.pop() {
            let (n, c, m) = scope.bindings.profile_counts();
            names += n;
            classes += c;
            members += m;
            nodes += scope.nodes.len();
            for node in &scope.nodes {
                if let Some(block) = node.get_block() {
                    stack.push(&block.env);
                }
            }
        }
        rows.push((
            nodes,
            name.to_string(),
            p.module_source(id).map_or(0, str::len),
            names,
            classes,
            members,
        ));
    }
    rows.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    println!(
        "{} modules  {} nodes",
        rows.len(),
        rows.iter().map(|r| r.0).sum::<usize>()
    );
    for (nodes, name, bytes, constants, classes, members) in rows.into_iter().take(args.top) {
        println!("{name}  {bytes} source bytes  {nodes} nodes  scope entries {constants} constants  {classes} classes  {members} instance members");
    }
    std::hint::black_box(p);
    Ok(())
}
