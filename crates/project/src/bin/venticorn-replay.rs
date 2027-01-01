//! Private format-27 worker. No search, cache writes or caller-selected proof flags.
//! The service owns the verified set. This process only describes source dependencies
//! and performs a strict, non-skipping replay of the exact requested implementations.
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, Write};
use std::path::PathBuf;
use std::{env, fs, io, path::Path};
use venticorn_project::loader::parsed_module::ParsedModule;
use venticorn_project::module::ModuleDescriptor;
use venticorn_project::project::ReplayImports;
use venticorn_project::syntax::token::{Token, TokenType};
use venticorn_project::verifier::Verifier;

// Use the same allocator as the standard VentiCorn checker.
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[derive(Serialize)]
struct Module {
    source: String,
    dependencies: BTreeSet<String>,
    certificate_dependencies: BTreeSet<String>,
}

// Saved steps can name library modules outside ordinary import statements.
// Inspect decoded strings, including escapes, using the checker's own tokenizer.
fn certificate_links(
    value: &serde_json::Value,
    links: &mut BTreeSet<String>,
) -> Result<(), String> {
    match value {
        serde_json::Value::Array(items) => {
            for item in items {
                certificate_links(item, links)?;
            }
        }
        serde_json::Value::Object(items) => {
            for item in items.values() {
                certificate_links(item, links)?;
            }
        }
        serde_json::Value::String(text) if text.contains("lib") => {
            let tokens = Token::scan(text);
            let mut iter = tokens.iter().filter(|t| t.token_type != TokenType::NewLine);
            while let Some(t) = iter.next() {
                if t.token_type != TokenType::Lib {
                    continue;
                }
                if iter.next().map(|t| t.token_type) != Some(TokenType::LeftParen) {
                    return Err("unknown library reference".into());
                }
                let mut parts = Vec::new();
                loop {
                    let id = iter.next().ok_or("missing library identifier")?;
                    if id.token_type != TokenType::Identifier {
                        return Err("invalid library identifier".into());
                    }
                    parts.push(id.text());
                    match iter.next().map(|t| t.token_type) {
                        Some(TokenType::Dot) => continue,
                        Some(TokenType::RightParen) => break,
                        _ => return Err("invalid library reference".into()),
                    }
                }
                links.insert(parts.join("."));
            }
        }
        _ => {}
    }
    Ok(())
}

fn inspect(path: &Path, name: &str) -> Result<Module, String> {
    let text = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let parsed = ParsedModule::parse(ModuleDescriptor::name(name), text, false)
        .map_err(|e| e.to_string())?;
    let mut links = BTreeSet::new();
    if path.file_name().unwrap() != "interface.ac" {
        let store = path
            .parent()
            .unwrap()
            .join("certs")
            .join(path.file_stem().unwrap())
            .with_extension("jsonl");
        for row in fs::read_to_string(store)
            .map_err(|e| e.to_string())?
            .lines()
        {
            if row.contains("lib") || row.contains("\\u") {
                let value = serde_json::from_str(row).map_err(|e| e.to_string())?;
                certificate_links(&value, &mut links)?;
            }
        }
    }
    Ok(Module {
        source: parsed.content_hash.to_hex().to_string(),
        dependencies: parsed.dependency_names.into_iter().collect(),
        certificate_dependencies: links,
    })
}

fn check(verifier: Verifier) -> Result<BTreeMap<String, i32>, String> {
    let output = verifier.run()?;
    let metrics = &output.metrics;
    if !output.is_success()
        || metrics.certs_unused != 0
        || metrics.modules_cached != 0
        || metrics.searches_total != 0
        || metrics.certs_created != 0
        || metrics.pending_modules_total != 0
        || metrics.goals_total != metrics.goals_success
        || metrics.goals_total != metrics.certs_cached
        || metrics.goals_total != metrics.cert_checks_success
        || metrics.cert_checks_total != metrics.cert_checks_success
    {
        return Err("incomplete selected replay".into());
    }
    let mut result = BTreeMap::new();
    for row in &output.module_timings {
        if row.skipped
            || row.goals_done != row.goals_total
            || row.certs_cached != row.goals_total
            || row.cert_checks_success != row.goals_total
            || row.searches_total != 0
            || result
                .insert(row.module.to_string(), row.goals_total)
                .is_some()
        {
            return Err("invalid module evidence".into());
        }
    }
    if result.is_empty() || result.values().sum::<i32>() != metrics.goals_total {
        return Err("incomplete module list".into());
    }
    Ok(result)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    id: u64,
    root: PathBuf,
    contexts: BTreeMap<String, String>,
    targets: BTreeMap<String, i32>,
    #[serde(default)]
    verified_siblings: BTreeSet<String>,
}

// Local pipe only. The parent supplies fresh directories extracted from one
// signed catalog. Any failure terminates the session and drops all exports.
fn serve() -> Result<(), String> {
    let mut imports = ReplayImports::default();
    for input in io::stdin().lock().lines() {
        let line = input.map_err(|e| e.to_string())?;
        let req: Request = serde_json::from_str(&line).map_err(|e| e.to_string())?;
        if !req.root.is_absolute()
            || req.targets.is_empty()
            || !req.targets.keys().all(|k| req.contexts.contains_key(k))
        {
            return Err("invalid replay request".into());
        }
        let verifier = Verifier::new_for_verified_selection(
            req.root,
            req.targets.keys().cloned().collect(),
            req.contexts,
            &mut imports,
            &req.verified_siblings,
        )
        .map_err(|e| e.to_string())?;
        let report = check(verifier)?;
        if report != req.targets {
            return Err("unmatched replay inventory".into());
        }
        let result = serde_json::json!({
            "id": req.id, "checks": report, "imports_reused": imports.hits(),
        });
        println!("VENTICORN_REPLAY {result}");
        io::stdout().flush().map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn run() -> Result<(), String> {
    let root = env::current_dir().map_err(|e| e.to_string())?;
    let report = match env::args().nth(1).as_deref() {
        Some("inspect") => {
            let mut result = BTreeMap::new();
            let src = root.join("src");
            for entry in walkdir::WalkDir::new(&src) {
                let entry = entry.map_err(|e| e.to_string())?;
                let path = entry.path();
                if !entry.file_type().is_file()
                    || path.extension().and_then(|x| x.to_str()) != Some("ac")
                {
                    continue;
                }
                let rel = path.strip_prefix(&src).unwrap();
                let stem = if rel.file_name().unwrap() == "interface.ac" {
                    rel.parent().unwrap().to_owned()
                } else {
                    rel.with_extension("")
                };
                let name = stem
                    .to_str()
                    .ok_or("invalid source path")?
                    .replace('/', ".");
                let meta = inspect(path, &name)?;
                if name.is_empty() || result.insert(name, meta).is_some() {
                    return Err("ambiguous module".into());
                }
            }
            serde_json::to_string(&result).map_err(|e| e.to_string())?
        }
        Some("check") => {
            let names: Vec<String> =
                serde_json::from_reader(io::stdin().lock()).map_err(|e| e.to_string())?;
            let verifier = Verifier::new_for_modules(root, names).map_err(|e| e.to_string())?;
            serde_json::to_string(&check(verifier)?).map_err(|e| e.to_string())?
        }
        Some("serve") => return serve(),
        _ => return Err("expected inspect, check or serve".into()),
    };
    println!("VENTICORN_REPLAY {report}");
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
