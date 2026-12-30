//! Select the project checker before parsing format-specific options. A
//! failed check never falls back to a second engine or starts proof search.
use crate::project::Project;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

fn project_root(dir: &Path) -> Option<PathBuf> {
    let dir = dir.canonicalize().ok()?;
    let root = if dir.ends_with("src") && !dir.join("acorn.toml").is_file() {
        dir.parent()?
    } else {
        &dir
    };
    let config = std::fs::read_to_string(root.join("acorn.toml")).ok()?;
    let manifest = config.parse::<toml_edit::DocumentMut>().ok()?;
    let version = manifest.get("project_format_version")?.as_integer()?;
    (version == i64::from(venticorn_project::manifest::PROJECT_FORMAT_VERSION)
        && root.join("src").is_dir())
    .then(|| root.to_owned())
}

fn library(args: &mut Vec<OsString>) -> Option<PathBuf> {
    let mut dir = None;
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--" {
            break;
        }
        if args[i] == "--lib" {
            if dir.is_some() || i + 1 >= args.len() {
                return None;
            }
            args.remove(i);
            dir = Some(PathBuf::from(args.remove(i)));
        } else if let Some(value) = args[i].to_str().and_then(|a| a.strip_prefix("--lib=")) {
            if dir.is_some() {
                return None;
            }
            dir = Some(PathBuf::from(value));
            args.remove(i);
        } else {
            i += 1
        }
    }
    if let Some(explicit) = dir {
        return project_root(&explicit);
    }
    if let Some(path) = Project::library_override().ok()? {
        return project_root(&path);
    }
    let current = std::env::current_dir().ok()?;
    project_root(&Project::find_local_library(&current).ok()??)
}

/// Invoke the native command for a versioned trace project. Other sources
/// continue through the existing library and editor commands.
pub fn run_if_selected(standalone: bool) -> bool {
    let mut args: Vec<_> = std::env::args_os().collect();
    let Some(root) = library(&mut args) else {
        return false;
    };
    let command = args.get(1).and_then(|a| a.to_str()).unwrap_or("");
    if matches!(
        command,
        "serve" | "training" | "--extension-root" | "--doc-root" | "--version" | "-v"
    ) {
        return false;
    }
    if standalone
        || !matches!(
            command,
            "" | "check"
                | "reverify"
                | "verify"
                | "simplify"
                | "reprove"
                | "list"
                | "citations"
                | "lint"
                | "select"
                | "eval"
                | "docs"
                | "export"
                | "--help"
                | "-h"
                | "--update-version"
        )
    {
        let mut replay = false;
        args.retain(|arg| {
            if arg == OsStr::new("--reverify") || arg == OsStr::new("--verify") {
                replay = true;
                false
            } else {
                true
            }
        });
        args.insert(1, OsString::from(if replay { "check" } else { "verify" }));
    }
    venticorn_project::command::run(root, args);
    true
}
