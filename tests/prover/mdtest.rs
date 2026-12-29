// Modified for Venticorn.
//! Run positive examples alongside the generated certificate tests.
use super::verify_succeeds;
use std::path::{Path, PathBuf};

fn collect(dir: &Path, paths: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if entry.file_type().unwrap().is_dir() {
            collect(&path, paths);
        } else if path.extension().is_some_and(|ext| ext == "md")
            && entry.file_name() != "README.md"
        {
            paths.push(path);
        }
    }
}

fn cases(markdown: &str) -> Result<Vec<(&str, usize, String)>, String> {
    let mut title = "";
    let mut result = Vec::new();
    let mut lines = markdown.lines().enumerate();
    while let Some((index, line)) = lines.next() {
        let line = line.trim();
        if let Some(heading) = line.strip_prefix('#') {
            title = heading.trim_start_matches('#').trim();
        }
        let Some(language) = line.strip_prefix("```") else {
            continue;
        };
        let mut body = String::new();
        loop {
            let (_, s) = lines
                .next()
                .ok_or_else(|| format!("unclosed fence on line {}", index + 1))?;
            if s.trim() == "```" {
                break;
            }
            body.push_str(s);
            body.push('\n');
        }
        if !matches!(language.trim(), "acorn" | "ac") {
            continue;
        }
        if body.trim().is_empty() || title.is_empty() {
            return Err(format!("missing title or proof at line {}", index + 1));
        }
        result.push((title, index + 2, body));
    }
    if result.is_empty() {
        return Err("no proof examples".into());
    }
    Ok(result)
}

#[test]
fn mdtests() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/prover/mdtest");
    let mut paths = Vec::new();
    collect(&root, &mut paths);
    paths.sort();
    let filter = std::env::var("VENTICORN_MDTEST_FILTER")
        .unwrap_or_default()
        .to_lowercase();
    let mut selected = 0;
    for path in paths {
        let file = path.strip_prefix(&root).unwrap().display();
        let text = std::fs::read_to_string(&path).unwrap();
        for (heading, line, proof) in cases(&text).unwrap_or_else(|why| panic!("{file}: {why}")) {
            let key = format!("{file}:{line} {heading}");
            if !key.to_lowercase().contains(&filter) {
                continue;
            }
            selected += 1;
            eprintln!("{key}");
            // These two examples need the project verifier's disjunction
            // handling. Require a checked certificate, just as in the negative
            // control in core.rs that weakens the available axiom.
            if path.ends_with("normalization.md")
                && matches!(
                    heading,
                    "Complex Boolean" | "Exists Disjunction Same As Axiom"
                )
            {
                super::core::check_disjunction(&proof, true);
            } else {
                verify_succeeds(&proof);
            }
        }
    }
    assert!(selected > 0, "no Markdown proofs matched {filter:?}");
    eprintln!("Verified {selected} Markdown proofs");
}

#[test]
fn reject_broken_or_empty_proof_fences() {
    for text in [
        "# Empty",
        "```ac\nx\n```",
        "# No end\n```ac\nx",
        "# Blank\n```acorn\n\n```",
    ] {
        assert!(cases(text).is_err(), "{text}");
    }
    let rows = cases("# A\n```text\n# Ignore\n```\n```ac\nx\n```\n```acorn\ny\n```").unwrap();
    assert_eq!(rows, [("A", 6, "x\n".into()), ("A", 9, "y\n".into())]);
}
