use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
struct Project(PathBuf);
impl Project {
    fn new(name: &str) -> Self {
        let root =
            std::env::temp_dir().join(format!("venticorn_trace_{}_{name}", std::process::id()));
        fs::create_dir(&root).unwrap();
        fs::create_dir_all(root.join("src/certs")).unwrap();
        fs::write(root.join("acorn.toml"), "project_format_version = 27\n").unwrap();
        fs::write(root.join("src/example.ac"), "theorem identity { true }\n").unwrap();
        Self(root)
    }
    fn certificate(&self, text: &str) {
        fs::write(self.0.join("src/certs/example.jsonl"), text).unwrap()
    }
    fn run(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&self.0)
            .env_remove("VENTICORN_LIBRARY")
            .args(args)
            .output()
            .unwrap()
    }
}
impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn report(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}
#[test]
fn replay_format_27_without_modifying_the_store() {
    let p = Project::new("native");
    let cert = r#"{"goal":"identity","p":[]}"#;
    p.certificate(cert);
    for args in [
        &["check", "--strict", "-j", "1"][..],
        &["reverify", "example"],
        &["check", "--lib", "src", "example:1"],
    ] {
        let out = p.run(args);
        assert!(out.status.success(), "{}", report(&out));
        assert!(
            report(&out).contains("0 searches performed"),
            "{}",
            report(&out)
        );
        assert!(report(&out).contains("1/1 OK"), "{}", report(&out));
    }
    let out = Command::new(env!("CARGO_BIN_EXE_verify"))
        .env("VENTICORN_LIBRARY", &p.0)
        .args(["--reverify", "example"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", report(&out));
    assert_eq!(
        fs::read_to_string(p.0.join("src/certs/example.jsonl")).unwrap(),
        cert
    );
}
#[test]
fn bad_certificates_and_changed_goals_do_not_trigger_search() {
    let p = Project::new("invalid");
    for cert in [
        "",
        r#"{"goal":"other","p":[]}"#,
        r#"{"goal":"identity","proof":[]}"#,
        r#"{"goal":"identity","p":[{"r":"unknown","c":"false"}]}"#,
    ] {
        p.certificate(cert);
        let out = p.run(&["check", "--strict", "example"]);
        assert_eq!(out.status.code(), Some(1), "{}", report(&out));
        assert!(!report(&out).contains("panicked"), "{}", report(&out));
        assert_eq!(
            fs::read_to_string(p.0.join("src/certs/example.jsonl")).unwrap(),
            cert
        );
    }
    p.certificate(r#"{"goal":"identity","p":[]}"#);
    fs::write(p.0.join("src/example.ac"), "theorem identity { false }\n").unwrap();
    let out = p.run(&["check", "example"]);
    assert_eq!(out.status.code(), Some(1), "{}", report(&out));
    assert!(
        report(&out).contains("0 searches performed"),
        "{}",
        report(&out)
    );
}

#[test]
fn check_enforces_goal_names_and_trace_schema_for_files_and_overrides() {
    let p = Project::new("strict");
    let valid = r#"{"goal":"identity","p":[]}"#;
    let wrong = r#"{"goal":"other","p":[]}"#;
    let unknown = r#"{"goal":"identity","p":[{"c":"true","bogus":0}]}"#;
    for (cert, ok) in [(valid, true), (wrong, false), (unknown, false)] {
        p.certificate(cert);
        for args in [
            &["check", "--strict", "example:1"][..],
            &["check", "--strict", "example:1", "--cert", cert],
        ] {
            let out = p.run(args);
            assert_eq!(
                out.status.code(),
                Some(if ok { 0 } else { 1 }),
                "{}",
                report(&out)
            );
            assert!(!report(&out).contains("panicked"), "{}", report(&out));
            assert_eq!(
                fs::read_to_string(p.0.join("src/certs/example.jsonl")).unwrap(),
                cert
            );
        }
    }
}

#[test]
fn replay_conjunction_reduced_before_unit_resolution() {
    let project = Project::new("quantified_conjunction");
    let source = r#"
theorem split_forall[T](p: T -> Bool, q: T -> Bool) {
    (forall(x: T) { p(x) and q(x) }) =
    ((forall(x: T) { p(x) }) and (forall(x: T) { q(x) }))
} by {
    if forall(x: T) { p(x) and q(x) } {
        forall(x: T) { p(x) }
        forall(x: T) { q(x) }
    }
    if (forall(x: T) { p(x) }) and (forall(x: T) { q(x) }) {
        forall(x: T) { p(x) and q(x) }
    }
}
"#;
    fs::write(project.0.join("src/example.ac"), source).unwrap();
    let out = project.run(&["verify", "--force-search", "--save-results", "example"]);
    assert!(out.status.success(), "{}", report(&out));
    assert!(report(&out).contains("4/4 OK"), "{}", report(&out));

    let check = ["check", "--strict", "example"];
    let out = project.run(&check);
    assert!(out.status.success(), "{}", report(&out));
    assert!(
        report(&out).contains("0 searches performed"),
        "{}",
        report(&out)
    );

    // A reduction cannot cite itself. Check the serialized trace in a fresh
    // process, without trusting the generator's in-memory checker.
    let saved = fs::read_to_string(project.0.join("src/certs/example.jsonl")).unwrap();
    let mut certs: Vec<serde_json::Value> = saved
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    let goal = certs
        .iter_mut()
        .find(|c| c["goal"] == "split_forall")
        .unwrap();
    let steps = goal["p"].as_array_mut().unwrap();
    let index = steps
        .iter()
        .position(|s| s["r"] == "br" && s["k"] == "neg_and")
        .expect("negated conjunction reduction");
    steps[index]["f"] = serde_json::json!([index]);
    project.certificate(
        &certs
            .iter()
            .map(|c| c.to_string())
            .collect::<Vec<_>>()
            .join("\n"),
    );
    let out = project.run(&check);
    assert_eq!(out.status.code(), Some(1), "{}", report(&out));
    assert!(
        report(&out).contains("0 searches performed"),
        "{}",
        report(&out)
    );
}
