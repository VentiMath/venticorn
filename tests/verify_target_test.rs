// Modified for Venticorn: exercise file and module selection through the verifier.
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

struct Fixture(PathBuf);
impl Fixture {
    fn new(name: &str) -> Self {
        let root =
            std::env::temp_dir().join(format!("venticorn_target_{}_{name}", std::process::id()));
        fs::create_dir_all(root.join("library")).unwrap();
        fs::write(
            root.join("library/base.ac"),
            "type Item: axiom\nlet item: Item = axiom",
        )
        .unwrap();
        fs::write(
            root.join("library/main.ac"),
            "import base\ntheorem identity { base.item = base.item }",
        )
        .unwrap();
        fs::write(
            root.join("library/broken.ac"),
            "theorem impossible { false }",
        )
        .unwrap();
        fs::write(
            root.join("outside.ac"),
            "import base\ntheorem identity { base.item = base.item }",
        )
        .unwrap();
        Self(root)
    }
    fn check_strict(&self, target: &str) -> Output {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&self.0)
            .env("VENTICORN_LIBRARY", self.0.join("library"))
            .args(["check", "--strict", target])
            .output()
            .unwrap()
    }
    fn run(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_verify"))
            .current_dir(&self.0)
            .env("VENTICORN_LIBRARY", self.0.join("library"))
            .args(args)
            .output()
            .unwrap()
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn text(output: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}
#[test]
fn file_and_module_targets_verify_only_the_selected_module() {
    let fixture = Fixture::new("success");
    let absolute = fixture.0.join("library/main.ac");
    for args in [
        vec!["main"],
        vec!["--module", "main"],
        vec!["library/../library/main.ac"],
        vec![absolute.to_str().unwrap()],
        vec!["outside.ac"],
    ] {
        let output = fixture.run(&args);
        assert!(
            text(&output).contains("Verification succeeded."),
            "{}",
            text(&output)
        );
        assert!(output.status.success(), "{}", text(&output));
        assert!(text(&output).contains("1/1 OK"), "{}", text(&output));
    }
    let mut project =
        venticorn::project::Project::from_library_root(fixture.0.join("library")).unwrap();
    project
        .add_target_by_path(&fixture.0.join("library/../library/main.ac"))
        .unwrap();
    assert!(project
        .get_env_by_ref(&venticorn::module::ModuleRef::Name("main".to_string()))
        .is_some());
    assert!(project
        .get_env_by_ref(&venticorn::module::ModuleRef::File(absolute))
        .is_none());
}
#[test]
fn invalid_targets_and_failed_proofs_exit_unsuccessfully() {
    let fixture = Fixture::new("failure");
    fs::create_dir(fixture.0.join("directory.ac")).unwrap();
    fs::write(fixture.0.join("invalid.ac"), "theorem unfinished {").unwrap();
    for args in [
        vec!["missing.ac"],
        vec!["directory.ac"],
        vec!["missing"],
        vec!["../escape"],
        vec!["invalid.ac"],
        vec!["library/broken.ac"],
    ] {
        let output = fixture.run(&args);
        assert_eq!(output.status.code(), Some(1), "{}", text(&output));
        assert!(!text(&output).contains("panicked"), "{}", text(&output));
        assert!(
            text(&output).contains("error") || text(&output).contains("could not be verified"),
            "{}",
            text(&output)
        );
    }
    assert_eq!(
        fixture.run(&["main", "--module", "main"]).status.code(),
        Some(2)
    );
}
#[cfg(unix)]
#[test]
fn symlink_targets_keep_the_canonical_library_module_identity() {
    let fixture = Fixture::new("symlink");
    std::os::unix::fs::symlink(fixture.0.join("library/main.ac"), fixture.0.join("link.ac"))
        .unwrap();
    let mut project =
        venticorn::project::Project::from_library_root(fixture.0.join("library")).unwrap();
    project
        .add_target_by_path(&fixture.0.join("link.ac"))
        .unwrap();
    assert!(project
        .get_env_by_ref(&venticorn::module::ModuleRef::Name("main".to_string()))
        .is_some());
    assert!(fixture.run(&["link.ac"]).status.success());
}

#[test]
fn combined_command_separates_verification_and_editor_options() {
    let fixture = Fixture::new("combined");
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .env("VENTICORN_LIBRARY", fixture.0.join("library"))
            .args(args)
            .output()
            .unwrap()
    };
    for args in [
        &["--full", "main"][..],
        &["--module", "main"],
        &["outside.ac"],
    ] {
        let output = run(args);
        assert!(
            output.status.success() && text(&output).contains("1/1 OK"),
            "{}",
            text(&output)
        );
    }
    assert_eq!(run(&["broken"]).status.code(), Some(1));
    assert_eq!(run(&["--workspace-root", "."]).status.code(), Some(2));
    for arg in ["main", "--dataset", "--cache", "--full", "--filtered"] {
        assert_eq!(
            run(&["--extension-root", ".", arg]).status.code(),
            Some(2),
            "{arg}"
        );
    }
}

#[test]
fn standalone_search_selects_a_line_and_reports_bad_targets() {
    let fixture = Fixture::new("search");
    let run = |target: &str, line: &str| {
        Command::new(env!("CARGO_BIN_EXE_search"))
            .current_dir(&fixture.0)
            .env("VENTICORN_LIBRARY", fixture.0.join("library"))
            .args([target, line])
            .output()
            .unwrap()
    };
    for target in ["main", "library/main.ac", "outside.ac"] {
        let result = run(target, "2");
        assert!(
            result.status.success()
                && text(&result).contains("Success!")
                && text(&result).contains("checked refutation:")
                && !text(&result).contains("activating:"),
            "{}",
            text(&result)
        );
    }
    for (target, line) in [
        ("main", "0"),
        ("main", "300"),
        ("missing", "1"),
        ("absent.ac", "2"),
        ("broken", "1"),
    ] {
        let result = run(target, line);
        assert!(
            !result.status.success() && !text(&result).contains("panicked"),
            "{}",
            text(&result)
        );
    }
}

#[test]
fn combined_search_requires_a_target_and_a_positive_line() {
    let fixture = Fixture::new("line");
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .env("VENTICORN_LIBRARY", fixture.0.join("library"))
            .args(args)
            .output()
            .unwrap()
    };
    for args in [
        &["main", "--cache", "--line", "2"][..],
        &["main", "--line", "2"][..],
        &["--module", "main", "--line", "2"],
        &["outside.ac", "--line", "2"],
    ] {
        let result = run(args);
        assert!(
            result.status.success() && text(&result).contains("Success!"),
            "{}",
            text(&result)
        );
    }
    for args in [
        &["--line", "2"][..],
        &["main", "--line", "0"],
        &["main", "--line", "2", "--dataset"],
        &["--extension-root", ".", "--line", "1"],
    ] {
        let result = run(args);
        assert!(
            !result.status.success() && !text(&result).contains("panicked"),
            "{}",
            text(&result)
        );
    }
}

#[test]
fn filtered_line_search_requires_advice_and_reproves_the_goal() {
    let fixture = Fixture::new("filtered_line");
    let file = fixture.0.join("library/main.ac");
    let facts = "let p: Bool = axiom\naxiom premise { p }\n";
    fs::write(&file, format!("{facts}theorem goal {{ p }}")).unwrap();
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .env("VENTICORN_LIBRARY", fixture.0.join("library"))
            .args(["main", "--filtered", "--line", "3"])
            .output()
            .unwrap()
    };
    let cold = run();
    assert!(
        !cold.status.success() && text(&cold).contains("--cache"),
        "{}",
        text(&cold)
    );
    assert!(fixture.run(&["--cache", "main"]).status.success());
    let warm = run();
    assert!(
        warm.status.success() && text(&warm).contains("Success!"),
        "{}",
        text(&warm)
    );
    fs::write(&file, format!("{facts}theorem goal {{ not p }}")).unwrap();
    // A canonical file target must use the same enclosing theorem as its module.
    let file_run = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .current_dir(&fixture.0)
        .env("VENTICORN_LIBRARY", fixture.0.join("library"))
        .args(["library/main.ac", "--filtered", "--line", "3"])
        .output()
        .unwrap();
    assert!(
        !file_run.status.success()
            && text(&file_run).contains("proving")
            && !text(&file_run).contains("no usable"),
        "{}",
        text(&file_run)
    );
    let changed = run();
    assert!(
        !changed.status.success() && !text(&changed).contains("panicked"),
        "{}",
        text(&changed)
    );
}

#[test]
fn filtered_line_uses_the_enclosing_theorem_before_any_later_facts() {
    let fixture = Fixture::new("nested_line");
    let file = fixture.0.join("library/main.ac");
    let prefix =
        "let p: Bool = axiom\nlet q: Bool = axiom\naxiom premise { p }\ntheorem goal { p } by {\n";
    let write = |claim: &str| {
        fs::write(&file, format!("{prefix} {claim}\n}}\naxiom later {{ q }}")).unwrap()
    };
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .env("VENTICORN_LIBRARY", fixture.0.join("library"))
            .args(["main", "--filtered", "--line", "5"])
            .output()
            .unwrap()
    };
    write("p");
    assert!(fixture.run(&["--cache", "main"]).status.success());
    let warm = run();
    assert!(
        warm.status.success() && text(&warm).contains("Success!"),
        "{}",
        text(&warm)
    );
    write("q");
    let invalid = run();
    assert!(
        !invalid.status.success() && text(&invalid).contains("search exhausted"),
        "{}",
        text(&invalid)
    );
}

#[test]
fn filtered_line_search_retains_the_current_hypothesis() {
    let fixture = Fixture::new("hypothesis");
    let file = fixture.0.join("library/main.ac");
    fs::write(
        &file,
        "theorem goal(a: Bool) { a implies a } by {\n if a {\n  a\n }\n}",
    )
    .unwrap();
    let cached = fixture.run(&["--cache", "main"]);
    assert!(cached.status.success(), "{}", text(&cached));
    let result = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .current_dir(&fixture.0)
        .env("VENTICORN_LIBRARY", fixture.0.join("library"))
        .args(["main", "--filtered", "--line", "3"])
        .output()
        .unwrap();
    assert!(
        result.status.success() && text(&result).contains("Success!"),
        "{}",
        text(&result)
    );
}

#[test]
fn verifier_reports_both_sources_of_an_ambiguous_import() {
    let fixture = Fixture::new("ambiguous");
    let lib = fixture.0.join("library");
    fs::create_dir(lib.join("foo")).unwrap();
    fs::write(lib.join("main.ac"), "import foo").unwrap();
    fs::write(lib.join("foo/default.ac"), "type Item: axiom").unwrap();
    let single = fixture.run(&["--no-cache", "main"]);
    assert!(single.status.success(), "{}", text(&single));
    fs::write(lib.join("foo.ac"), "type Item: axiom").unwrap();
    let output = fixture.run(&["--no-cache", "main"]);
    let message = text(&output);
    assert!(!output.status.success());
    for part in ["ambiguous", "foo.ac", "foo/default.ac"] {
        assert!(message.contains(part), "{message}");
    }
}

#[test]
fn alternate_entry_point_spelling_cannot_bypass_import_resolution() {
    let fixture = Fixture::new("entry-point");
    let lib = fixture.0.join("library");
    fs::create_dir(lib.join("foo")).unwrap();
    fs::write(
        lib.join("foo/default.ac"),
        "type Item: axiom\nlet x: Item = axiom",
    )
    .unwrap();
    for main in [
        "import foo.default",
        "import foo\nimport foo.default\nlet y: foo.Item = default.x",
    ] {
        fs::write(lib.join("main.ac"), main).unwrap();
        let output = fixture.run(&["--no-cache", "main"]);
        assert!(!output.status.success());
        assert!(
            text(&output).contains("import 'foo' instead of 'foo.default'"),
            "{}",
            text(&output)
        );
    }
    fs::write(lib.join("main.ac"), "import foo\nlet y: foo.Item = foo.x").unwrap();
    let output = fixture.run(&["--no-cache", "main"]);
    assert!(output.status.success(), "{}", text(&output));
}

#[test]
fn both_commands_fail_when_a_cached_library_stops_verifying() {
    for (name, binary) in [
        ("verify", env!("CARGO_BIN_EXE_verify")),
        ("venticorn", env!("CARGO_BIN_EXE_venticorn")),
    ] {
        let fixture = Fixture::new(&format!("cached_{name}"));
        let library = fixture.0.join("library");
        let source = library.join("broken.ac");
        let verify = || {
            Command::new(binary)
                .current_dir(&fixture.0)
                .env("VENTICORN_LIBRARY", &library)
                .arg("--cache")
                .output()
                .unwrap()
        };
        fs::write(&source, "theorem claim { true }").unwrap();
        let good = verify();
        assert!(good.status.success(), "{}", text(&good));
        fs::write(&source, "theorem claim { false }").unwrap();
        let bad = verify();
        assert_eq!(bad.status.code(), Some(1), "{}", text(&bad));
        assert!(!text(&bad).contains("Verification succeeded."));
    }
}

#[test]
fn piped_source_uses_library_imports_and_never_reuses_previous_input() {
    let fixture = Fixture::new("pipe");
    let run = |source: &[u8]| {
        pipe(
            &fixture,
            env!("CARGO_BIN_EXE_verify"),
            &["--cache", "-"],
            source,
        )
    };
    let ok = run(b"import base\ntheorem { base.item = base.item }");
    assert!(
        ok.status.success() && text(&ok).contains("1/1 OK"),
        "{}",
        text(&ok)
    );
    let bad = run(b"theorem { false }");
    assert!(
        !bad.status.success() && text(&bad).contains("<stdin>"),
        "{}",
        text(&bad)
    );
    let invalid = run(&[0xff]);
    assert!(
        !invalid.status.success() && text(&invalid).contains("error reading standard input"),
        "{}",
        text(&invalid)
    );
    assert!(!fixture.0.join("<stdin>").exists());
}

fn pipe(fixture: &Fixture, binary: &str, args: &[&str], source: &[u8]) -> Output {
    use std::io::Write;
    use std::process::Stdio;
    let mut child = Command::new(binary)
        .current_dir(&fixture.0)
        .env("VENTICORN_LIBRARY", fixture.0.join("library"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(source).unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn append_checks_the_combined_source_without_writing_the_file() {
    let fixture = Fixture::new("append");
    let original = "import base\nlet x: base.Item = base.item\n// no final newline";
    let path = fixture.0.join("my proof.ac");
    fs::write(&path, original).unwrap();
    for binary in [
        env!("CARGO_BIN_EXE_verify"),
        env!("CARGO_BIN_EXE_venticorn"),
    ] {
        let run = |source: &[u8]| {
            pipe(
                &fixture,
                binary,
                &["--cache", "-", "--append-to", "my proof.ac"],
                source,
            )
        };
        let ok = run(b"theorem { x = base.item }");
        assert!(
            ok.status.success() && text(&ok).contains("1/1 OK"),
            "{}",
            text(&ok)
        );
        let bad = run(b"theorem { false }");
        assert!(
            !bad.status.success() && text(&bad).contains("<stdin>"),
            "{}",
            text(&bad)
        );
        assert_eq!(fs::read_to_string(&path).unwrap(), original);
    }
}

#[test]
fn append_reports_invalid_targets_and_unreadable_files() {
    let fixture = Fixture::new("append_errors");
    for args in [
        &["--append-to", "outside.ac"][..],
        &["main", "--append-to", "outside.ac"],
        &["--module", "main", "--append-to", "outside.ac"],
    ] {
        let out = fixture.run(args);
        assert!(
            !out.status.success() && text(&out).contains("--append-to"),
            "{}",
            text(&out)
        );
    }
    fs::write(fixture.0.join("invalid.ac"), [0xff]).unwrap();
    for name in ["missing.ac", "invalid.ac"] {
        let out = fixture.run(&["-", "--append-to", name]);
        assert!(
            !out.status.success()
                && text(&out).contains(name)
                && text(&out).contains("--append-to"),
            "{}",
            text(&out)
        );
    }
    let out = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .current_dir(&fixture.0)
        .args(["-", "--append-to", "outside.ac", "--line", "1"])
        .output()
        .unwrap();
    assert!(
        !out.status.success() && text(&out).contains("--line"),
        "{}",
        text(&out)
    );
}

#[test]
fn concrete_replay_checks_piped_claims_in_both_commands() {
    let fixture = Fixture::new("concrete");
    for binary in [
        env!("CARGO_BIN_EXE_verify"),
        env!("CARGO_BIN_EXE_venticorn"),
    ] {
        for flag in ["--certs", "--concrete"] {
            let args = [flag, "-"];
            let good = pipe(
                &fixture,
                binary,
                &args,
                b"import base\ntheorem identity { base.item = base.item }",
            );
            assert!(
                good.status.success() && text(&good).contains("1/1 OK"),
                "{}",
                text(&good)
            );
            let bad = pipe(&fixture, binary, &args, b"theorem impossible { false }");
            assert!(
                !bad.status.success() && text(&bad).contains("<stdin>"),
                "{}",
                text(&bad)
            );
            for option in ["--cache", "--filtered", "--nohash", "--dataset"] {
                let output = Command::new(binary)
                    .args([flag, option, "main"])
                    .output()
                    .unwrap();
                assert_eq!(output.status.code(), Some(2), "{}", text(&output));
            }
        }
    }
    let line = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .args(["--certs", "--line", "1", "main"])
        .output()
        .unwrap();
    assert_eq!(line.status.code(), Some(2));
}

#[test]
fn concrete_truth_closes_without_inventing_a_proof_line() {
    let fixture = Fixture::new("concrete_true");
    fs::write(fixture.0.join("library/truth.ac"), "theorem goal { true }").unwrap();
    let output = fixture.run(&["--concrete", "--module", "truth"]);
    assert!(
        output.status.success() && text(&output).contains("1/1 OK"),
        "{}",
        text(&output)
    );
}

#[test]
fn concrete_verification_bypasses_cached_module_results() {
    let fixture = Fixture::new("concrete_cached");
    fs::write(
        fixture.0.join("library/main.ac"),
        "theorem simple_truth { true }",
    )
    .unwrap();
    let run = |mode| {
        let output = fixture.run(&[mode, "main"]);
        let report = text(&output);
        assert!(
            output.status.success() && report.contains("1/1 OK"),
            "{report}"
        );
        report
    };
    run("--cache");
    assert!(run("--cache").contains("0 searches performed"));
    assert!(run("--certs").contains("1 searches performed"));
    let root = fixture.0.join("library/.venticorn-cache/certificates");
    let path = root.join("main.jsonl");
    let (module, proofs) =
        venticorn::certificate::CertificateSet::load_relative(&root, &path).unwrap();
    assert_eq!(module, venticorn::module::ModuleRef::Name("main".into()));
    assert_eq!(proofs.certs.len(), 1);
    assert_eq!(proofs.certs[0].goal, "simple_truth");
    assert!(proofs.certs[0].has_proof());
    assert!(run("--cache").contains("0 searches performed"));
}

#[test]
fn concrete_replay_resolves_nested_module_and_file_targets() {
    let fixture = Fixture::new("concrete_nested");
    let dir = fixture.0.join("library/foo");
    fs::create_dir(&dir).unwrap();
    fs::write(
        dir.join("bar.ac"),
        "import base\ntheorem goal { base.item = base.item }",
    )
    .unwrap();
    for target in ["foo.bar", "library/foo/bar.ac"] {
        let output = fixture.run(&["--concrete", target]);
        let report = text(&output);
        assert!(
            output.status.success() && report.contains("1/1 OK"),
            "{report}"
        );
    }
}

#[test]
fn nested_certificates_round_trip_by_import_name() {
    let fixture = Fixture::new("nested_jsonl");
    let lib = fixture.0.join("library");
    fs::create_dir(lib.join("foo")).unwrap();
    fs::write(lib.join("foo/bar.ac"), "theorem nested { true }").unwrap();
    let output = fixture.run(&["--certs", "foo.bar"]);
    assert!(output.status.success(), "{}", text(&output));
    let root = lib.join(".venticorn-cache/certificates");
    let inventory = venticorn::manifest::Manifest::load(&root).unwrap();
    assert!(inventory.matches_entry(
        "foo.bar",
        blake3::hash(&fs::read(lib.join("foo/bar.ac")).unwrap())
    ));
    assert!(!inventory.contains("bar"));
    let path = root.join("foo/bar.jsonl");
    use venticorn::certificate::CertificateSet;
    let (module, set) = CertificateSet::load_relative(&root, &path).unwrap();
    assert_eq!(module, venticorn::module::ModuleRef::Name("foo.bar".into()));
    assert_eq!(set.certs.len(), 1);
    assert!(CertificateSet::load_relative(&lib, &path).is_none());
    assert!(CertificateSet::load_relative(&root, &root.join("foo/../foo/bar.jsonl")).is_none());
}

const BASE_CLASSES: &str = "
typeclass F: Foo {
    foo_property: Bool
}
typeclass B: Bar extends Foo {
    bar_property: Bool
}
axiom bar_has_foo_property<B: Bar> {
    B.foo_property
}
typeclass Z: Baz extends Bar {
    baz_property: Bool
}";
const INHERITED_GOAL: &str = "theorem goal<B: Baz> { B.foo_property }";

#[test]
fn imported_inheritance_requires_verified_goals_before_filtering() {
    let fixture = Fixture::new("inherited");
    let lib = fixture.0.join("library");
    fs::write(lib.join("classes.ac"), BASE_CLASSES).unwrap();
    fs::write(
        lib.join("main.ac"),
        format!("from classes import Baz\n{INHERITED_GOAL}"),
    )
    .unwrap();
    for mode in ["--cache", "--filtered"] {
        let output = fixture.run(&[mode, "main"]);
        let report = text(&output);
        assert!(
            output.status.success() && report.contains("1/1 OK"),
            "{mode}: {report}"
        );
        if mode == "--filtered" {
            assert!(report.contains("0 filtered searches fell back"), "{report}");
        }
    }
}

#[test]
fn independent_replay_uses_local_and_imported_class_bounds() {
    let fixture = Fixture::new("concrete_inherited");
    let lib = fixture.0.join("library");
    fs::write(lib.join("classes.ac"), BASE_CLASSES).unwrap();
    for prefix in [BASE_CLASSES, "from classes import Baz"] {
        fs::write(lib.join("main.ac"), format!("{prefix}\n{INHERITED_GOAL}")).unwrap();
        let output = fixture.run(&["--concrete", "main"]);
        assert!(
            output.status.success() && text(&output).contains("1/1 OK"),
            "{}",
            text(&output)
        );
    }
}

#[test]
fn replay_rejects_circular_and_ambiguous_imports_before_search() {
    let fixture = Fixture::new("replay_imports");
    let lib = fixture.0.join("library");
    fs::write(lib.join("main.ac"), "import foo").unwrap();
    fs::write(lib.join("foo.ac"), "import main").unwrap();
    let cycle = fixture.run(&["--concrete", "main"]);
    assert!(
        !cycle.status.success() && text(&cycle).to_lowercase().contains("circular"),
        "{}",
        text(&cycle)
    );
    fs::create_dir(lib.join("foo")).unwrap();
    fs::write(lib.join("foo/default.ac"), "type Item: axiom").unwrap();
    let ambiguous = fixture.run(&["--concrete", "main"]);
    assert!(
        !ambiguous.status.success() && text(&ambiguous).contains("ambiguous"),
        "{}",
        text(&ambiguous)
    );
}

#[test]
fn concrete_replay_sees_local_arguments_in_recursive_definitions() {
    let fixture = Fixture::new("concrete_local");
    fs::write(
        fixture.0.join("library/main.ac"),
        r#"
        inductive Nat {
            0
            suc(Nat)
        }
        attributes Nat {
            define add(self, other: Nat) -> Nat {
                match other {
                    Nat.0 {
                        self
                    }
                    Nat.suc(pred) {
                        self.add(pred).suc
                    }
                }
            }
        }

        numerals Nat

        theorem goal(a: Nat) {
            a + 0 = a
        }
    "#,
    )
    .unwrap();
    let output = fixture.run(&["--concrete", "main"]);
    assert!(
        output.status.success() && text(&output).contains("1/1 OK"),
        "{}",
        text(&output)
    );
}

#[test]
fn nohash_reproves_even_after_a_result_hit() {
    let fixture = Fixture::new("nohash");
    fs::write(
        fixture.0.join("library/main.ac"),
        "theorem trivial { true }",
    )
    .unwrap();
    assert!(fixture.run(&["--cache", "main"]).status.success());
    assert!(text(&fixture.run(&["--cache", "main"])).contains("0 searches performed"));
    let output = fixture.run(&["--nohash", "main"]);
    assert!(
        output.status.success() && text(&output).contains("1 searches performed"),
        "{}",
        text(&output)
    );
}

#[test]
fn fresh_certificate_check_writes_no_cache() {
    let fixture = Fixture::new("cert_no_disk");
    fs::write(
        fixture.0.join("library/main.ac"),
        "theorem trivial { true }",
    )
    .unwrap();
    for args in [
        &["--certs", "--no-cache", "main"][..],
        &["--no-cache", "main"],
        &["--full", "main"],
    ] {
        let output = fixture.run(args);
        let report = text(&output);
        assert!(output.status.success(), "{report}");
        assert_eq!(report.matches("reproving: main").count(), 1, "{report}");
        assert!(report.contains("1 searches performed"), "{report}");
        assert!(report.contains("1 certificates created"), "{report}");
        assert!(!fixture.0.join("library/.venticorn-cache").exists());
    }
}

#[test]
fn a_stale_certificate_cannot_verify_a_false_claim_or_replace_the_good_store() {
    let fixture = Fixture::new("stale_replay");
    let lib = fixture.0.join("library");
    let path = lib.join("main.ac");
    let verify = || fixture.run(&["--certs", "main"]);
    fs::write(&path, "theorem unchanged_name { true }").unwrap();
    let first = verify();
    assert!(first.status.success(), "{}", text(&first));
    let saved = lib.join(".venticorn-cache/certificates/main.jsonl");
    let inventory = saved.with_file_name("manifest.json");
    let original = fs::read(&inventory).unwrap();
    let before = fs::read(&saved).unwrap();
    fs::write(&path, "theorem unchanged_name { false }").unwrap();
    let failed = verify();
    let report = text(&failed);
    assert_eq!(failed.status.code(), Some(1), "{report}");
    assert!(
        report.contains("1 searches performed") && report.contains("0/1 OK"),
        "{report}"
    );
    assert_eq!(fs::read(saved).unwrap(), before);
    assert_eq!(fs::read(inventory).unwrap(), original);
}

#[test]
fn a_second_certificate_build_checks_the_proof_without_searching() {
    use venticorn::{persistent_cache::CachePolicy, project::Project};
    let fixture = Fixture::new("replay_stats");
    let lib = fixture.0.join("library");
    let mut project = Project::from_library_root(lib.clone()).unwrap();
    project.use_certs = true;
    project.set_cache_policy(CachePolicy::ReadWrite);
    assert!(project.add_target_by_name("main"));
    let file = lib.join(".venticorn-cache/certificates/main.jsonl");
    let mut first = None;
    for pass in 0..2 {
        let mut ranges = Vec::new();
        let metrics = {
            let mut builder = project.builder(|event| {
                if let Some(range) = event.verified {
                    ranges.push(range);
                }
            });
            project.build(&mut builder);
            assert!(builder.status.is_good());
            assert!(builder.certificates().is_some());
            builder.metrics
        };
        let content = fs::read_to_string(&file).unwrap();
        assert_eq!(content.lines().count(), 1);
        assert_eq!(first.get_or_insert_with(|| content.clone()), &content);
        assert_eq!(ranges.len(), 1);
        if pass == 1 {
            assert_eq!(metrics.search_time, 0.0);
        }
        assert_eq!((metrics.goals_done, metrics.goals_total), (1, 1));
        assert_eq!(metrics.unused_certs, 0);
        assert_eq!((metrics.cached_certs, metrics.num_cached), (pass, pass));
        assert_eq!(
            (metrics.searches_total, metrics.num_success),
            (1 - pass, 1 - pass)
        );
    }
}

#[test]
fn replay_skips_invalid_duplicates_and_drops_only_unused_records() {
    use venticorn::{
        certificate::{Certificate, CertificateStore},
        persistent_cache::CachePolicy,
        project::Project,
    };
    let fixture = Fixture::new("replay_duplicates");
    let lib = fixture.0.join("library");
    let file = lib.join(".venticorn-cache/certificates/main.jsonl");
    let mut project = Project::from_library_root(lib).unwrap();
    project.use_certs = true;
    project.set_cache_policy(CachePolicy::ReadWrite);
    assert!(project.add_target_by_name("main"));
    assert!(project.sync_build_report().status.is_good());
    let original = CertificateStore::load(&file).unwrap();
    let good = original.certs[0].clone();
    CertificateStore {
        certs: vec![
            Certificate::placeholder(good.goal.clone()),
            Certificate::new(good.goal.clone(), Some(vec!["???".into()])),
            good.clone(),
            good,
            Certificate::placeholder("gone".into()),
        ],
    }
    .save(&file)
    .unwrap();
    let mut builder = project.builder(|_| {});
    project.build(&mut builder);
    assert!(builder.status.is_good());
    assert_eq!(
        (
            builder.cached_certs,
            builder.unused_certs,
            builder.searches_total
        ),
        (1, 4, 0)
    );
    assert_eq!(CertificateStore::load(&file).unwrap(), original);
}

#[test]
fn verify_requires_saved_proofs_and_never_populates_a_cache() {
    let fixture = Fixture::new("verify_saved");
    let lib = fixture.0.join("library");
    assert!(fixture.run(&["--cache", "main"]).status.success());
    let run = || fixture.run(&["--verify", "main"]);
    let miss = run();
    assert_eq!(miss.status.code(), Some(1), "{}", text(&miss));
    assert!(text(&miss).contains("certificate"));
    let file = lib.join(".venticorn-cache/certificates/main.jsonl");
    assert!(!file.exists());
    let cold = fixture.run(&["--certs", "main"]);
    assert!(cold.status.success(), "{}", text(&cold));
    let before = fs::read(&file).unwrap();
    for args in [
        &["--reverify", "main"][..],
        &["--verify", "main"],
        &["--verify", "--certs", "main"],
    ] {
        let out = fixture.run(args);
        let report = text(&out);
        assert!(
            out.status.success()
                && report.contains("1 cached certificates")
                && report.contains("0 searches performed"),
            "{report}"
        );
    }
    fs::write(lib.join("main.ac"), "theorem identity { false }").unwrap();
    let stale = run();
    assert_eq!(stale.status.code(), Some(1), "{}", text(&stale));
    assert!(text(&stale).contains("certificate"));
    assert_eq!(fs::read(file).unwrap(), before);
}

#[test]
fn verify_reports_a_bad_occurrence_instead_of_substituting_a_later_proof() {
    let fixture = Fixture::new("strict_duplicate");
    let file = fixture
        .0
        .join("library/.venticorn-cache/certificates/main.jsonl");
    assert!(fixture.run(&["--certs", "main"]).status.success());
    let original = fs::read_to_string(&file).unwrap();
    let corrupted = format!("{}\n{original}", r#"{"goal":"identity","proof":null}"#);
    fs::write(&file, &corrupted).unwrap();
    let out = fixture.run(&["--verify", "main"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(
        text(&out).contains("certificate has no proof"),
        "{}",
        text(&out)
    );
    assert_eq!(fs::read_to_string(&file).unwrap(), corrupted);
    let repaired = fixture.run(&["--certs", "main"]);
    assert!(
        repaired.status.success() && text(&repaired).contains("0 searches performed"),
        "{}",
        text(&repaired)
    );
    assert_eq!(fs::read_to_string(&file).unwrap(), original);
}

#[test]
fn replay_reconstructs_imports_after_a_dependency_changes() {
    let fixture = Fixture::new("replay_import");
    let root = fixture.0.join("library");
    let base = root.join("base.ac");
    fs::write(&base, "let flag: Bool = axiom\naxiom enabled { flag }").unwrap();
    fs::write(
        root.join("main.ac"),
        "import base\ntheorem enabled { base.flag }",
    )
    .unwrap();
    let cold = fixture.run(&["--certs", "main"]);
    assert!(cold.status.success(), "{}", text(&cold));
    let path = root.join(".venticorn-cache/certificates/main.jsonl");
    let original = fs::read(&path).unwrap();
    fs::write(base, "let flag: Bool = axiom").unwrap();
    let stale = fixture.run(&["--verify", "main"]);
    assert_eq!(stale.status.code(), Some(1), "{}", text(&stale));
    let report = text(&stale);
    assert!(
        report.contains("saved certificate failed to verify")
            && report.contains("no contradiction"),
        "{report}"
    );
    assert_eq!(fs::read(path).unwrap(), original);
    use venticorn::project::{Project, ProjectConfig};
    fs::rename(&root, fixture.0.join("venticorn-library")).unwrap();
    let mut project = Project::local_with_config(
        &fixture.0,
        ProjectConfig {
            use_certs: true,
            verify: true,
            check_hashes: false,
            ..ProjectConfig::default()
        },
    )
    .unwrap();
    project.try_add_target_by_name("main").unwrap();
    let mut builder = project.builder(|_| {});
    project.build(&mut builder);
    assert!(builder.status.is_error());
    assert_eq!(builder.searches_total, 0);
}

#[test]
fn line_verification_counts_only_the_selected_goal() {
    use venticorn::verifier::{Verifier, VerifierMode};
    let fixture = Fixture::new("selected_goal");
    fs::write(
        fixture.0.join("library/main.ac"),
        "theorem first { true }\ntheorem later { false }",
    )
    .unwrap();
    fs::rename(
        fixture.0.join("library"),
        fixture.0.join("venticorn-library"),
    )
    .unwrap();
    let run = |target: Option<&str>, line| {
        Verifier::new(VerifierMode::Full, target.map(String::from), false)
            .with_line(line)
            .verify_with_events(&fixture.0)
    };
    let result = run(Some("main"), 1).unwrap();
    assert_eq!(
        (
            result.num_verified(),
            result.metrics.goals_total,
            result.metrics.searches_total
        ),
        (1, 1, 1)
    );
    for line in [0, 2, 99] {
        assert!(run(Some("main"), line).is_err());
    }
    assert!(run(None, 1).is_err());
    assert!(run(Some("-"), 1).is_err());
}

#[test]
fn selected_replay_checks_the_saved_proof_without_writing_or_searching() {
    let fixture = Fixture::new("line_read_only");
    let library = fixture.0.join("library");
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .env("VENTICORN_LIBRARY", &library)
            .args(["--verify", "main", "--line", "2"])
            .output()
            .unwrap()
    };
    assert_eq!(run().status.code(), Some(1));
    assert!(fixture.run(&["--certs", "main"]).status.success());
    let path = library.join(".venticorn-cache/certificates/main.jsonl");
    let saved = fs::read(&path).unwrap();
    fs::write(
        library.join("main.ac"),
        "import base\ntheorem identity { base.item = base.item }\ntheorem later { false }",
    )
    .unwrap();
    let out = run();
    let report = text(&out);
    assert!(
        out.status.success()
            && report.contains("0 searches performed")
            && report.contains("checked refutation:"),
        "{report}"
    );
    for mode in ["reverify", "check"] {
        let named = Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .args([mode, "--lib", "library", "main", "--line", "2"])
            .output()
            .unwrap();
        assert!(
            named.status.success() && text(&named).contains("0 searches performed"),
            "{named:?}"
        );
        assert_eq!(fs::read(&path).unwrap(), saved);
    }
}

#[test]
fn reverify_on_a_writable_project_never_repairs_a_missing_certificate() {
    use venticorn::{persistent_cache::CachePolicy, project::Project};
    let fixture = Fixture::new("builder_reverify");
    let lib = fixture.0.join("library");
    let mut project = Project::from_library_root(lib.clone()).unwrap();
    project.use_certs = true;
    project.set_cache_policy(CachePolicy::ReadWrite);
    assert!(project.add_target_by_name("main"));
    let file = lib.join(".venticorn-cache/certificates/main.jsonl");
    let mut strict = project.builder(|_| {});
    strict.reverify = true;
    strict.build(&project);
    assert!(!strict.status.is_good());
    assert_eq!(strict.searches_total, 0);
    assert!(!file.exists());
    assert!(project.sync_build_report().status.is_good());
    let mut doubled = fs::read_to_string(&file).unwrap();
    doubled = doubled.repeat(2);
    fs::write(&file, &doubled).unwrap();
    let mut strict = project.builder(|_| {});
    strict.reverify = true;
    strict.build(&project);
    assert!(strict.status.is_good());
    assert_eq!((strict.cached_certs, strict.searches_total), (1, 0));
    assert_eq!(fs::read_to_string(file).unwrap(), doubled);
}

#[test]
fn strict_verifier_replays_after_generation_and_a_warm_read() {
    use venticorn::{persistent_cache::CachePolicy, project::ProjectConfig, verifier::Verifier};
    let fixture = Fixture::new("three_pass");
    let start = fixture.0.join("venticorn-library");
    fs::rename(fixture.0.join("library"), &start).unwrap();
    let run = |verify| {
        Verifier::with_config(
            ProjectConfig {
                use_certs: true,
                verify,
                check_hashes: false,
                cache_policy: if verify {
                    CachePolicy::ReadOnly
                } else {
                    CachePolicy::ReadWrite
                },
            },
            Some("main".into()),
            false,
        )
        .verify_with_events(&start)
    };
    let cold = run(false).unwrap();
    assert_eq!(
        (cold.metrics.searches_total, cold.metrics.cached_certs),
        (1, 0)
    );
    let file = start.join(".venticorn-cache/certificates/main.jsonl");
    let before = fs::read(&file).unwrap();
    for output in [run(false).unwrap(), run(true).unwrap()] {
        assert!(output.status.is_good());
        assert_eq!(
            (output.metrics.goals_total, output.metrics.goals_done),
            (1, 1)
        );
        assert_eq!(
            (output.metrics.searches_total, output.metrics.cached_certs),
            (0, 1)
        );
    }
    assert_eq!(fs::read(&file).unwrap(), before);
    let mut store = venticorn::certificate::CertificateStore::load(&file).unwrap();
    store.certs[0]
        .proof
        .as_mut()
        .unwrap()
        .push("unknown_suffix".to_owned());
    store.save(&file).unwrap();
    let submitted = fs::read(&file).unwrap();
    assert!(matches!(run(true), Err(error) if error=="verification failed"));
    assert_eq!(fs::read(&file).unwrap(), submitted);
}

#[test]
fn partial_builds_keep_other_manifest_entries_and_replay_never_repairs_metadata() {
    let fixture = Fixture::new("manifest_selection");
    let lib = fixture.0.join("library");
    fs::write(lib.join("other.ac"), "theorem fine { true }").unwrap();
    let root = lib.join(".venticorn-cache/certificates");
    for name in ["main", "other"] {
        let result = fixture.run(&["--certs", name]);
        assert!(result.status.success(), "{}", text(&result));
    }
    let manifest = venticorn::manifest::Manifest::load(&root).unwrap();
    for name in ["main", "other"] {
        assert!(manifest.matches_entry(
            name,
            blake3::hash(&fs::read(lib.join(format!("{name}.ac"))).unwrap())
        ));
    }
    let path = root.join("manifest.json");
    fs::write(&path, "not a manifest").unwrap();
    let strict = fixture.run(&["--reverify", "main"]);
    assert!(strict.status.success(), "{}", text(&strict));
    assert_eq!(fs::read(&path).unwrap(), b"not a manifest");
    assert!(fixture.run(&["--certs", "other"]).status.success());
    assert!(venticorn::manifest::Manifest::load(&root)
        .unwrap()
        .contains("other"));
}

#[test]
fn matching_source_digests_never_certify_a_missing_proof() {
    use venticorn::persistent_cache::CachePolicy;
    use venticorn::project::Project;
    let fixture = Fixture::new("exact_certificate");
    let lib = fixture.0.join("library");
    fs::write(
        lib.join("main.ac"),
        "theorem first { true }\ntheorem second { true }",
    )
    .unwrap();
    let run = || {
        let mut p = Project::from_library_root(lib.clone()).unwrap();
        p.use_certs = true;
        p.check_hashes = true;
        p.set_cache_policy(CachePolicy::ReadWrite);
        assert!(p.add_target_by_name("main"));
        let mut b = p.builder(|_| {});
        p.build(&mut b);
        assert!(b.status.is_good());
        assert_eq!(b.goals_done, 2);
        b.metrics
    };
    assert_eq!(run().searches_total, 2);
    let exact = run();
    assert_eq!(exact.cached_certs, 2);
    assert_eq!(exact.certs_created, 0);
    assert_eq!((exact.modules_cached, exact.modules_total), (1, 1));
    let path = lib.join(".venticorn-cache/certificates/main.jsonl");
    let mut store = venticorn::certificate::CertificateStore::load(&path).unwrap();
    store.certs[1].proof = None;
    store.save(&path).unwrap();
    let repaired = run();
    assert_eq!(repaired.modules_cached, 0);
    assert_eq!(repaired.certs_created, 1);
    assert_eq!((repaired.cached_certs, repaired.searches_total), (1, 1));
    assert_eq!(run().cached_certs, 2);
}

#[test]
fn adding_an_importer_reuses_only_the_matching_certificate_module() {
    use venticorn::{persistent_cache::CachePolicy, project::Project};
    let fixture = Fixture::new("reuse_dependency");
    let lib = fixture.0.join("library");
    fs::write(
        lib.join("base.ac"),
        "let item: Bool = axiom\ntheorem original { item = item }",
    )
    .unwrap();
    let run = |include_main| {
        let mut p = Project::from_library_root(lib.clone()).unwrap();
        p.use_certs = true;
        p.set_cache_policy(CachePolicy::ReadWrite);
        assert!(p.add_target_by_name("base"));
        if include_main {
            assert!(p.add_target_by_name("main"));
        }
        let mut b = p.builder(|_| {});
        p.build(&mut b);
        assert!(b.status.is_good());
        b.metrics
    };
    let initial = run(false);
    assert_eq!(
        (
            initial.modules_total,
            initial.modules_cached,
            initial.certs_created
        ),
        (1, 0, 1)
    );
    let path = lib.join(".venticorn-cache/certificates/base.jsonl");
    let original = fs::File::open(&path).unwrap();
    let both = run(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        assert_eq!(
            original.metadata().unwrap().ino(),
            fs::metadata(&path).unwrap().ino()
        );
    }
    assert_eq!(
        original.metadata().unwrap().modified().unwrap(),
        fs::metadata(&path).unwrap().modified().unwrap()
    );
    assert_eq!(
        (both.modules_total, both.modules_cached, both.certs_created),
        (2, 1, 1)
    );
    assert_eq!(run(true).modules_cached, 2);
    fs::write(
        lib.join("base.ac"),
        "let item: Bool = axiom\ntheorem renamed { item = item }",
    )
    .unwrap();
    let changed = run(true);
    assert_eq!(
        (
            changed.modules_cached,
            changed.cached_certs,
            changed.certs_created
        ),
        (0, 1, 1)
    );
}

#[test]
fn ordinary_runs_create_then_check_proofs_and_reject_changed_goals() {
    let fx = Fixture::new("default_proofs");
    let cold = fx.run(&["main"]);
    assert!(
        cold.status.success() && text(&cold).contains("1 searches performed"),
        "{}",
        text(&cold)
    );
    let saved =
        fx.0.join("library/.venticorn-cache/certificates/main.jsonl");
    let original = fs::read(&saved).unwrap();
    let warm = fx.run(&["main"]);
    assert!(
        warm.status.success()
            && text(&warm).contains("1 cached certificates")
            && text(&warm).contains("0 searches performed"),
        "{}",
        text(&warm)
    );
    fs::write(fx.0.join("library/main.ac"), "theorem identity { false }").unwrap();
    let failed = fx.run(&["main"]);
    assert!(
        !failed.status.success() && text(&failed).contains("0/1 OK"),
        "{}",
        text(&failed)
    );
    assert_eq!(fs::read(saved).unwrap(), original);
}

#[test]
fn certificate_runs_leave_the_result_cache_alone() {
    let fx = Fixture::new("only_proofs");
    let cache = fx.0.join("library/.venticorn-cache");
    for flags in [&["main"][..], &["--certs", "main"], &["--reverify", "main"]] {
        let output = fx.run(flags);
        assert!(output.status.success(), "{}", text(&output));
        let entries = fs::read_dir(&cache)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect::<Vec<_>>();
        assert_eq!(entries, [cache.join("certificates")]);
    }
}

#[test]
fn standalone_files_round_trip_without_overwriting_neighbors() {
    let fx = Fixture::new("standalone_proofs");
    let neighbor = fx.0.join("outside.jsonl");
    fs::write(&neighbor, "keep").unwrap();
    let other = fx.0.join("second");
    fs::create_dir(&other).unwrap();
    fs::copy(fx.0.join("outside.ac"), other.join("outside.ac")).unwrap();
    assert!(fx.run(&["outside.ac"]).status.success());
    let check = fx.run(&["--reverify", "outside.ac"]);
    assert!(
        check.status.success() && text(&check).contains("0 searches performed"),
        "{}",
        text(&check)
    );
    assert!(!fx
        .run(&["--reverify", "second/outside.ac"])
        .status
        .success());
    fs::write(fx.0.join("outside.ac"), "theorem identity { false }").unwrap();
    assert!(!fx.run(&["--reverify", "outside.ac"]).status.success());
    assert_eq!(fs::read_to_string(neighbor).unwrap(), "keep");
}

#[test]
fn verification_lists_at_most_five_targets() {
    let fx = Fixture::new("summary");
    let root = fx.0.join("library");
    fs::write(root.join("broken.ac"), "theorem fixed { true }").unwrap();
    for name in ["two", "one"] {
        fs::write(root.join(format!("{name}.ac")), "theorem fine { true }").unwrap();
    }
    let small = fx.run(&[]);
    assert!(
        small.status.success()
            && text(&small).contains("verifying modules: base, broken, main, one, two"),
        "{}",
        text(&small)
    );
    fs::write(root.join("six.ac"), "theorem fine { true }").unwrap();
    let big = fx.run(&[]);
    assert!(
        big.status.success()
            && text(&big).contains("verifying 6 modules...")
            && !text(&big).contains("verifying modules:"),
        "{}",
        text(&big)
    );
}

#[test]
fn partial_certificate_build_keeps_unrelated_sources_and_proofs() {
    let fx = Fixture::new("partial_inventory");
    let lib = fx.0.join("library");
    let cache = lib.join(".venticorn-cache/certificates");
    fs::write(lib.join("other.ac"), "theorem unrelated { true }").unwrap();
    assert!(fx.run(&["other"]).status.success());
    let proof = cache.join("other.jsonl");
    let original = fs::read(&proof).unwrap();
    let modified = fs::metadata(&proof).unwrap().modified().unwrap();
    assert!(fx.run(&["main"]).status.success());
    let manifest = venticorn::manifest::Manifest::load(&cache).unwrap();
    for name in ["main", "other"] {
        let bytes = fs::read(lib.join(format!("{name}.ac"))).unwrap();
        assert!(manifest.matches_entry(name, blake3::hash(&bytes)));
        assert!(fx.run(&["--reverify", name]).status.success());
    }
    assert_eq!(fs::read(&proof).unwrap(), original);
    assert_eq!(fs::metadata(proof).unwrap().modified().unwrap(), modified);
}

#[test]
fn a_warning_cannot_publish_a_new_digest_or_replace_a_proof() {
    let fx = Fixture::new("warning_inventory");
    let lib = fx.0.join("library");
    let cache = lib.join(".venticorn-cache/certificates");
    assert!(fx.run(&["main"]).status.success());
    let snapshot =
        || ["manifest.json", "main.jsonl"].map(|file| fs::read(cache.join(file)).unwrap());
    let saved = snapshot();
    fs::write(
        lib.join("main.ac"),
        "theorem first { true }\ntheorem broken { false }",
    )
    .unwrap();
    let output = fx.run(&["main"]);
    assert!(
        !output.status.success() && text(&output).contains("1/2 OK"),
        "{}",
        text(&output)
    );
    assert_eq!(snapshot(), saved);
    assert!(!fx.run(&["--reverify", "main"]).status.success());
    assert_eq!(snapshot(), saved);
}

#[test]
fn reverting_a_failed_edit_restores_every_saved_occurrence() {
    let fx = Fixture::new("certificate_undo");
    let lib = fx.0.join("library");
    let path = lib.join("main.ac");
    let cache = lib.join(".venticorn-cache/certificates");
    let original = "theorem first { true }\ntheorem second { true }\ntheorem third { true }";
    fs::write(&path, original).unwrap();
    assert!(fx.run(&["main"]).status.success());
    let file = cache.join("main.jsonl");
    let saved = fs::read(&file).unwrap();
    assert_eq!(String::from_utf8_lossy(&saved).lines().count(), 3);
    fs::write(
        &path,
        "theorem first { true }\ntheorem replacement { false }",
    )
    .unwrap();
    let failed = fx.run(&["main"]);
    assert!(
        !failed.status.success() && text(&failed).contains("1/2 OK"),
        "{}",
        text(&failed)
    );
    assert_eq!(fs::read(&file).unwrap(), saved);
    fs::write(&path, original).unwrap();
    let restored = fx.run(&["--reverify", "main"]);
    let log = text(&restored);
    assert!(
        restored.status.success()
            && log.contains("3 cached certificates")
            && log.lines().any(|s| s == "0 searches performed"),
        "{log}"
    );
    assert_eq!(fs::read(&file).unwrap(), saved);
}

#[test]
fn explicit_library_overrides_discovery_without_changing_relative_targets() {
    let fixture = Fixture::new("explicit_root");
    fs::create_dir(fixture.0.join("selected")).unwrap();
    fs::write(
        fixture.0.join("selected/example.ac"),
        "theorem valid { true }",
    )
    .unwrap();
    for target in ["example", "selected/example.ac"] {
        let result = fixture.run(&["--lib", "selected", "--no-cache", target]);
        assert!(result.status.success(), "{}", text(&result));
    }
    assert!(!fixture.run(&["--lib", "missing", "main"]).status.success());
    assert!(!fixture
        .run(&["--lib", "outside.ac", "main"])
        .status
        .success());
}

#[test]
fn training_sink_cannot_fall_back_to_search_or_ignore_output_errors() {
    use venticorn::{persistent_cache::CachePolicy, project::Project};
    let fixture = Fixture::new("training_sink");
    let mut project = Project::from_library_root(fixture.0.join("library")).unwrap();
    project.use_certs = true;
    project.set_cache_policy(CachePolicy::ReadWrite);
    assert!(project.add_target_by_name("main"));
    let mut out = Vec::new();
    {
        let mut builder = project.builder(|_| {});
        builder.set_training_output(&mut out);
        builder.build(&project);
        assert!(!builder.status.is_good());
        assert_eq!(builder.searches_total, 0);
    }
    assert!(out.is_empty());
    assert!(project.sync_build_report().status.is_good());
    let mut tiny = [0u8; 1];
    let mut builder = project.builder(|_| {});
    builder.set_training_output(&mut tiny[..]);
    builder.build(&project);
    assert!(!builder.status.is_good());
    assert_eq!(builder.searches_total, 0);
}

#[test]
fn training_export_checks_each_proof_without_replacing_user_files() {
    let fixture = Fixture::new("training_directory");
    let export = |dir: &str| fixture.run(&["--generate-training", dir, "main"]);
    let output = fixture.0.join("records");
    fs::create_dir(&output).unwrap();
    fs::write(output.join("notes.txt"), "keep").unwrap();
    let first = output.join("proof_00000.txt");
    assert!(!export("records").status.success());
    assert!(!first.exists());
    assert!(fixture.run(&["--certs", "main"]).status.success());
    let cache = fixture
        .0
        .join("library/.venticorn-cache/certificates/main.jsonl");
    let before = fs::read(&cache).unwrap();
    let result = export("records");
    assert!(result.status.success(), "{}", text(&result));
    assert!(text(&result).contains("0 searches performed"));
    let record = fs::read_to_string(&first).unwrap();
    assert!(record.starts_with("@G\ntheorem identity"));
    assert!(record.contains("\n@C\n") && record.contains("\n@P\n"));
    assert!(!export("records").status.success());
    assert_eq!(fs::read_to_string(&first).unwrap(), record);
    assert_eq!(
        fs::read_to_string(output.join("notes.txt")).unwrap(),
        "keep"
    );
    fs::write(
        fixture.0.join("library/main.ac"),
        "theorem identity { false }",
    )
    .unwrap();
    assert!(!export("stale").status.success());
    assert!(!fixture.0.join("stale/proof_00000.txt").exists());
    assert_eq!(fs::read(cache).unwrap(), before);
}

#[test]
fn named_commands_share_the_verifier_and_library_selection() {
    let fixture = Fixture::new("commands");
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .env_remove("VENTICORN_LIBRARY")
            .args(args)
            .output()
            .unwrap()
    };
    for args in [
        &["--lib", "library", "verify", "main", "--no-cache"][..],
        &["verify", "--lib", "library", "--no-cache", "main"],
        &["verify", "--lib", "library", "main", "--line", "2"],
        &["serve", "--help"],
        &["docs", "--help"],
        &["training", "--help"],
        &["reverify", "--help"],
    ] {
        let output = run(args);
        assert!(output.status.success(), "{args:?} {output:?}");
    }
    assert!(!run(&["--lib", "library", "reverify"]).status.success());
    assert!(!run(&["reverify", "--no-cache"]).status.success());
    assert!(!run(&["training"]).status.success());
}

#[test]
fn empty_modules_complete_certificate_builds_and_replay() {
    let fixture = Fixture::new("empty_proofs");
    let library = fixture.0.join("library");
    fs::write(library.join("empty.ac"), "").unwrap();
    let run = fixture.run(&["--certs", "empty"]);
    assert!(run.status.success(), "{run:?}");
    let empty = library.join(".venticorn-cache/certificates/empty.jsonl");
    assert_eq!(fs::read(&empty).unwrap(), b"");
    let replay = fixture.run(&["--reverify", "empty"]);
    assert!(replay.status.success(), "{replay:?}");
    assert_eq!(fs::read(&empty).unwrap(), b"");
}

#[test]
fn unfinished_builds_cannot_replace_the_last_complete_library() {
    let fx = Fixture::new("unfinished_sources");
    fs::write(fx.0.join("library/broken.ac"), "theorem fixed { true }").unwrap();
    let lib = fx.0.join("library");
    let cache = lib.join(".venticorn-cache/certificates");
    fs::write(lib.join("main.ac"), "theorem old { true }").unwrap();
    fs::write(lib.join("other.ac"), "theorem fine { true }").unwrap();
    assert!(fx.run(&["--certs"]).status.success());
    let snapshot =
        || ["manifest.json", "main.jsonl", "other.jsonl"].map(|f| fs::read(cache.join(f)).unwrap());
    let good = snapshot();
    fs::write(lib.join("main.ac"), "theorem renamed { true }").unwrap();
    fs::write(
        lib.join("other.ac"),
        "theorem fine { true }\ntheorem broken { false }",
    )
    .unwrap();
    assert!(!fx.run(&["--certs"]).status.success());
    assert_eq!(good, snapshot());
    assert!(!fx.run(&["--reverify", "main"]).status.success());
    assert!(fs::read_to_string(cache.join(".partial/main.jsonl"))
        .unwrap()
        .contains("renamed"));
    fs::write(lib.join("other.ac"), "theorem fine { true }").unwrap();
    assert!(fx.run(&["--certs"]).status.success());
    let replay = fx.run(&["--reverify"]);
    assert!(replay.status.success(), "{}", text(&replay));
    assert!(!text(&replay).contains("reproving:"), "{}", text(&replay));
    assert!(!cache.join(".partial/main.jsonl").exists());
    assert_eq!(
        fs::read_to_string(cache.join("main.jsonl"))
            .unwrap()
            .lines()
            .count(),
        1
    );
}

#[test]
fn select_reads_checked_proofs_by_module_and_file_without_searching() {
    let fx = Fixture::new("select");
    let select = |target: &str, line: &str| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fx.0)
            .env("VENTICORN_LIBRARY", fx.0.join("library"))
            .args(["select", target, line])
            .output()
            .unwrap()
    };
    let before = select("main", "2");
    assert!(before.status.success(), "{}", text(&before));
    assert!(text(&before).contains("No checked proof available."));
    assert!(!fx.0.join("library/.venticorn-cache").exists());
    assert!(fx.run(&["--certs", "main"]).status.success());
    for target in ["main", "library/main.ac"] {
        let output = select(target, "2");
        assert!(output.status.success(), "{}", text(&output));
        let report = text(&output);
        assert!(
            report.contains("identity")
                && !report.contains("No checked")
                && !report.contains("searches performed"),
            "{report}"
        );
    }
    for (target, line) in [("main", "0"), ("missing", "1"), ("main", "99")] {
        assert!(!select(target, line).status.success());
    }
}

#[test]
fn strict_verification_checks_sources_before_reusing_cached_proofs() {
    let fixture = Fixture::new("strict_policy");
    let lib = fixture.0.join("library");
    fs::write(lib.join("honest.ac"), "// axiom\ntheorem fine { true }").unwrap();
    fs::write(lib.join("assumed.ac"), "axiom assumed { true }").unwrap();
    fs::write(
        lib.join("consumer.ac"),
        "import assumed\ntheorem fine { true }",
    )
    .unwrap();
    assert!(fixture.run(&["--certs", "honest"]).status.success());
    assert!(fixture.check_strict("honest").status.success());
    let unsupported = fixture.run(&["--strict", "honest"]);
    assert!(!unsupported.status.success());
    assert!(
        text(&unsupported).contains("unexpected argument '--strict'"),
        "{}",
        text(&unsupported)
    );
    assert!(fixture.run(&["--cache", "consumer"]).status.success());
    for module in ["assumed", "consumer"] {
        let result = fixture.check_strict(module);
        assert!(!result.status.success(), "{}", text(&result));
        assert!(
            text(&result).contains("axiom keyword is not allowed"),
            "{}",
            text(&result)
        );
    }
}

#[test]
fn a_targeted_rebuild_preserves_the_rest_of_a_full_inventory() {
    let fixture = Fixture::new("full_then_selected");
    let lib = fixture.0.join("library");
    fs::write(lib.join("broken.ac"), "theorem fine { true }").unwrap();
    let root = lib.join(".venticorn-cache/certificates");
    let build = fixture.run(&["--certs"]);
    assert!(build.status.success(), "{}", text(&build));
    let original = fs::read(root.join("broken.jsonl")).unwrap();
    fs::write(lib.join("main.ac"), "theorem changed { true }").unwrap();
    let result = fixture.run(&["--certs", "main"]);
    assert!(result.status.success(), "{}", text(&result));
    let inventory = venticorn::manifest::Manifest::load(&root).unwrap();
    for name in ["broken", "main"] {
        assert!(inventory.matches_entry(
            name,
            blake3::hash(&fs::read(lib.join(format!("{name}.ac"))).unwrap())
        ));
    }
    assert_eq!(original, fs::read(root.join("broken.jsonl")).unwrap());
    assert!(fixture.run(&["--reverify", "broken"]).status.success());
}

#[test]
fn a_complete_build_retires_deleted_modules_from_the_inventory() {
    let fixture = Fixture::new("retire_deleted");
    let lib = fixture.0.join("library");
    fs::write(lib.join("broken.ac"), "theorem fine { true }").unwrap();
    let root = lib.join(".venticorn-cache/certificates");
    let inventory = || venticorn::manifest::Manifest::load(&root).unwrap();
    assert!(fixture.run(&["--certs"]).status.success());
    assert!(inventory().contains("broken"));
    fs::remove_file(lib.join("broken.ac")).unwrap();
    assert!(fixture.run(&["--certs", "main"]).status.success());
    assert!(inventory().contains("broken"));
    assert!(fixture.run(&["--certs"]).status.success());
    assert!(!inventory().contains("broken"));
    assert!(inventory().contains("main"));
}

#[test]
fn strict_verification_accepts_generated_inductive_rules() {
    let fixture = Fixture::new("strict_inductive");
    fs::write(
        fixture.0.join("library/natural.ac"),
        "inductive Nat {\n    zero\n    suc(Nat)\n}\ntheorem reflexive(x: Nat) { x = x }",
    )
    .unwrap();
    assert!(fixture.run(&["--certs", "natural"]).status.success());
    let result = fixture.check_strict("natural");
    assert!(result.status.success(), "{}", text(&result));
}

#[test]
fn strict_verification_covers_type_and_value_declarations() {
    let fixture = Fixture::new("strict_declarations");
    for declaration in [
        "type Item: axiom",
        "let enabled: Bool = axiom",
        "attributes Bool {\n    let extra: Bool = axiom\n}",
    ] {
        fs::write(fixture.0.join("library/decl.ac"), declaration).unwrap();
        let result = fixture.check_strict("decl");
        assert!(!result.status.success());
        assert!(
            text(&result).contains("axiom keyword is not allowed"),
            "{}",
            text(&result)
        );
    }
}

#[test]
fn retired_clean_command_leaves_source_unchanged() {
    let f = Fixture::new("no_clean");
    let source = f.0.join("library/main.ac");
    let before = fs::read(&source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .current_dir(&f.0)
        .args(["clean", "main"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert_eq!(fs::read(source).unwrap(), before);
}

#[test]
fn reprove_checks_fresh_evidence_without_touching_saved_proofs() {
    let f = Fixture::new("reprove");
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&f.0)
            .env("VENTICORN_LIBRARY", f.0.join("library"))
            .args(["verify", "--force-search"])
            .args(args)
            .output()
            .unwrap()
    };
    let cache = f.0.join("library/.venticorn-cache");
    let out = run(&["main"]);
    assert!(out.status.success(), "{}", text(&out));
    assert!(text(&out).contains("1 searches performed"));
    assert!(!cache.exists());
    let saved = cache.join("certificates/main.jsonl");
    fs::create_dir_all(saved.parent().unwrap()).unwrap();
    fs::write(&saved, "invalid proof").unwrap();
    let one = run(&["main", "--line", "2"]);
    assert!(one.status.success(), "{}", text(&one));
    assert!(text(&one).contains("1/1 OK"));
    assert!(!run(&["broken"]).status.success());
    assert!(!run(&["--line", "2"]).status.success());
    assert_eq!(fs::read_to_string(saved).unwrap(), "invalid proof");
}

#[test]
fn select_and_replay_all_laws_at_the_same_declaration() {
    let fx = Fixture::new("many_laws");
    let lib = fx.0.join("library");
    fs::write(lib.join("main.ac"), "inductive Unit {\n only\n}\ntypeclass T: Marked {\n flag: Bool\n enabled { T.flag }\n reflexive(x:T) { x = x }\n}\ninstance Unit: Marked {\n let flag: Bool = true\n}").unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fx.0)
            .env("VENTICORN_LIBRARY", &lib)
            .args(args)
            .output()
            .unwrap()
    };
    let select = || run(&["select", "main", "9"]);
    for i in ["1", "2"] {
        let one = run(&["verify", "--force-search", "main:9", "--goal", i]);
        assert!(
            one.status.success() && text(&one).contains("1/1 OK"),
            "{}",
            text(&one)
        );
    }
    for target in ["main:8-10", "main", "main:9"] {
        let bad = run(&[
            "verify",
            "--force-search",
            target,
            "--goal",
            if target == "main:9" { "3" } else { "1" },
        ]);
        assert!(!bad.status.success(), "{}", text(&bad));
    }
    assert_eq!(text(&select()).matches("No checked proof").count(), 2);
    let saved = fx.run(&["--certs", "main"]);
    assert!(saved.status.success(), "{}", text(&saved));
    let second = run(&["select", "main:9", "--goal", "2"]);
    assert!(
        second.status.success()
            && text(&second).contains("Goal 2:")
            && !text(&second).contains("Goal 1:"),
        "{}",
        text(&second)
    );
    for bad in ["0", "3"] {
        assert!(!run(&["select", "main:9", "--goal", bad]).status.success());
    }
    let report = text(&select());
    assert!(
        report.contains("Goal 1:")
            && report.contains("Goal 2:")
            && !report.contains("No checked proof"),
        "{report}"
    );
    let verify = || run(&["--verify", "main", "--line", "9"]);
    let ok = verify();
    assert!(
        ok.status.success() && text(&ok).contains("2/2 OK"),
        "{}",
        text(&ok)
    );
    let file = lib.join(".venticorn-cache/certificates/main.jsonl");
    let data = fs::read_to_string(&file).unwrap();
    assert_eq!(data.lines().count(), 2);
    fs::write(file, format!("{}\n", data.lines().next().unwrap())).unwrap();
    assert_eq!(verify().status.code(), Some(1));
}

#[test]
fn supplied_certificate_cannot_fall_back_to_saved_evidence() {
    let fx = Fixture::new("override");
    let run = |cert: &str, level: &str| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fx.0)
            .env("RUST_LOG", level)
            .args([
                "reverify", "--lib", "library", "main", "--line", "2", "--cert", cert,
            ])
            .output()
            .unwrap()
    };
    let cert = r#"{"goal":"identity","proof":[]}"#;
    let valid = run(cert, "off");
    assert!(
        valid.status.success() && text(&valid).contains("0 searches performed"),
        "{valid:?}"
    );
    assert!(!fx
        .0
        .join("library/.venticorn-cache/certificates/main.jsonl")
        .exists());
    assert!(fx.run(&["--certs", "main"]).status.success());
    for invalid in [
        "{",
        r#"{"goal":"identity","proof":null}"#,
        r#"{"goal":"other","proof":[]}"#,
        r#"{"goal":"identity","proof":["??? a claim"]}"#,
    ] {
        assert!(!run(invalid, "off").status.success(), "{invalid}");
    }
    fs::write(
        fx.0.join("library/main.ac"),
        "import base\ntheorem identity { false }",
    )
    .unwrap();
    assert!(!text(&run(cert, "off")).contains("--cert"));
    let failed = run(cert, "debug");
    assert!(!failed.status.success());
    let report = text(&failed);
    assert!(
        report.contains("venticorn reverify 'main' --line 2 --cert") && report.contains(cert),
        "{report}"
    );
    let quoted = run(r#"{"goal":"identity","proof":["a'b"]}"#, "debug");
    assert!(text(&quoted).contains(r#"a'\''b"#), "{quoted:?}");
}

#[test]
fn newer_certificate_stores_are_neither_replayed_nor_replaced() {
    let fixture = Fixture::new("future_manifest");
    let root = fixture.0.join("library/.venticorn-cache/certificates");
    assert!(fixture.run(&["--certs", "main"]).status.success());
    let path = root.join("manifest.json");
    let proof = root.join("main.jsonl");
    let future = br#"{"index":[],"version":999}"#;
    fs::write(&path, future).unwrap();
    fs::write(&proof, "unknown proof format").unwrap();
    for mode in ["--certs", "--reverify"] {
        let result = fixture.run(&[mode, "main"]);
        assert!(!result.status.success());
        assert!(
            text(&result).contains("update Venticorn"),
            "{}",
            text(&result)
        );
        assert_eq!(fs::read(&path).unwrap(), future);
        assert_eq!(fs::read_to_string(&proof).unwrap(), "unknown proof format");
        assert!(!root.join(".partial").exists());
    }
}

fn replay_witness(name: &str, source: &str, goals: usize) {
    let fixture = Fixture::new(name);
    fs::write(fixture.0.join("library/main.ac"), source).unwrap();
    for mode in ["--certs", "--reverify"] {
        let output = fixture.run(&[mode, "main"]);
        let report = text(&output);
        assert!(
            output.status.success() && report.contains(&format!("{goals}/{goals} OK")),
            "{report}"
        );
        if mode == "--reverify" {
            assert!(report.contains("0 searches performed"), "{report}");
        }
    }
}

#[test]
fn replay_function_witness_and_its_use() {
    replay_witness(
        "function_satisfy",
        r#"
        let identity(x: Bool) -> r: Bool satisfy { r = x }
        theorem identity_true { identity(true) = true }
    "#,
        2,
    );
}

#[test]
fn replay_generic_function_witness_after_specialization() {
    replay_witness(
        "generic_function",
        r#"
        let identity[T](x: T) -> r: T satisfy { r = x }
        theorem identity_true { identity[Bool](true) = true }
        theorem twice { identity[Bool](identity[Bool](false)) = false }
    "#,
        3,
    );
}

#[test]
fn replay_distinct_witnesses_with_a_shared_class_bound() {
    replay_witness(
        "shared_constraint",
        r#"
        typeclass Z: Zero {
            0: Z
        }
        let first[Z: Zero]: Z satisfy { first = Z.0 }
        let second[Z: Zero]: Z satisfy { second = Z.0 }
        theorem agree[Z: Zero] { first[Z] = second[Z] }
    "#,
        3,
    );
}

#[test]
fn replay_inherited_predicate_without_assuming_proof_length() {
    replay_witness(
        "inherited_predicate",
        r#"
        typeclass F: Foo {
            foo: F -> Bool
        }
        typeclass B: Bar extends Foo {
            bar: B -> Bool
        }
        axiom holds[F: Foo](x: F) { x.foo }
        theorem goal[B: Bar](x: B) { x.foo }
    "#,
        1,
    );
}

impl Fixture {
    fn cli(&self, args: &[&str]) -> Output {
        if let Some(("verify --force-search", rest)) =
            args.split_first().map(|(head, tail)| (*head, tail))
        {
            return self.cli(&[&["verify", "--force-search"][..], rest].concat());
        }
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&self.0)
            .env("VENTICORN_LIBRARY", self.0.join("library"))
            .args(args)
            .output()
            .unwrap()
    }
}
#[test]
fn reprove_can_stop_after_the_first_search_warning() {
    let f = Fixture::new("fail_fast");
    fs::write(
        f.0.join("library/pair.ac"),
        "let p: Bool = axiom\ntheorem first { p }\ntheorem second { true }",
    )
    .unwrap();
    let stop = f.cli(&["verify", "--force-search", "pair", "--fail-fast"]);
    let all = f.cli(&["verify", "--force-search", "pair"]);
    assert!(
        text(&stop).contains("could not be reproved"),
        "{}",
        text(&stop)
    );
    for (out, count) in [(&stop, 1), (&all, 2)] {
        assert!(!out.status.success());
        assert!(
            text(out).contains(&format!("{count} searches performed")),
            "{}",
            text(out)
        );
    }
    assert!(!f.0.join("library/.venticorn-cache").exists());
}

#[test]
fn stop_on_warning_applies_within_a_theorem_body() {
    let f = Fixture::new("stop_before_sibling");
    fs::write(
        f.0.join("library/many.ac"),
        "let p: Bool = axiom\ntheorem many { true } by {\n    p\n    true\n}\ntheorem later { true }",
    )
    .unwrap();
    let out = f.cli(&["verify", "--force-search", "--fail-fast", "many"]);
    assert!(!out.status.success());
    assert!(
        text(&out).contains("1 searches performed"),
        "{}",
        text(&out)
    );
}

#[test]
fn search_timeout_must_be_a_positive_finite_number() {
    let f = Fixture::new("timeout");
    for mode in ["verify", "verify --force-search"] {
        let ok = f.cli(&[mode, "main", "--timeout", "2.5"]);
        assert!(ok.status.success(), "{}", text(&ok));
        for arg in ["0", "-2", "inf", "NaN"] {
            let out = f.cli(&[mode, "main", "--timeout", arg]);
            assert!(!out.status.success(), "{}", text(&out));
        }
    }
    assert!(!f
        .run(&["main", "--reverify", "--timeout", "1"])
        .status
        .success());
}

#[test]
fn line_forms_select_the_same_goal_and_reject_duplicates() {
    let f = Fixture::new("source_line_forms");
    assert!(f.run(&["--certs", "main"]).status.success());
    for op in ["verify", "verify --force-search", "select", "reverify"] {
        for args in [
            &[op, "main:2"][..],
            &[op, "main", "2"],
            &[op, "main", "--line", "2"],
        ] {
            let out = f.cli(args);
            assert!(out.status.success(), "{args:?}: {}", text(&out));
        }
        assert!(!f.cli(&[op, "main:2", "2"]).status.success());
        assert!(!f.cli(&[op, "main:2", "--line", "2"]).status.success());
    }
    assert!(f.run(&["main:2"]).status.success());
    assert!(f.cli(&["main", "2"]).status.success());
}

#[test]
fn reprove_saves_checked_modules_only_on_request() {
    let f = Fixture::new("save_fresh");
    let saved = f.0.join("library/.venticorn-cache/certificates/main.jsonl");
    assert!(!f
        .cli(&["verify", "--force-search", "main:2", "--save-results"])
        .status
        .success());
    assert!(!saved.exists());
    let out = f.cli(&["verify", "--force-search", "main", "--save-results"]);
    assert!(
        out.status.success() && text(&out).contains("1 searches performed"),
        "{}",
        text(&out)
    );
    assert!(saved.exists());
    assert!(f.cli(&["reverify", "main"]).status.success());
}

#[test]
fn replay_profile_never_falls_back_to_search() {
    let f = Fixture::new("strict_profiler");
    let profile = || {
        Command::new(env!("CARGO_BIN_EXE_profile_check"))
            .current_dir(&f.0)
            .env("VENTICORN_LIBRARY", f.0.join("library"))
            .arg("main")
            .output()
            .unwrap()
    };
    assert!(!profile().status.success());
    assert!(f.run(&["--certs", "main"]).status.success());
    let out = profile();
    assert!(
        out.status.success() && text(&out).contains("1 cached certificates"),
        "{}",
        text(&out)
    );
}

#[test]
fn ranges_include_both_boundaries_and_exclude_other_claims() {
    let f = Fixture::new("inclusive_lines");
    let module = f.0.join("library/ranged.ac");
    fs::write(&module,"theorem first { true }\ntheorem second { true }\ntheorem third { true }\ntheorem fourth { true }").unwrap();
    assert!(f
        .cli(&["verify", "--force-search", "ranged", "--save-results"])
        .status
        .success());
    for mode in ["verify", "verify --force-search", "reverify"] {
        let out = f.cli(&[mode, "ranged:2-3"]);
        assert!(
            out.status.success() && text(&out).contains("2/2 OK"),
            "{mode}: {}",
            text(&out)
        );
        for bad in ["ranged:0-2", "ranged:3-2", "ranged:7-8", "ranged:2-"] {
            assert!(!f.cli(&[mode, bad]).status.success(), "{mode} {bad}");
        }
    }
    assert!(!f.cli(&["select", "ranged:2-3"]).status.success());
    assert!(!f
        .cli(&["verify", "--force-search", "ranged:2-3", "--save-results"])
        .status
        .success());
}

#[test]
fn writing_one_reproved_module_keeps_its_neighbors_in_the_manifest() {
    let f = Fixture::new("inventory_reprove");
    let dir = f.0.join("library");
    fs::write(dir.join("other.ac"), "theorem outside { true }").unwrap();
    let store = dir.join(".venticorn-cache/certificates");
    let other = store.join("other.jsonl");
    assert!(f
        .cli(&["verify", "--force-search", "other", "--save-results"])
        .status
        .success());
    let before = fs::read(&other).unwrap();
    assert!(f
        .cli(&["verify", "--force-search", "main", "--save-results"])
        .status
        .success());
    let manifest = venticorn::manifest::Manifest::load(&store).unwrap();
    assert_eq!(fs::read(other).unwrap(), before);
    for name in ["other", "main"] {
        let bytes = fs::read(dir.join(format!("{name}.ac"))).unwrap();
        assert!(manifest.matches_entry(name, blake3::hash(&bytes)));
        assert!(f.cli(&["reverify", name]).status.success());
    }
}

#[test]
fn rebuilding_never_reuses_a_prior_proof_even_when_it_is_valid() {
    let f = Fixture::new("rebuild_independent");
    let saved = f.0.join("library/.venticorn-cache/certificates/main.jsonl");
    assert!(f.run(&["--certs", "main"]).status.success());
    for corrupt in [false, true] {
        if corrupt {
            fs::write(&saved, "malformed proof").unwrap();
        }
        let out = f.cli(&["verify", "--force-search", "main", "--save-results"]);
        assert!(
            out.status.success() && text(&out).contains("1 searches performed"),
            "{}",
            text(&out)
        );
        assert!(f.cli(&["reverify", "main"]).status.success());
    }
    let before = fs::read(&saved).unwrap();
    fs::write(f.0.join("library/main.ac"), "theorem impossible { false }").unwrap();
    assert!(!f
        .cli(&["verify", "--force-search", "main", "--save-results"])
        .status
        .success());
    assert_eq!(fs::read(&saved).unwrap(), before);
}

#[test]
fn list_discovers_names_without_loading_proofs() {
    let fixture = Fixture::new("list");
    let dir = fixture.0.join("library/problems");
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("exercise.ac"), "theorem unfinished {").unwrap();
    fs::write(dir.join("default.ac"), "").unwrap();
    fs::write(dir.join("notes.txt"), "").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .current_dir(&fixture.0)
        .args(["--lib", "library", "list"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", text(&output));
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        "base\nbroken\nmain\nproblems\nproblems.exercise\n"
    );
}

#[test]
fn default_target_and_parent_replay_the_same_certificate() {
    let fixture = Fixture::new("canonical_entry");
    let root = fixture.0.join("library");
    fs::create_dir(root.join("folder")).unwrap();
    fs::write(root.join("folder/default.ac"), "theorem ok { true }").unwrap();
    let generated = fixture.run(&["--certs", "folder.default"]);
    assert!(generated.status.success(), "{}", text(&generated));
    let cache = root.join(".venticorn-cache/certificates");
    assert!(cache.join("folder.jsonl").is_file());
    assert!(!cache.join("folder/default.jsonl").exists());
    for target in ["folder", "folder.default"] {
        let out = fixture.run(&["--verify", target]);
        assert!(
            out.status.success() && text(&out).contains("0 searches performed"),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn verification_probe_stops_early_and_leaves_the_cache_alone() {
    let f = Fixture::new("verification_probe");
    fs::write(
        f.0.join("library/pair.ac"),
        "let p: Bool = axiom\ntheorem first { p }\ntheorem second { true }",
    )
    .unwrap();
    for (fast, count) in [(true, 1), (false, 2)] {
        let mut args = vec!["verify", "pair", "--ignore-hash", "--read-only"];
        if fast {
            args.push("--fail-fast");
        }
        let out = f.cli(&args);
        assert!(!out.status.success());
        assert!(
            text(&out).contains(&format!("{count} searches performed")),
            "{}",
            text(&out)
        );
        assert!(!f.0.join("library/.venticorn-cache").exists());
    }
}

#[test]
fn verbose_search_is_limited_to_a_single_line() {
    let f = Fixture::new("trace_one_line");
    fs::write(f.0.join("library/main.ac"),"type Item: axiom\nlet p: Item -> Bool = axiom\naxiom every(x: Item) { p(x) }\ntheorem goal(a: Item) { p(a) }").unwrap();
    for mode in ["verify", "verify --force-search"] {
        for target in ["main", "main:3-4"] {
            let out = f.cli(&[mode, target, "--verbose"]);
            assert!(
                !out.status.success() && text(&out).contains("--verbose"),
                "{}",
                text(&out)
            );
        }
        let out = f.cli(&[mode, "main:4", "--verbose"]);
        assert!(
            out.status.success()
                && text(&out).contains("Clause 0,")
                && text(&out).contains("final contradiction, shallow")
                && text(&out).contains("  using "),
            "{}",
            text(&out)
        );
        let quiet = f.cli(&[mode, "main:4"]);
        assert!(
            quiet.status.success() && !text(&quiet).contains("Clause 0,"),
            "{}",
            text(&quiet)
        );
    }
}

#[test]
fn activation_limits_are_positive_and_search_only() {
    let f = Fixture::new("activation_limit");
    for mode in ["verify", "verify --force-search"] {
        let ok = f.cli(&[mode, "main", "--activations", "2000"]);
        assert!(ok.status.success(), "{}", text(&ok));
        for count in ["0", "-1", "2147483648"] {
            assert!(!f
                .cli(&[mode, "main", "--activations", count])
                .status
                .success());
        }
    }
    assert!(!f
        .run(&["--reverify", "main", "--activations", "1"])
        .status
        .success());
}

#[test]
fn retired_cache_switches_are_rejected_by_the_cli() {
    let f = Fixture::new("retired_cache_flags");
    for (cmd, flag) in [
        ("verify", "--no-cache-skip"),
        ("verify", "--no-write-cache"),
        ("verify", "--write-cache"),
    ] {
        let out = f.cli(&[cmd, "main", flag]);
        assert_eq!(out.status.code(), Some(2), "{flag}");
        assert!(text(&out).contains(flag));
    }
}

#[test]
fn citations_include_nested_proofs_and_suppress_partial_output() {
    let f = Fixture::new("citations");
    let dir = f.0.join("library");
    fs::write(dir.join("base.ac"), "theorem helper { true }\n").unwrap();
    fs::write(dir.join("main.ac"),"from base import helper\n\ntheorem cited {\n helper\n}\n\ntheorem outer { true } by {\n helper\n}\n").unwrap();
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&f.0)
            .env("VENTICORN_LIBRARY", &dir)
            .arg("citations")
            .output()
            .unwrap()
    };
    let out = run();
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        "main.ac:3: theorem cited { helper }\nmain.ac:8: helper\n"
    );
    fs::write(dir.join("broken.ac"), "theorem invalid { unknown }\n").unwrap();
    let out = run();
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    assert!(!dir.join(".venticorn-cache").exists());
}

#[test]
fn fresh_search_uses_the_same_stable_target_order_as_verification() {
    let f = Fixture::new("stable_order");
    fs::write(f.0.join("library/broken.ac"), "theorem ok { true }").unwrap();
    let out = f.cli(&["verify", "--force-search"]);
    assert!(
        out.status.success() && text(&out).contains("verifying modules: base, broken, main"),
        "{}",
        text(&out)
    );
    assert_eq!(
        f.cli(&["verify", "--force-search", "--reverse"])
            .status
            .code(),
        Some(2)
    );
}

#[test]
fn reprove_a_selected_goal_inside_a_nested_match() {
    let f = Fixture::new("nested_match");
    let code = r#"
inductive Nat {
    zero
    suc(Nat)
}

inductive Int {
    from_nat(Nat)
    neg_suc(Nat)
}

define neg_nat(n: Nat) -> Int {
    match n {
        Nat.zero {
            Int.from_nat(Nat.zero)
        }
        Nat.suc(k) {
            Int.neg_suc(k)
        }
    }
}

define neg(a: Int) -> Int {
    match a {
        Int.from_nat(n) {
            neg_nat(n)
        }
        Int.neg_suc(n) {
            Int.from_nat(Nat.suc(n))
        }
    }
}

theorem fix_neg(a: Int) {
    neg(a) = a implies a = Int.from_nat(Nat.zero)
} by {
    if neg(a) = a {
        match a {
            Int.from_nat(n) {
                n = Nat.zero
                a = Int.from_nat(Nat.zero)
            }
            Int.neg_suc(n) {
            }
        }
    }
}
"#;
    fs::write(f.0.join("library/nested.ac"), code).unwrap();
    let line = code
        .lines()
        .position(|line| line.trim() == "n = Nat.zero")
        .unwrap()
        + 1;
    let out = f.cli(&["verify", "--force-search", &format!("nested:{line}")]);
    assert!(
        out.status.success() && text(&out).contains("1/1 OK"),
        "{}",
        text(&out)
    );
}

#[test]
fn an_image_witness_replays_on_its_own_line() {
    let fixture = Fixture::new("an_image_witness_replays_on_its_own_line");
    let source = r#"
inductive Index {
    zero
    next(Index)
}
define in_image(f: (Index, Index) -> Bool, value: Bool) -> Bool {
    exists(i: Index, j: Index) { f(i, j) = value }
}
theorem goal(f: (Index, Index) -> Bool) {
    in_image(f, f(Index.zero, Index.zero))
} by {
    in_image(f, f(Index.zero, Index.zero))
}
"#;
    fs::write(fixture.0.join("library/main.ac"), source).unwrap();
    let line = source
        .lines()
        .enumerate()
        .filter(|(_, s)| s.trim() == "in_image(f, f(Index.zero, Index.zero))")
        .last()
        .unwrap()
        .0
        + 1;
    let result = fixture.run(&["--no-cache", "--certs", &format!("main:{line}")]);
    let out = text(&result);
    assert!(
        result.status.success() && out.contains("1/1 OK") && out.contains("1 certificates created"),
        "{out}"
    );
}

#[test]
fn a_local_predicate_retains_captures_when_its_existential_is_simplified() {
    let fixture =
        Fixture::new("a_local_predicate_retains_captures_when_its_existential_is_simplified");
    let source = r#"
inductive Nat {
    zero
    suc(Nat)
}

structure Container {
    member: Nat -> Bool
}

let gte: (Nat, Nat) -> Bool = axiom

axiom nat_zero_lower_bound(k: Nat) {
    gte(k, Nat.zero)
}

define set_lower_bound(c: Container, n: Nat) -> Bool {
    forall(k: Nat) {
        c.member(k) implies gte(k, n)
    }
}

theorem goal(s: Nat -> Container, h: Bool) {
    h implies exists(big_n: Nat) {
        set_lower_bound(s(big_n), Nat.zero)
    }
} by {
    define p(n: Nat) -> Bool {
        h implies exists(big_n: Nat) {
            set_lower_bound(s(big_n), n)
        }
    }

    forall(big_n: Nat) {
        forall(k: Nat) {
            if s(big_n).member(k) {
                nat_zero_lower_bound(k)
            }
        }
        set_lower_bound(s(big_n), Nat.zero)
    }
    p(Nat.zero)
}
"#;
    fs::write(fixture.0.join("library/main.ac"), source).unwrap();
    let line = source
        .lines()
        .enumerate()
        .filter(|(_, s)| s.trim() == "p(Nat.zero)")
        .last()
        .unwrap()
        .0
        + 1;
    let result = fixture.run(&["--no-cache", "--certs", &format!("main:{line}")]);
    let out = text(&result);
    assert!(
        result.status.success() && out.contains("1/1 OK") && out.contains("1 certificates created"),
        "{out}"
    );
}

#[test]
fn export_only_the_selected_module_and_write_a_stable_index() {
    let fixture = Fixture::new("export");
    fs::write(fixture.0.join("library/main.ac"),"import base\n/// A reflexive equality.\ntheorem identical(a: base.Item) { a = a } by {\n    a = a\n}\n").unwrap();
    let run = |name: &str| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .env("VENTICORN_LIBRARY", fixture.0.join("library"))
            .args(["export", "--module", name, "--pretty"])
            .output()
            .unwrap()
    };
    let out = run("main");
    assert!(out.status.success(), "{}", text(&out));
    let dir = fixture.0.join("export");
    let index = fs::read(dir.join("index.json")).unwrap();
    let summary: serde_json::Value = serde_json::from_slice(&index).unwrap();
    assert_eq!(summary["total_theorems"], 1);
    assert!(!dir.join("base.jsonl").exists());
    let rows = fs::read_to_string(dir.join("main.jsonl")).unwrap();
    let (header, declaration) = rows.split_once('\n').unwrap();
    let module: serde_json::Value = serde_json::from_str(header).unwrap();
    assert_eq!(
        module,
        serde_json::json!({"kind":"module","name":"main","imports":["base"]})
    );
    let thm: serde_json::Value = serde_json::from_str(declaration).unwrap();
    assert_eq!(thm["line"], 3);
    assert_eq!(thm["qualified_name"], "main.identical");
    assert_eq!(thm["params"][0]["name"], "a");
    assert_eq!(thm["doc_comments"][0], "A reflexive equality.");
    assert_eq!(thm["source_proof"], "a = a");
    assert_eq!(
        thm["source_block"],
        "/// A reflexive equality.\ntheorem identical(a: base.Item) { a = a } by {\n    a = a\n}"
    );
    assert!(thm["proof"].is_null());
    assert!(thm.get("elaborated_proof").is_none());
    assert!(!run("absent").status.success());
    assert_eq!(fs::read(dir.join("index.json")).unwrap(), index);
    assert!(run("main").status.success());
    assert_eq!(fs::read_to_string(dir.join("main.jsonl")).unwrap(), rows);
}

#[test]
fn export_metadata_can_be_selected_independently() {
    let fixture = Fixture::new("metadata");
    fs::write(
        fixture.0.join("library/main.ac"),
        "import base\ntheorem identical(a: base.Item) { a = a } by {\n    a = a\n}\n",
    )
    .unwrap();
    let run = |flag: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&fixture.0)
            .env("VENTICORN_LIBRARY", fixture.0.join("library"))
            .args(["export", "--module", "main", flag])
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", text(&output));
        exported_theorem(&fixture)
    };
    let types = run("--type-annotations");
    assert_eq!(types["statement_annotations"][0]["name"], "a");
    assert!(types.get("proof_dependencies").is_none());
    assert!(types.get("elaborated_proof").is_none());
    let full = run("--full");
    assert_eq!(
        full["statement_annotations"],
        types["statement_annotations"]
    );
    assert!(full["proof_dependencies"].is_array());
    assert!(!full["elaborated_proof"].as_array().unwrap().is_empty());
    let proofs = run("--proof-deps");
    assert!(proofs.get("statement_annotations").is_none());
    assert_eq!(proofs["proof_dependencies"], full["proof_dependencies"]);
    assert_eq!(
        run("--elaborated")["elaborated_proof"],
        full["elaborated_proof"]
    );
}

#[test]
fn exported_proof_references_exclude_locals_and_keep_imports() {
    let fixture = Fixture::new("references");
    fs::write(
        fixture.0.join("library/main.ac"),
        "import base
theorem same(a: base.Item) { a = a } by {
    let inner: Bool = base.item = a
    inner = (base.item = a)
    a = a
}
",
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .current_dir(&fixture.0)
        .env("VENTICORN_LIBRARY", fixture.0.join("library"))
        .args(["export", "--module", "main", "--full"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", text(&out));
    let declarations = fs::read_to_string(fixture.0.join("export/main.jsonl")).unwrap();
    for line in declarations.lines() {
        let item: serde_json::Value = serde_json::from_str(line).unwrap();
        assert_ne!(item["name"], "inner");
        assert_ne!(item["full_name"], "main.inner");
    }
    let row = exported_theorem(&fixture);
    assert_eq!(row["proof_dependencies"], serde_json::json!(["base.item"]));
    let ids = row["proof_annotations"].as_array().unwrap();
    assert!(ids
        .iter()
        .any(|i| i["name"] == "a" && i["kind"] == "parameter"));
    assert!(ids
        .iter()
        .any(|i| i["name"] == "inner" && i["kind"] == "variable"));
    assert!(ids
        .iter()
        .any(|i| i["full_name"] == "base.item" && i["kind"] == "constant"));
}

fn exported_theorem(fixture: &Fixture) -> serde_json::Value {
    fs::read_to_string(fixture.0.join("export/main.jsonl"))
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
        .find(|row| row["kind"] == "theorem")
        .unwrap()
}

#[test]
fn export_includes_the_selected_numeral_type() {
    let fixture = Fixture::new("numerals_export");
    fs::write(
        fixture.0.join("library/main.ac"),
        "type Count: axiom\nnumerals Count\n",
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .current_dir(&fixture.0)
        .env("VENTICORN_LIBRARY", fixture.0.join("library"))
        .args(["export", "--module", "main"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", text(&out));
    let file = fs::read_to_string(fixture.0.join("export/main.jsonl")).unwrap();
    let first: serde_json::Value = serde_json::from_str(file.lines().next().unwrap()).unwrap();
    assert_eq!(first["numerals"], "Count");
    assert_eq!(first["imports"], serde_json::json!([]));
}

#[test]
fn export_keeps_the_owner_of_a_citation_after_expansion() {
    let fixture = Fixture::new("citation_export");
    fs::write(
        fixture.0.join("library/base.ac"),
        "theorem refl(x: Bool) { x = x }",
    )
    .unwrap();
    fs::write(
        fixture.0.join("library/main.ac"),
        "import base\ntheorem checked(a: Bool) { a = a } by {\n    base.refl(a)\n}\n",
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .current_dir(&fixture.0)
        .env("VENTICORN_LIBRARY", fixture.0.join("library"))
        .args(["export", "--module", "main", "--proof-deps"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(
        exported_theorem(&fixture)["proof_dependencies"],
        serde_json::json!(["base.refl"])
    );
}

#[test]
fn export_attribute_blocks_own_their_nested_definitions() {
    let fixture = Fixture::new("attributes-export");
    let block = "attributes Item {\n    let extra: Bool = axiom\n}";
    fs::write(
        fixture.0.join("library/main.ac"),
        format!("type Item: axiom\n{block}\n"),
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .current_dir(&fixture.0)
        .env("VENTICORN_LIBRARY", fixture.0.join("library"))
        .args(["export", "--module", "main"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", text(&out));
    let rows: Vec<serde_json::Value> = fs::read_to_string(fixture.0.join("export/main.jsonl"))
        .unwrap()
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    assert_eq!(rows[2]["kind"], "attributes");
    assert_eq!(rows[2]["type_name"], "Item");
    assert_eq!(rows[2]["source_block"], block);
    assert_eq!(rows[3]["name"], "Item.extra");
    assert!(rows[3].get("source_block").is_none());
}

#[test]
fn print_the_found_proof_for_one_line() {
    let f = Fixture::new("found-proof");
    fs::write(f.0.join("library/main.ac"),"type Item: axiom\nlet p: Item -> Bool = axiom\naxiom every(x: Item) { p(x) }\ntheorem goal(a: Item) { p(a) }").unwrap();
    let out = f.cli(&["verify", "--force-search", "main:4", "--print-proof"]);
    assert!(
        out.status.success() && text(&out).contains("Proof uses "),
        "{}",
        text(&out)
    );
    let only = f.cli(&["verify", "--force-search", "main", "--print-proof"]);
    assert!(
        only.status.success() && text(&only).contains("Proof uses "),
        "{}",
        text(&only)
    );
    fs::write(
        f.0.join("library/main.ac"),
        "theorem one(a: Bool) { a = a }\ntheorem two(b: Bool) { b = b }\n",
    )
    .unwrap();
    let many = f.cli(&["verify", "--force-search", "main", "--print-proof"]);
    assert!(
        !many.status.success() && text(&many).contains("exactly one goal"),
        "{}",
        text(&many)
    );
    let range = f.cli(&["verify", "--force-search", "main:2-4", "--print-proof"]);
    assert!(!range.status.success() && text(&range).contains("--print-proof"));
}

#[test]
fn relative_line_targets_share_the_named_module_certificate_store() {
    let fixture = Fixture::new("relative_nested_line");
    let lib = fixture.0.join("library");
    fs::create_dir(lib.join("foo")).unwrap();
    fs::write(lib.join("foo/bar.ac"), "theorem nested { true }\n").unwrap();
    let file = "./library/foo/../foo/bar.ac";
    for args in [
        vec!["--certs", file],
        vec![file, "--line", "1"],
        vec!["foo.bar", "--line", "1"],
    ] {
        let output = fixture.run(&args);
        assert!(output.status.success(), "{args:?} {}", text(&output));
    }
    let root = lib.join(".venticorn-cache/certificates");
    let (module, set) =
        venticorn::certificate::CertificateSet::load_relative(&root, &root.join("foo/bar.jsonl"))
            .unwrap();
    assert_eq!(module, venticorn::module::ModuleRef::Name("foo.bar".into()));
    assert_eq!(set.certs.len(), 1);
}

#[test]
fn shallow_mode_stops_before_a_deep_chain_even_with_a_large_budget() {
    let f = Fixture::new("shallow_only");
    fs::write(f.0.join("library/main.ac"),"type Item: axiom\nlet t: Item = axiom\nlet p: Item -> Bool = axiom\nlet f: Item -> Item = axiom\naxiom step(x: Item) { p(x) implies p(f(x)) }\naxiom start { p(t) }\ntheorem goal { p(f(f(f(f(f(t)))))) }\n").unwrap();
    for mode in ["verify", "verify --force-search"] {
        let limited = f.cli(&[mode, "main:7", "--activations", "5000", "--shallow"]);
        assert!(
            !limited.status.success() && text(&limited).contains("shallow"),
            "{}",
            text(&limited)
        );
        let full = f.cli(&[mode, "main:7"]);
        assert!(full.status.success(), "{}", text(&full));
    }
    let rejected = f.run(&["--reverify", "main", "--shallow"]);
    assert!(!rejected.status.success() && text(&rejected).contains("--shallow"));
}

#[test]
fn lint_checks_the_selected_file_without_requiring_proofs() {
    let f = Fixture::new("lint_selection");
    let path = f.0.join("library/main.ac");
    fs::write(&path, "from base import Item, item\nlet t: Item = axiom\n").unwrap();
    for target in ["main", path.to_str().unwrap()] {
        let unused = f.cli(&["lint", target]);
        assert!(
            !unused.status.success() && text(&unused).contains("unused import 'item'"),
            "{}",
            text(&unused)
        );
    }
    fs::write(
        &path,
        "from base import Item, item\nlet t: Item = item\ntheorem unproved { false }\n",
    )
    .unwrap();
    let clean = f.cli(&["lint", "main"]);
    assert!(clean.status.success(), "{}", text(&clean));
    assert!(!f.cli(&["lint", "-"]).status.success());
}

#[test]
fn check_strict_rejects_axioms_even_under_a_warm_import() {
    let fixture = Fixture::new("reject_cached_axiom");
    assert!(fixture.run(&["--certs", "main"]).status.success());
    let result = fixture.check_strict("main");
    assert!(!result.status.success());
    assert!(
        text(&result).contains("axiom keyword is not allowed"),
        "{}",
        text(&result)
    );
    fs::write(
        fixture.0.join("library/clean.ac"),
        "// axiom\ntheorem honest { true }",
    )
    .unwrap();
    assert!(fixture.run(&["--certs", "clean"]).status.success());
    let result = fixture.check_strict("clean");
    assert!(result.status.success(), "{}", text(&result));
}

#[test]
fn parallel_checks_match_serial_results_and_fail_closed() {
    let f = Fixture::new("parallel_replay");
    fs::write(f.0.join("library/broken.ac"), "theorem repaired { true }").unwrap();
    let seed = f.run(&["--certs"]);
    assert!(seed.status.success(), "{}", text(&seed));
    let check = |jobs: &str| {
        Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&f.0)
            .env("VENTICORN_LIBRARY", f.0.join("library"))
            .args(["check", "--jobs", jobs])
            .output()
            .unwrap()
    };
    for jobs in ["1", "2", "99"] {
        let out = check(jobs);
        let report = text(&out);
        assert!(
            out.status.success()
                && report.contains("2/2 OK")
                && report.contains("0 searches performed"),
            "{report}"
        );
    }
    assert!(!check("0").status.success());
    fs::write(f.0.join("library/broken.ac"), "theorem repaired { false }").unwrap();
    for jobs in ["1", "3"] {
        let out = check(jobs);
        assert!(
            !out.status.success() && text(&out).contains("broken.ac"),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn timing_output_is_opt_in_for_verification_and_check() {
    let f = Fixture::new("check_timing");
    let seed = f.run(&["main", "--certs", "--timing"]);
    assert!(
        seed.status.success() && text(&seed).contains("Timing (wall seconds)"),
        "{}",
        text(&seed)
    );
    for timed in [false, true] {
        let mut check = Command::new(env!("CARGO_BIN_EXE_venticorn"));
        check
            .current_dir(&f.0)
            .env("VENTICORN_LIBRARY", f.0.join("library"))
            .args(["check", "main"]);
        if timed {
            check.arg("--timing");
        }
        let out = check.output().unwrap();
        assert!(out.status.success(), "{}", text(&out));
        assert_eq!(text(&out).contains("Module main "), timed, "{}", text(&out));
        assert_eq!(
            text(&out).contains("certificates/second"),
            timed,
            "{}",
            text(&out)
        );
    }
}

#[test]
fn load_profile_elaborates_targets_without_requiring_proofs() {
    let f = Fixture::new("load_profile");
    let load = |name: &str| {
        Command::new(env!("CARGO_BIN_EXE_profile_load"))
            .current_dir(&f.0)
            .env("VENTICORN_LIBRARY", f.0.join("library"))
            .arg(name)
            .output()
            .unwrap()
    };
    let out = load("main");
    assert!(
        out.status.success() && text(&out).contains("Loaded "),
        "{}",
        text(&out)
    );
    assert!(load("broken").status.success());
    fs::write(f.0.join("library/broken.ac"), "theorem bad { unbound }").unwrap();
    assert!(!load("broken").status.success());
}

#[test]
fn proof_text_cannot_add_dependencies_to_a_selected_module() {
    let f = Fixture::new("proof_only_dependency");
    let lib = f.0.join("library");
    fs::write(lib.join("hidden.ac"), "axiom secret { false }").unwrap();
    fs::write(lib.join("main.ac"), "theorem target { false }").unwrap();
    let folder = lib.join(".venticorn-cache/certificates");
    fs::create_dir_all(&folder).unwrap();
    let file = folder.join("main.jsonl");
    let forged = r#"{"goal":"target","proof":["lib(hidden).secret"]}"#;
    fs::write(&file, forged).unwrap();
    let out = f.run(&["--reverify", "main"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        text(&out).contains("saved certificate failed to verify"),
        "{}",
        text(&out)
    );
    assert_eq!(fs::read_to_string(file).unwrap(), forged);
}

fn check_fresh_replay(name: &str, source: &str) {
    let fixture = Fixture::new(name);
    fs::write(fixture.0.join("library/main.ac"), source).unwrap();
    let seed = fixture.run(&["main", "--certs"]);
    assert!(seed.status.success(), "{}", text(&seed));
    let checked = fixture.run(&["main", "--reverify"]);
    let report = text(&checked);
    assert!(
        checked.status.success()
            && report.contains("0 searches performed")
            && report.contains("cached certificates"),
        "{report}"
    );
}

#[test]
fn identity_lambda_replays_with_equal_typeclass_parameters() {
    check_fresh_replay(
        "4281_0",
        r#"
typeclass T: TcB {
    op: T -> T -> T
}

define preserves_op[Y: TcB, Z: TcB](f: Y -> Z) -> Bool {
    forall(y1: Y, y2: Y) {
        f(Y.op(y1, y2)) = Z.op(f(y1), f(y2))
    }
}

theorem identity_lambda_preserves_op[Y: TcB] {
    preserves_op[Y, Y](function(y: Y) { y })
} by {
    forall(y1: Y, y2: Y) {
        function(y: Y) { y }(Y.op(y1, y2)) = Y.op(y1, y2)
        function(y: Y) { y }(y1) = y1
        function(y: Y) { y }(y2) = y2
    }
}
"#,
    );
}

#[test]
fn nested_existentials_replay_with_witnesses_in_scope() {
    check_fresh_replay(
        "nest",
        r#"
type Thing: axiom
let p: (Thing,Thing) -> Bool = axiom
axiom pair { exists(x: Thing) { exists(y: Thing) { p(x,y) } } }
theorem goal { exists(y: Thing) { exists(x: Thing) { p(x,y) } } }
"#,
    );
}

#[test]
fn nested_structure_projections_keep_non_alphabetical_type_arguments() {
    check_fresh_replay(
        "order",
        r#"
structure Kernel[Z, A] {
    forward: A -> Z
    backward: Z -> A
}
structure Wrapper[Z, A] {
    inner: Kernel[Z, A]
}
theorem preserve[Z, A](i: Kernel[Z,A]) {
    Wrapper.new(i).inner = i
}
theorem argument_order[Z,A](f: A -> Z, g: Z -> A) {
    Kernel.new(f,g).forward = f
}
"#,
    );
}

#[test]
fn satisfy_keeps_nested_structure_type_arguments_in_order() {
    check_fresh_replay(
        "4288_0",
        r#"
structure Inner[O, M] {
    a: M -> O
}

structure Outer[O, M] {
    first: Inner[O, M]
}

let make_outer[O, M](i: Inner[O, M]) -> result: Outer[O, M] satisfy {
    result = Outer.new(i)
}

theorem make_outer_first[O, M](i: Inner[O, M]) {
    make_outer(i).first = i
}
"#,
    );
}

#[test]
fn fresh_search_rejects_ambiguous_cache_options() {
    let f = Fixture::new("conflicting_search");
    for flag in [
        "--certs",
        "--reverify",
        "--cache",
        "--filtered",
        "--no-cache",
        "--read-only",
    ] {
        let out = f.cli(&["verify", "--force-search", flag, "main"]);
        assert_eq!(out.status.code(), Some(2), "{}", text(&out));
    }
    assert_eq!(
        f.cli(&["verify", "--save-results", "main"]).status.code(),
        Some(2)
    );
    assert_eq!(f.cli(&["reprove", "main"]).status.code(), Some(2));
}

#[test]
fn evaluation_searches_only_nonempty_proofs_and_cannot_use_saved_steps() {
    let f = Fixture::new("eval_inputs");
    let folder = f.0.join("library/.venticorn-cache/certificates");
    fs::create_dir_all(&folder).unwrap();
    let path = folder.join("main.jsonl");
    for (proof, summary) in [
        ("null", "0/0 solved"),
        ("[]", "0/0 solved"),
        (r#"["invalid proof"]"#, "1/1 solved"),
    ] {
        let data = format!(r#"{{"goal":"identity","proof":{proof}}}"#);
        fs::write(&path, &data).unwrap();
        let out = f.cli(&["eval", "main", "--timing", "--skip", "0"]);
        assert!(
            out.status.success() && text(&out).contains(summary),
            "{}",
            text(&out)
        );
        assert_eq!(fs::read_to_string(&path).unwrap(), data);
    }
    assert!(!f
        .cli(&["eval", "main", "--timeout", "NaN"])
        .status
        .success());
}

#[test]
fn evaluation_skip_stops_at_a_declaration_and_rejects_bad_modes() {
    let f = Fixture::new("eval_skip");
    assert!(f.run(&["--certs", "main"]).status.success());
    let both = f.cli(&["eval", "main"]);
    for n in [0, 1] {
        assert!(
            text(&both).contains(&format!("Evaluation skip {n}")),
            "{}",
            text(&both)
        );
    }
    let out = f.cli(&["eval", "main", "--skip", "01"]);
    assert!(
        out.status.success() && text(&out).contains("1 ineligible"),
        "{}",
        text(&out)
    );
    for bad in ["", "1,,2", "-1", "0,x"] {
        assert!(!f.cli(&["eval", "main", "--skip", bad]).status.success());
    }
}

#[test]
fn check_elaborates_pending_files_outside_the_verified_total() {
    let f = Fixture::new("check_pending");
    let root = f.0.join("library");
    fs::write(root.join("acorn.toml"), "").unwrap();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(root.join("src/ready.ac"), "theorem ready { true }").unwrap();
    fs::create_dir_all(root.join("pending/more")).unwrap();
    let path = root.join("pending/more/open.ac");
    fs::write(&path, "theorem missing { false }").unwrap();
    let seed = f.cli(&["verify", "--certs"]);
    assert!(seed.status.success(), "{}", text(&seed));
    let out = f.cli(&["check"]);
    assert!(
        out.status.success()
            && text(&out).contains("1/1 OK")
            && text(&out).contains("1 pending goals elaborated"),
        "{}",
        text(&out)
    );
    let report = text(&out);
    assert!(report.find("1/1 OK").unwrap() < report.find("pending goals elaborated").unwrap());
    let explicit = f.cli(&["check", path.to_str().unwrap()]);
    assert!(
        explicit.status.success() && text(&explicit).contains("1 pending goals elaborated"),
        "{}",
        text(&explicit)
    );
    let search = f.cli(&["verify", path.to_str().unwrap()]);
    assert_eq!(search.status.code(), Some(1), "{}", text(&search));
    assert!(
        text(&search).contains("1 searches performed")
            && !text(&search).contains("pending goals elaborated"),
        "{}",
        text(&search)
    );
    fs::write(&path, "theorem bad { unbound }").unwrap();
    assert_eq!(f.cli(&["check"]).status.code(), Some(1));
    assert!(f.cli(&["check", "ready"]).status.success());
}

#[test]
fn memory_profile_counts_loaded_imports_and_observes_load_errors() {
    let f = Fixture::new("memory_profile");
    let profile = |target: &str| {
        Command::new(env!("CARGO_BIN_EXE_profile_memory"))
            .current_dir(&f.0)
            .env("VENTICORN_LIBRARY", f.0.join("library"))
            .arg(target)
            .output()
            .unwrap()
    };
    let out = profile("main");
    assert!(
        out.status.success() && text(&out).contains("main  ") && text(&out).contains("base  "),
        "{}",
        text(&out)
    );
    assert!(!profile("missing").status.success());
}

#[test]
fn nested_static_attribute_keeps_its_declaring_type() {
    check_fresh_replay(
        "4302_0",
        r#"
inductive MyList[T] {
    nil
    cons(T, MyList[T])
}

structure Box[T] {
    items: MyList[T]
}

define box_from_list[T](items: MyList[T]) -> Box[T] {
    Box.new(items)
}

attributes Box[T] {
    let from_list: MyList[T] -> Box[T] = box_from_list
}

define nested_list[A](items: MyList[A]) -> MyList[Box[A]] {
    MyList.nil[Box[A]]
}

define nested_box[A](items: MyList[A]) -> Box[Box[A]] {
    Box.from_list[Box[A]](nested_list[A](items))
}

theorem nested_box_unfold[A](items: MyList[A]) {
    nested_box[A](items) = Box.from_list[Box[A]](nested_list[A](items))
}
"#,
    );
}

#[test]
fn instance_laws_and_projections_preserve_the_dependent_value_parameter() {
    check_fresh_replay(
        "4303_1",
        r#"
type Set[T]: axiom

typeclass T: Blah {
    marker: T -> Bool
}

structure Subspace[T: Blah, a: Set[T]] {
    value: T
}

theorem subspace_round_trip[T: Blah](a: Set[T], x: T) {
    Subspace[T, a].new(x).value = x
}

typeclass X: AlwaysTrue {
    ok: X -> Bool

    ok_true(x: X) {
        x.ok
    }
}

instance Subspace[T: Blah, a: Set[T]]: AlwaysTrue {
    define ok(self) -> Bool {
        true
    }
}

theorem subspace_ok[T: Blah](a: Set[T], x: Subspace[T, a]) {
    x.ok
}
"#,
    );
}

#[test]
fn a_parameterized_instance_cannot_assume_its_own_law() {
    let f = Fixture::new("invalid_scheme");
    fs::write(
        f.0.join("library/main.ac"),
        r#"
        type Set[T]: axiom
        structure Space[T, a: Set[T]] {
            value: T
        }
        typeclass X: Always {
            ok: X -> Bool
            law(x: X) { x.ok }
        }
        instance Space[T, a: Set[T]]: Always {
            define ok(self) -> Bool { false }
        }
    "#,
    )
    .unwrap();
    let out = f.run(&["main", "--certs"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        text(&out).contains("could not be verified"),
        "{}",
        text(&out)
    );
    assert!(!f.run(&["main", "--reverify"]).status.success());
}

#[test]
fn parallel_evaluation_reports_the_same_searches_as_one_worker() {
    let f = Fixture::new("eval_parallel");
    let root = f.0.join("library");
    let dir = root.join(".venticorn-cache/certificates");
    fs::create_dir_all(&dir).unwrap();
    fs::write(root.join("broken.ac"), "theorem goal { true }").unwrap();
    for (target, goal) in [("broken", "goal"), ("main", "identity")] {
        fs::write(
            dir.join(format!("{target}.jsonl")),
            format!(r#"{{"goal":"{goal}","proof":["benchmark"]}}"#),
        )
        .unwrap();
    }
    let run = |jobs: &str| f.cli(&["eval", "-j", jobs]);
    let serial = run("1");
    let parallel = run("2");
    assert!(
        serial.status.success()
            && parallel.status.success()
            && text(&serial).contains("2/2 solved"),
        "{} {}",
        text(&serial),
        text(&parallel)
    );
    assert!(text(&serial).contains("generated") && text(&serial).contains("peak queue"));
    assert_eq!(serial.stdout, parallel.stdout);
    assert!(!run("0").status.success());
}

#[test]
fn infer_the_type_from_an_explicit_family_index() {
    check_fresh_replay(
        "4311_1",
        r#"
structure Set[T] {
    contains: T -> Bool
}

typeclass T: TopologicalSpace {
    is_open: Set[T] -> Bool
}

structure Subspace[T: TopologicalSpace, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

define subspace_open[T: TopologicalSpace](a: Set[T], u: Set[Subspace[T, a]]) -> Bool {
    true
}

theorem implicit_call[T: TopologicalSpace](a: Set[T], u: Set[Subspace[T, a]]) {
    subspace_open(a, u)
}
"#,
    );
}

#[test]
fn pass_type_and_index_on_the_same_application_spine() {
    check_fresh_replay(
        "4311_2",
        r#"
structure Set[T] {
    contains: T -> Bool
}

typeclass T: TopologicalSpace {
    is_open: Set[T] -> Bool
}

structure Subspace[T: TopologicalSpace, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

define subspace_open[T: TopologicalSpace](a: Set[T], u: Set[Subspace[T, a]]) -> Bool {
    true
}

theorem explicit_call[T: TopologicalSpace](a: Set[T], u: Set[Subspace[T, a]]) {
    subspace_open[T](a, u)
}
"#,
    );
}

#[test]
fn a_specialized_empty_set_law_requires_its_actual_premise() {
    let src = r#"
structure Set[T] {
    contains: T -> Bool
}

define constant_false[T](x: T) -> Bool {
    false
}

attributes Set[T] {
    let empty_set = Set[T].new(constant_false[T])
}

typeclass T: TopologicalSpace {
    is_open: Set[T] -> Bool

    open_empty {
        T.is_open(Set[T].empty_set)
    }
}

structure Subspace[T: TopologicalSpace, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

define subspace_open[T: TopologicalSpace](a: Set[T],
    u: Set[Subspace[T, a]]) -> Bool {
    exists(v: Set[T]) {
        T.is_open(v) and u = Set[Subspace[T, a]].new(function(x: Subspace[T, a]) {
            v.contains(x.value)
        })
    }
}

axiom subspace_open_empty_carrier[T: TopologicalSpace](a: Set[T]) {
    subspace_open(a, Set[Subspace[T, a]].empty_set)
}

instance Subspace[T: TopologicalSpace, a: Set[T]]: TopologicalSpace {
    let is_open: Set[Subspace[T, a]] -> Bool = function(u: Set[Subspace[T, a]]) {
        subspace_open(a, u)
    }
}
"#;
    let f = Fixture::new("indexed_empty");
    let path = f.0.join("library/main.ac");
    fs::write(&path, src).unwrap();
    for mode in ["--certs", "--reverify"] {
        let out = f.run(&[mode, "main"]);
        assert!(
            out.status.success() && text(&out).contains("1/1 OK"),
            "{}",
            text(&out)
        );
    }
    let missing = src.replace(
        "    subspace_open(a, Set[Subspace[T, a]].empty_set)",
        "    true",
    );
    assert_ne!(src, missing);
    fs::write(&path, missing).unwrap();
    let out = f.run(&["--reverify", "main"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        text(&out).contains("saved certificate failed to verify"),
        "{}",
        text(&out)
    );
}

#[test]
fn a_family_predicate_does_not_capture_the_value_index() {
    check_fresh_replay(
        "4320_0",
        r#"
structure Set[T] {
    contains: T -> Bool
}

typeclass T: TopologicalSpace {
    is_open: Set[T] -> Bool
}

structure Subspace[T: TopologicalSpace, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

theorem family_predicate_hypothesis[T: TopologicalSpace](a: Set[T],
    fam: Set[Subspace[T, a]] -> Bool, p: Subspace[T, a]) {
    (forall(s: Set[Subspace[T, a]]) {
        fam(s) implies s.contains(p)
    }) implies true
}
"#,
    );
}

#[test]
fn replay_the_conjunction_of_two_universal_inverses() {
    check_fresh_replay(
        "universal_inverses",
        r#"
        define compose[X, Y, Z](f: Y -> Z, g: X -> Y) -> X -> Z {
            function(x: X) {
                f(g(x))
            }
        }

        define are_two_sided_inverses[X, Y](f: X -> Y, g: Y -> X) -> Bool {
            forall(y: Y) { f(g(y)) = y } and forall(x: X) { g(f(x)) = x }
        }

        let b: Bool = axiom

        axiom fwd[X, Y, Z](f: X -> Y, g: Y -> Z, invf: Y -> X, invg: Z -> Y) {
            b implies forall(z: Z) { compose(g, f)(compose(invf, invg)(z)) = z }
        }

        axiom bwd[X, Y, Z](f: X -> Y, g: Y -> Z, invf: Y -> X, invg: Z -> Y) {
            b implies forall(x: X) { compose(invf, invg)(compose(g, f)(x)) = x }
        }

        theorem combined[X, Y, Z](f: X -> Y, g: Y -> Z, invf: Y -> X, invg: Z -> Y) {
            b implies
            are_two_sided_inverses(compose(g, f), compose(invf, invg))
        } by {
            fwd(f, g, invf, invg)
            bwd(f, g, invf, invg)
        }
        "#,
    );
}

#[test]
fn an_indexed_witness_retains_the_outer_argument() {
    check_fresh_replay(
        "4321_0",
        r#"
structure Set[T] {
    contains: T -> Bool
}

type Nat: axiom
type Int: axiom

define rel(n: Nat, a: Int, b: Int) -> Bool {
    axiom
}

define equivalence_class(n: Nat, a: Int) -> Set[Int] {
    Set[Int].new(function(x: Int) { rel(n, a, x) })
}

structure Zmod[n: Nat] {
    carrier: Set[Int]
}

axiom has_representative(n: Nat, z: Zmod[n]) {
    exists(a: Int) {
        z.carrier = equivalence_class(n, a)
    }
}

theorem dependent_satisfy_keeps_outer_param(n: Nat, z: Zmod[n]) {
    true
} by {
    let a: Int satisfy {
        z.carrier = equivalence_class(n, a)
    }
}
"#,
    );
}

#[test]
fn operator_witnesses_replay_in_a_metric_instance() {
    check_fresh_replay(
        "4331_0",
        r#"
typeclass A: Add {
    add: (A, A) -> A
}

typeclass A: LTE {
    lte: (A, A) -> Bool
}

type Real: axiom

let real_add: (Real, Real) -> Real = axiom
let real_lte: (Real, Real) -> Bool = axiom
let d: (Real, Real) -> Real = axiom

instance Real: Add {
    let add: (Real, Real) -> Real = real_add
}

instance Real: LTE {
    let lte: (Real, Real) -> Bool = real_lte
}

axiom d_triangle(x: Real, y: Real, z: Real) {
    d(x, z) <= d(x, y) + d(y, z)
}

typeclass M: Metric {
    distance: (M, M) -> Real

    triangle(x: M, y: M, z: M) {
        x.distance(z) <= x.distance(y) + y.distance(z)
    }
}

instance Real: Metric {
    let distance: (Real, Real) -> Real = d
}
"#,
    );
}

#[test]
fn a_curried_constant_keeps_the_generic_target_type() {
    check_fresh_replay(
        "4332_0",
        r#"
inductive Point {
    point
}

define constant[T, U](u: U, t: T) -> U {
    u
}

define apply_fn[T, U](f: T -> U, x: T) -> U {
    f(x)
}

theorem partial_constant_replay(a: Point, x: Point) {
    apply_fn(constant[Point, Point](a), x) = a
}
"#,
    );
}

#[test]
fn replay_empty_set_helpers_with_dependent_parameters() {
    check_fresh_replay(
        "4341_0",
        r#"
structure Set[T] {
    contains: T -> Bool
}

define constant_false[T](x: T) -> Bool {
    false
}

attributes Set[T] {
    let empty_set = Set[T].new(constant_false[T])
}

theorem empty_set_contains_eq[T](x: T) {
    Set[T].empty_set.contains(x) = false
}

typeclass T: TopologicalSpace {
    is_open: Set[T] -> Bool

    open_empty {
        T.is_open(Set[T].empty_set)
    }
}

theorem open_empty[T: TopologicalSpace] {
    T.is_open(Set[T].empty_set)
}

structure Subspace[T: TopologicalSpace, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

define subspace_open[T: TopologicalSpace](
    a: Set[T], u: Set[Subspace[T, a]]) -> Bool {
    exists(v: Set[T]) {
        T.is_open(v) and forall(p: Subspace[T, a]) {
            u.contains(p) = v.contains(p.value)
        }
    }
}

theorem subspace_open_empty_helper[T: TopologicalSpace](a: Set[T]) {
    subspace_open(a, Set[Subspace[T, a]].empty_set)
} by {
    open_empty[T]
    forall(p: Subspace[T, a]) {
        empty_set_contains_eq[Subspace[T, a]](p)
        empty_set_contains_eq[T](p.value)
    }
    exists(v: Set[T]) {
        T.is_open(v) and forall(p: Subspace[T, a]) {
            Set[Subspace[T, a]].empty_set.contains(p) = v.contains(p.value)
        }
    }
}
"#,
    );
}

#[test]
fn order_dependent_value_parameters() {
    check_fresh_replay(
        "4343_0",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

structure Nested[T, a: Set[T], u: Set[Subspace[T, a]]] {
    point: Subspace[T, a]
} constraint {
    u.contains(point)
}

theorem nested_constraint[T](a: Set[T], u: Set[Subspace[T, a]], x: Nested[T, a, u]) {
    u.contains(x.point)
}
"#,
    );
}

#[test]
fn specialize_nullary_class_attributes_at_dependent_indices() {
    check_fresh_replay(
        "4343_1",
        r#"
structure Set[T] {
    contains: T -> Bool
}

typeclass T: Marker {
    marked: Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

instance Subspace[T, a: Set[T]]: Marker {
    let marked: Bool = true
}

theorem subspace_marked[T](a: Set[T]) {
    Subspace[T, a].marked
}
"#,
    );
}

#[test]
fn bind_dependent_attribute_receivers() {
    check_fresh_replay(
        "4343_2",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

attributes Subspace[T, a: Set[T]] {
    let carrier: Subspace[T, a] -> T = function(x: Subspace[T, a]) {
        x.value
    }
}

theorem subspace_carrier[T](a: Set[T], x: Subspace[T, a]) {
    x.carrier = x.value
}
"#,
    );
}

#[test]
fn replay_dependent_attribute_witnesses() {
    check_fresh_replay(
        "4347_0",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

attributes Subspace[T, a: Set[T]] {
    let ambient_set: Set[T] satisfy {
        ambient_set = a
    }
}

theorem ambient_set_is_family_parameter[T](a: Set[T]) {
    Subspace[T, a].ambient_set = a
}
"#,
    );
}

#[test]
fn replay_nested_dependent_instance_receivers() {
    check_fresh_replay(
        "4347_1",
        r#"
structure Set[T] {
    contains: T -> Bool
}

typeclass T: HasFlag {
    flag: Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

structure Nested[T, a: Set[T], u: Set[Subspace[T, a]]] {
    point: Subspace[T, a]
} constraint {
    u.contains(point)
}

instance Nested[T, a: Set[T], u: Set[Subspace[T, a]]]: HasFlag {
    let flag: Bool = true
}

theorem nested_receiver_typeclass[T](a: Set[T], u: Set[Subspace[T, a]]) {
    Nested[T, a, u].flag
}
"#,
    );
}

#[test]
fn replay_class_methods_with_dependent_receivers() {
    check_fresh_replay(
        "4347_2",
        r#"
structure Set[T] {
    contains: T -> Bool
}

typeclass T: IdLike {
    id: T -> T
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

instance Subspace[T, a: Set[T]]: IdLike {
    let id: Subspace[T, a] -> Subspace[T, a] = function(x: Subspace[T, a]) {
        x
    }
}

theorem idlike_subspace_is_well_typed[T](a: Set[T], x: Subspace[T, a]) {
    x.id = x.id
}
"#,
    );
}

#[test]
fn replay_higher_order_family_attributes() {
    check_fresh_replay(
        "4348_0",
        r#"
structure PredSet[T, p: T -> Bool] {
    value: T
} constraint {
    p(value)
}

attributes PredSet[T, p: T -> Bool] {
    let predicate: T -> Bool = p

    define accepts(self) -> Bool {
        p(self.value)
    }
}

theorem predicate_attribute_tracks_hidden_function[T](p: T -> Bool, x: T) {
    PredSet[T, p].predicate(x) = p(x)
}

theorem accepts_uses_hidden_function[T](p: T -> Bool, x: PredSet[T, p]) {
    x.accepts
}
"#,
    );
}

#[test]
fn distinguish_equal_typed_family_values() {
    check_fresh_replay(
        "4348_1",
        r#"
type Nat: axiom

structure Interval[lo: Nat, hi: Nat] {
    value: Nat
}

attributes Interval[lo: Nat, hi: Nat] {
    define lower(self) -> Nat {
        lo
    }

    define upper(self) -> Nat {
        hi
    }
}

theorem interval_bounds_remain_distinct(lo: Nat, hi: Nat, x: Interval[lo, hi]) {
    x.lower = lo and x.upper = hi
}
"#,
    );
}

#[test]
fn replay_nested_function_with_ambient_index() {
    check_fresh_replay(
        "4348_2",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

attributes Subspace[T, a: Set[T]] {
    let make_const: Subspace[T, a] -> T -> Subspace[T, a] = function(x: Subspace[T, a]) {
        function(value: T) {
            x
        }
    }
}

theorem nested_function_return_type[T](a: Set[T], x: Subspace[T, a], value: T) {
    x.make_const(value) = x
}
"#,
    );
}

#[test]
fn replay_top_level_function_with_ambient_index() {
    check_fresh_replay(
        "4348_3",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

define make_const[T](a: Set[T], x: Subspace[T, a], value: T) -> Subspace[T, a] {
    x
}

theorem top_level_nested_function_return_type[T](a: Set[T], x: Subspace[T, a], value: T) {
    make_const[T](a, x, value) = x
}
"#,
    );
}

#[test]
fn replay_dependent_typeclass_method() {
    check_fresh_replay(
        "4348_4",
        r#"
structure Set[T] {
    contains: T -> Bool
}

typeclass T: IdLike {
    id: T -> T
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

instance Subspace[T, a: Set[T]]: IdLike {
    let id: Subspace[T, a] -> Subspace[T, a] = function(x: Subspace[T, a]) {
        x
    }
}

theorem idlike_subspace_is_well_typed[T](a: Set[T], x: Subspace[T, a]) {
    x.id = x.id
}
"#,
    );
}

#[test]
fn ordered_parameters_in_structure_constraints() {
    check_fresh_replay(
        "4349_0",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Tagged[T, U, a: Set[T]] {
    left: T
    right: U
} constraint {
    a.contains(left)
}

theorem tagged_value_type[T, U](a: Set[T], x: Tagged[T, U, a]) {
    a.contains(x.left)
}
"#,
    );
}

#[test]
fn ordered_parameters_in_binary_instance_heads() {
    check_fresh_replay(
        "4349_1",
        r#"
structure Set[T] {
    contains: T -> Bool
}

typeclass T: HasFlag {
    flag: Bool
}

structure BiSubspace[T, U, a: Set[T], b: Set[U]] {
    left: T
    right: U
} constraint {
    a.contains(left) and b.contains(right)
}

instance BiSubspace[T, U, a: Set[T], b: Set[U]]: HasFlag {
    let flag: Bool = true
}

theorem split_receiver_typeclass[T, U](a: Set[T], b: Set[U]) {
    BiSubspace[T, U, a, b].flag
}
"#,
    );
}

#[test]
fn replay_function_indices_returning_an_earlier_family() {
    check_fresh_replay(
        "4351_0",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

structure Fiber[T, U, a: Set[T], f: U -> Subspace[T, a]] {
    key: U
} constraint {
    a.contains(f(key).value)
}

theorem fiber_key_projection_typechecks[T, U](
    a: Set[T], f: U -> Subspace[T, a], x: Fiber[T, U, a, f]) {
    x.key = x.key
}
"#,
    );
}

#[test]
fn replay_functions_taking_dependent_inputs() {
    check_fresh_replay(
        "4357_0",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

structure Image[T, U, a: Set[T], f: Subspace[T, a] -> U] {
    point: Subspace[T, a]
} constraint {
    f(point) = f(point)
}

theorem image_point_projection_typechecks[T, U](
    a: Set[T], f: Subspace[T, a] -> U, x: Image[T, U, a, f]) {
    x.point = x.point
}
"#,
    );
}

#[test]
fn replay_dependent_function_inputs_and_results() {
    check_fresh_replay(
        "4357_1",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

structure Transport[T, U, a: Set[T], f: (Subspace[T, a], U) -> Subspace[T, a]] {
    point: Subspace[T, a]
    key: U
} constraint {
    a.contains(f(point, key).value)
}

theorem transport_projection_typechecks[T, U](
    a: Set[T], f: (Subspace[T, a], U) -> Subspace[T, a],
    x: Transport[T, U, a, f]) {
    x.point = x.point and x.key = x.key
}
"#,
    );
}

#[test]
fn replay_later_indices_that_use_an_earlier_function() {
    check_fresh_replay(
        "4357_2",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

structure Fiber[T, U, a: Set[T], f: U -> Subspace[T, a]] {
    key: U
} constraint {
    a.contains(f(key).value)
}

structure FiberBag[T, U, a: Set[T], f: U -> Subspace[T, a], bag: Set[Fiber[T, U, a, f]]] {
    item: Fiber[T, U, a, f]
} constraint {
    bag.contains(item)
}

theorem fiber_bag_item_projection_typechecks[T, U](
    a: Set[T], f: U -> Subspace[T, a],
    bag: Set[Fiber[T, U, a, f]], x: FiberBag[T, U, a, f, bag]) {
    x.item = x.item
}
"#,
    );
}

#[test]
fn replay_attributes_using_a_function_index() {
    check_fresh_replay(
        "4357_3",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

structure Fiber[T, U, a: Set[T], f: U -> Subspace[T, a]] {
    key: U
} constraint {
    a.contains(f(key).value)
}

attributes Fiber[T, U, a: Set[T], f: U -> Subspace[T, a]] {
    define image_value(self) -> T {
        f(self.key).value
    }
}

theorem fiber_image_value_def[T, U](
    a: Set[T], f: U -> Subspace[T, a], x: Fiber[T, U, a, f]) {
    x.image_value = f(x.key).value
}
"#,
    );
}

#[test]
fn replay_curried_results_without_capturing_the_ambient_set() {
    check_fresh_replay(
        "4357_4",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

define make_curried[T](a: Set[T]) -> Subspace[T, a] -> T -> Subspace[T, a] {
    function(x: Subspace[T, a]) {
        function(value: T) {
            x
        }
    }
}

theorem top_level_curried_return_type[T](a: Set[T], x: Subspace[T, a], value: T) {
    make_curried(a)(x, value) = x
}
"#,
    );
}

#[test]
fn replay_constructors_with_function_indices() {
    check_fresh_replay(
        "4360_0",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
}

structure RawFiber[T, U, a: Set[T], f: U -> Subspace[T, a]] {
    key: U
}

theorem raw_fiber_new_projection[T, U](a: Set[T], f: U -> Subspace[T, a], key: U) {
    RawFiber[T, U, a, f].new(key).key = key
}
"#,
    );
}

#[test]
fn replay_attribute_constants_using_an_indexed_result() {
    check_fresh_replay(
        "4360_1",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
}

structure RawFiber[T, U, a: Set[T], f: U -> Subspace[T, a]] {
    key: U
}

attributes RawFiber[T, U, a: Set[T], f: U -> Subspace[T, a]] {
    let image: RawFiber[T, U, a, f] -> Subspace[T, a] = function(fiber: RawFiber[T, U, a, f]) {
        f(fiber.key)
    }
}

theorem raw_fiber_image_attribute[T, U](
    a: Set[T], f: U -> Subspace[T, a], x: RawFiber[T, U, a, f]) {
    x.image = f(x.key)
}
"#,
    );
}

#[test]
fn replay_curried_function_indices() {
    check_fresh_replay(
        "4360_2",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
}

structure HigherFiber[T, U, a: Set[T], f: U -> T -> Subspace[T, a]] {
    key: U
    seed: T
}

attributes HigherFiber[T, U, a: Set[T], f: U -> T -> Subspace[T, a]] {
    define image(self) -> Subspace[T, a] {
        f(self.key, self.seed)
    }
}

theorem higher_fiber_image_attribute[T, U](
    a: Set[T], f: U -> T -> Subspace[T, a], x: HigherFiber[T, U, a, f]) {
    x.image = f(x.key, x.seed)
}
"#,
    );
}

#[test]
fn replay_function_domains_mentioning_prior_values() {
    check_fresh_replay(
        "4360_3",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
}

structure FunctionalFiber[T, U, a: Set[T], h: (U -> Subspace[T, a]) -> Subspace[T, a]] {
    f: U -> Subspace[T, a]
}

attributes FunctionalFiber[T, U, a: Set[T], h: (U -> Subspace[T, a]) -> Subspace[T, a]] {
    define image(self) -> Subspace[T, a] {
        h(self.f)
    }
}

theorem functional_fiber_image_attribute[T, U](
    a: Set[T], h: (U -> Subspace[T, a]) -> Subspace[T, a],
    x: FunctionalFiber[T, U, a, h]) {
    x.image = h(x.f)
}
"#,
    );
}

#[test]
fn replay_function_domains_mentioning_prior_functions() {
    check_fresh_replay(
        "4360_4",
        r#"
structure Set[T] {
    contains: T -> Bool
}

structure Subspace[T, a: Set[T]] {
    value: T
}

structure RawFiber[T, U, a: Set[T], f: U -> Subspace[T, a]] {
    key: U
}

structure Mapper[T, U, a: Set[T], f: U -> Subspace[T, a], g: RawFiber[T, U, a, f] -> Subspace[T, a]] {
    item: RawFiber[T, U, a, f]
}

attributes Mapper[T, U, a: Set[T], f: U -> Subspace[T, a], g: RawFiber[T, U, a, f] -> Subspace[T, a]] {
    define image(self) -> Subspace[T, a] {
        g(self.item)
    }
}

theorem mapper_image_attribute[T, U](
    a: Set[T], f: U -> Subspace[T, a],
    g: RawFiber[T, U, a, f] -> Subspace[T, a],
    x: Mapper[T, U, a, f, g]) {
    x.image = g(x.item)
}
"#,
    );
}

#[test]
fn preserve_the_scrutinee_index_in_a_generic_match() {
    check_fresh_replay(
        "4366_0",
        r#"
type Nat: axiom
let lt: (Nat, Nat) -> Bool = axiom
let zero: Nat = axiom

structure Fin[n: Nat] {
    value: Nat
} constraint {
    lt(value, n)
}

inductive Maybe[T] {
    none
    some(T)
}

define maybe_fin(n: Nat) -> Maybe[Fin[n]] {
    Maybe.none
}

define value_or_zero(n: Nat) -> Nat {
    match maybe_fin(n) {
        Maybe.none {
            zero
        }
        Maybe.some(t) {
            t.value
        }
    }
}

theorem match_type(n: Nat) { value_or_zero(n) = value_or_zero(n) }
"#,
    );
}

#[test]
fn replay_inherited_operators_at_a_parameterized_receiver() {
    check_fresh_replay(
        "4370_0",
        r#"
typeclass A: HasAdd {
    add: (A, A) -> A
}

typeclass A: ExtraAdd extends HasAdd {
    extra: A

    extra_idempotent_left {
        A.extra.add(A.extra) = A.extra
    }
}

structure Pair[R: HasAdd, M] {
    first: R
    second: M
}

define pair_add[R: HasAdd, M](p: Pair[R, M], q: Pair[R, M]) -> Pair[R, M] {
    Pair[R, M].new(p.first.add(q.first), p.second)
}

define pair_extra_first[R: HasAdd](r: R) -> R {
    r.add(r)
}
let pair_extra_first_witness[R: HasAdd]: R = axiom
let pair_extra_second_witness[R: HasAdd, M]: M = axiom
let pair_extra[R: HasAdd, M]: Pair[R, M] =
    Pair[R, M].new(pair_extra_first(pair_extra_first_witness[R]), pair_extra_second_witness[R, M])

instance Pair[R: HasAdd, M]: HasAdd {
    let add: (Pair[R, M], Pair[R, M]) -> Pair[R, M] = pair_add[R, M]
}

axiom pair_extra_idempotent[R: HasAdd, M] {
    pair_add(pair_extra[R, M], pair_extra[R, M]) = pair_extra[R, M]
}

instance Pair[R: HasAdd, M]: ExtraAdd {
    let extra: Pair[R, M] = pair_extra[R, M]
} by {
    pair_extra_idempotent[R, M]
}
"#,
    );
}

#[test]
fn inherited_family_laws_need_the_base_and_an_independent_proof() {
    let f = Fixture::new("inherited_family_guards");
    let path = f.0.join("library/main.ac");
    let header = r#"
typeclass A: Base {
    ok: A -> Bool
}
typeclass A: Child extends Base {
    item: A
    law { A.item.ok }
}
structure Box[T] {
    value: T
}
let chosen[T]: Box[T] = axiom
"#;
    let base = "instance Box[T]: Base {\n define ok(self) -> Bool { false }\n}\n";
    let child = "instance Box[T]: Child {\n let item: Box[T] = chosen[T]\n}\n";
    fs::write(&path, format!("{header}{child}")).unwrap();
    let absent = f.run(&["--certs", "main"]);
    assert_eq!(absent.status.code(), Some(1), "{}", text(&absent));
    assert!(
        text(&absent).contains("missing inherited instance"),
        "{}",
        text(&absent)
    );
    fs::write(&path, format!("{header}{base}{child}")).unwrap();
    let bad = f.run(&["--certs", "main"]);
    assert_eq!(bad.status.code(), Some(1), "{}", text(&bad));
    assert!(
        text(&bad).contains("could not be verified"),
        "{}",
        text(&bad)
    );
    assert!(!f.run(&["--reverify", "main"]).status.success());
}

#[test]
fn a_definition_instance_requires_the_entire_checked_equation() {
    let f = Fixture::new("definition_instance");
    let path = f.0.join("library/main.ac");
    let src = r#"
define agrees[T](p: T -> Bool, q: T -> Bool) -> Bool {
    forall(x: T) { p(x) = q(x) }
}
theorem expands[T](p: T -> Bool, q: T -> Bool) {
    agrees(p,q) = forall(x: T) { p(x) = q(x) }
}
"#;
    fs::write(&path, src).unwrap();
    for mode in ["--certs", "--reverify"] {
        let out = f.run(&[mode, "main"]);
        assert!(
            out.status.success() && text(&out).contains("1/1 OK"),
            "{}",
            text(&out)
        );
    }
    let proofs = f.0.join("library/.venticorn-cache/certificates/main.jsonl");
    let mut saved: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&proofs).unwrap()).unwrap();
    assert_eq!(saved["proof"], serde_json::json!([]));
    saved["proof"] = serde_json::json!(["unknown_name"]);
    fs::write(&proofs, format!("{saved}\n")).unwrap();
    let invalid = f.run(&["--reverify", "main"]);
    assert_eq!(invalid.status.code(), Some(1), "{}", text(&invalid));
    saved["proof"] = serde_json::json!([]);
    fs::write(&proofs, format!("{saved}\n")).unwrap();
    fs::write(
        &path,
        src.replace(
            "agrees(p,q) = forall(x: T) { p(x) = q(x) }",
            "agrees(p,q) = forall(x: T) { p(x) = p(x) }",
        ),
    )
    .unwrap();
    assert_eq!(f.run(&["--reverify", "main"]).status.code(), Some(1));
    let changed = f.run(&["--certs", "main"]);
    assert_eq!(changed.status.code(), Some(1), "{}", text(&changed));
    assert!(
        text(&changed).contains("could not be verified"),
        "{}",
        text(&changed)
    );
}

#[test]
fn a_nested_family_law_keeps_its_hypothesis() {
    let source = r#"
structure Set[T] {
    contains: T -> Bool
}

define big_union_contains[T](c: Set[T] -> Bool, x: T) -> Bool {
    exists(s: Set[T]) {
        c(s) and s.contains(x)
    }
}

define big_union[T](c: Set[T] -> Bool) -> Set[T] {
    Set[T].new(big_union_contains(c))
}

typeclass T: TopologicalSpace {
    is_open: Set[T] -> Bool

    open_big_union(c: Set[T] -> Bool) {
        (forall(s: Set[T]) { c(s) implies T.is_open(s) })
            implies T.is_open(big_union(c))
    }
}

structure Subspace[T: TopologicalSpace, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

define subspace_open[T: TopologicalSpace](a: Set[T], u: Set[Subspace[T, a]]) -> Bool {
    exists(v: Set[T]) {
        T.is_open(v) and u = Set[Subspace[T, a]].new(function(x: Subspace[T, a]) {
            v.contains(x.value)
        })
    }
}

axiom subspace_open_big_union[T: TopologicalSpace](a: Set[T]) {
    forall(c: Set[Subspace[T, a]] -> Bool) {
        (forall(s: Set[Subspace[T, a]]) {
            c(s) implies subspace_open(a, s)
        }) implies subspace_open(a, big_union(c))
    }
}

instance Subspace[T: TopologicalSpace, a: Set[T]]: TopologicalSpace {
    let is_open: Set[Subspace[T, a]] -> Bool = function(u: Set[Subspace[T, a]]) {
        subspace_open(a, u)
    }
} by {
    forall(c: Set[Subspace[T, a]] -> Bool) {
        if forall(s: Set[Subspace[T, a]]) { c(s) implies subspace_open(a, s) } {
            subspace_open(a, big_union(c))
        }
    }
}
"#;
    let fixture = Fixture::new("4321_big");
    let path = fixture.0.join("library/main.ac");
    fs::write(&path, source).unwrap();
    for mode in ["--certs", "--reverify"] {
        let result = fixture.run(&[mode, "main"]);
        let report = text(&result);
        assert!(
            result.status.success() && report.contains("2/2 OK"),
            "{report}"
        );
        if mode == "--reverify" {
            assert!(report.contains("0 searches performed"), "{report}");
        }
    }
    let changed = source.replacen(
        "if forall(s: Set[Subspace[T, a]]) { c(s) implies subspace_open(a, s) }",
        "if true",
        1,
    );
    assert_ne!(source, changed);
    fs::write(&path, changed).unwrap();
    let replay = fixture.run(&["--reverify", "main"]);
    assert_eq!(replay.status.code(), Some(1), "{}", text(&replay));
    assert!(
        text(&replay).contains("saved certificate failed to verify"),
        "{}",
        text(&replay)
    );
    let search = fixture.run(&["--no-cache", "main"]);
    assert_eq!(search.status.code(), Some(1), "{}", text(&search));
    assert!(
        text(&search).contains("could not be verified"),
        "{}",
        text(&search)
    );
}

#[test]
fn closed_prefixes_do_not_capture_existential_witnesses() {
    let source = r#"
structure Set[T] {
    contains: T -> Bool
}

typeclass T: TopologicalSpace {
    is_open: Set[T] -> Bool

    open_self(s: Set[T]) {
        T.is_open(s) implies T.is_open(s)
    }
}

structure Subspace[T: TopologicalSpace, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

define has_subspace_witness[T: TopologicalSpace](a: Set[T],
    u: Set[Subspace[T, a]], v: Set[T]) -> Bool {
    true
}

define subspace_open[T: TopologicalSpace](a: Set[T],
    u: Set[Subspace[T, a]]) -> Bool {
    exists(v: Set[T]) {
        has_subspace_witness(a, u, v)
    }
}

theorem implicit_let_satisfy[T: TopologicalSpace](a: Set[T],
    u: Set[Subspace[T, a]]) {
    true
} by {
    let v: Set[T] satisfy {
        has_subspace_witness(a, u, v)
    }
}

theorem explicit_let_satisfy[T: TopologicalSpace](a: Set[T],
    u: Set[Subspace[T, a]]) {
    true
} by {
    let v: Set[T] satisfy {
        has_subspace_witness[T](a, u, v)
    }
}

theorem tuple_let_satisfy[T: TopologicalSpace](a: Set[T],
    u: Set[Subspace[T, a]]) {
    true
} by {
    let (v: Set[T], w: Set[T]) satisfy {
        has_subspace_witness(a, u, v) and has_subspace_witness(a, u, w)
    }
}

let choose_witness[T: TopologicalSpace](a: Set[T], u: Set[Subspace[T, a]]) -> v: Set[T] satisfy {
    has_subspace_witness(a, u, v)
}

instance Subspace[T: TopologicalSpace, a: Set[T]]: TopologicalSpace {
    let is_open: Set[Subspace[T, a]] -> Bool = function(u: Set[Subspace[T, a]]) {
        subspace_open(a, u)
    }
} by {
    forall(u: Set[Subspace[T, a]]) {
        if subspace_open(a, u) {
            let v: Set[T] satisfy {
                has_subspace_witness(a, u, v)
            }
            subspace_open(a, u)
        }
    }
}
"#;
    let fixture = Fixture::new("4330_related");
    let path = fixture.0.join("library/main.ac");
    fs::write(&path, source).unwrap();
    for mode in ["--certs", "--reverify"] {
        let result = fixture.run(&[mode, "main"]);
        let report = text(&result);
        assert!(
            result.status.success() && report.contains("10/10 OK"),
            "{report}"
        );
        if mode == "--reverify" {
            assert!(report.contains("0 searches performed"), "{report}");
        }
    }
    let changed = source.replacen("    true\n}", "    false\n}", 1);
    assert_ne!(source, changed);
    fs::write(&path, changed).unwrap();
    let replay = fixture.run(&["--reverify", "main"]);
    assert_eq!(replay.status.code(), Some(1), "{}", text(&replay));
    assert!(
        text(&replay).contains("saved certificate failed to verify"),
        "{}",
        text(&replay)
    );
    let search = fixture.run(&["--no-cache", "main"]);
    assert_eq!(search.status.code(), Some(1), "{}", text(&search));
    assert!(
        text(&search).contains("could not be verified"),
        "{}",
        text(&search)
    );
}

#[test]
fn replay_metric_method_at_a_concrete_instance_under_renamed_binders() {
    check_fresh_replay(
        "4371",
        r#"
type Nat: axiom
type Real: axiom
let lt: (Real, Real) -> Bool = axiom
let lte: (Nat, Nat) -> Bool = axiom
let real_dist: (Real, Real) -> Real = axiom

typeclass M: Metric {
    distance: (M, M) -> Real
}

instance Real: Metric {
    let distance: (Real, Real) -> Real = real_dist
}

define cauchy_bound[M: Metric](q: Nat -> M, n: Nat, eps: Real) -> Bool {
    forall(i: Nat, j: Nat) {
        lte(n, i) and lte(n, j) implies lt(q(i).distance(q(j)), eps)
    }
}

theorem goal(q: Nat -> Real, n: Nat, eps: Real) {
    cauchy_bound(q, n, eps) implies forall(i: Nat, j: Nat) {
        lte(n, i) and lte(n, j) implies lt(real_dist(q(i), q(j)), eps)
    }
} by {
    cauchy_bound(q, n, eps) = forall(i: Nat, j: Nat) {
        lte(n, i) and lte(n, j) implies lt(q(i).distance(q(j)), eps)
    }
}
"#,
    );
}

#[test]
fn specializing_ambient_indices_preserves_local_witness_inputs() {
    check_fresh_replay(
        "4373",
        r#"
structure Set[T] {
    contains: T -> Bool
}

typeclass T: TopologicalSpace {
    is_open: Set[T] -> Bool
}

structure Subspace[T: TopologicalSpace, a: Set[T]] {
    value: T
} constraint {
    a.contains(value)
}

define has_subspace_witness[T: TopologicalSpace](
    a: Set[T], u: Set[Subspace[T, a]], v: Set[T]
) -> Bool {
    true
}

axiom has_some_subspace_witness[T: TopologicalSpace](
    a: Set[T], u: Set[Subspace[T, a]]
) {
    exists(v: Set[T]) {
        has_subspace_witness(a, u, v)
    }
}

theorem let_satisfy_subspace_witness[T: TopologicalSpace](
    a: Set[T], u: Set[Subspace[T, a]]
) {
    true
} by {
    has_some_subspace_witness(a, u)
    let v: Set[T] satisfy {
        has_subspace_witness(a, u, v)
    }
}
"#,
    );
}

#[test]
fn a_class_restricted_equality_cannot_be_used_at_an_arbitrary_type() {
    let f = Fixture::new("reject_4374");
    fs::write(
        f.0.join("library/main.ac"),
        r#"
typeclass T: Small {
    marker: Bool
}

let f[T]: Bool = axiom
let g[T]: Bool = axiom

axiom same_on_small[T: Small] {
    f[T] = g[T]
}

theorem bad {
    f[Bool] = g[Bool]
}
"#,
    )
    .unwrap();
    let output = f.run(&["--no-cache", "main"]);
    let report = text(&output);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(report.contains("bad could not be verified"), "{report}");
}

#[test]
fn a_generic_self_inequality_cannot_supply_an_inhabitant() {
    let f = Fixture::new("reject_4381_0");
    fs::write(
        f.0.join("library/main.ac"),
        r#"
let foo[T]: Bool = axiom

axiom ax[T](x: T) {
    x != x or foo[T]
}

theorem bad[T] {
    foo[T]
}
"#,
    )
    .unwrap();
    let output = f.run(&["--no-cache", "main"]);
    let report = text(&output);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(report.contains("bad could not be verified"), "{report}");
}

#[test]
fn an_opaque_self_inequality_cannot_supply_an_inhabitant() {
    let f = Fixture::new("reject_4381_1");
    fs::write(
        f.0.join("library/main.ac"),
        r#"
type Empty: axiom
let foo: Bool = axiom

axiom ax(x: Empty) {
    x != x or foo
}

theorem bad {
    foo
}
"#,
    )
    .unwrap();
    let output = f.run(&["--no-cache", "main"]);
    let report = text(&output);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(report.contains("bad could not be verified"), "{report}");
}

#[test]
fn parallel_source_preparation_respects_imports_and_error_order() {
    let f = Fixture::new("parallel_source_order");
    let root = f.0.join("library");
    fs::write(root.join("broken.ac"), "theorem broken { true }").unwrap();
    fs::write(root.join("late.ac"), "import main\ntheorem later { true }").unwrap();
    let seed = f.run(&["--certs"]);
    assert!(seed.status.success(), "{}", text(&seed));
    for jobs in ["1", "3", "12"] {
        let output = Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&f.0)
            .env("VENTICORN_LIBRARY", &root)
            .args(["check", "-j", jobs])
            .output()
            .unwrap();
        assert!(
            output.status.success() && text(&output).contains("0 searches performed"),
            "{}",
            text(&output)
        );
    }
    fs::write(
        root.join("base.ac"),
        "theorem bad { undeclared }\nlet broken:",
    )
    .unwrap();
    for jobs in ["1", "3"] {
        let result = Command::new(env!("CARGO_BIN_EXE_venticorn"))
            .current_dir(&f.0)
            .env("VENTICORN_LIBRARY", &root)
            .args(["check", "-j", jobs])
            .output()
            .unwrap();
        assert!(
            !result.status.success() && text(&result).contains("undeclared"),
            "{}",
            text(&result)
        );
    }
}

#[test]
fn surjections_into_empty_types_need_no_witness() {
    check_fresh_replay(
        "4388",
        r#"
define is_surjective_fn[T, U](f: T -> U) -> Bool {
    forall(y: U) {
        exists(x: T) {
            f(x) = y
        }
    }
}

theorem function_to_empty_is_surjective[T, U](f: T -> U) {
    not exists(y: U) { true } implies is_surjective_fn(f)
} by {
    if not exists(y: U) { true } {
        if not is_surjective_fn(f) {
            let y: U satisfy {
                not exists(x: T) {
                    f(x) = y
                }
            }
            exists(witness: U) {
                witness = y
            }
            false
        }
        is_surjective_fn(f)
    }
}
"#,
    );
}

#[test]
fn unrelated_empty_domain_is_not_evidence() {
    let f = Fixture::new("unrelated_absence");
    fs::write(
        f.0.join("library/main.ac"),
        r#"
theorem bad[T, U] {
    not exists(t: T) { true } implies not exists(u: U) { true }
} by {
    if not exists(u: U) { true } {
        not exists(u: U) { true }
    }
}
"#,
    )
    .unwrap();
    let out = f.run(&["--no-cache", "main"]);
    let report = text(&out);
    assert_eq!(out.status.code(), Some(1), "{report}");
    assert!(report.contains("bad could not be verified"), "{report}");
}

#[test]
fn parallel_verify_publishes_all_checked_modules() {
    let f = Fixture::new("parallel_generation");
    fs::write(f.0.join("library/broken.ac"), "theorem repaired { true }").unwrap();
    let first = f.run(&["--certs", "-j", "2"]);
    let report = text(&first);
    assert!(
        first.status.success()
            && report.contains("2/2 OK")
            && report.contains("2 searches performed"),
        "{report}"
    );
    for flags in [["--reverify", "-j", "1"], ["--certs", "--jobs", "3"]] {
        let result = f.run(&flags);
        let report = text(&result);
        assert!(
            result.status.success()
                && report.contains("2/2 OK")
                && report.contains("0 searches performed"),
            "{report}"
        );
    }
    fs::write(f.0.join("library/broken.ac"), "theorem repaired { false }").unwrap();
    let out = f.run(&["--certs", "-j", "2"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(!f.run(&["--reverify"]).status.success());
}

#[test]
fn imported_indexed_constructors_and_projections_replay() {
    let f = Fixture::new("imported_dependent_structure");
    let dir = f.0.join("library");
    fs::write(
        dir.join("prelude.ac"),
        r#"
inductive Option[T] {
    none
    some(T)
}
"#,
    )
    .unwrap();
    fs::write(
        dir.join("tiny_fin_base.ac"),
        r#"
inductive Index {
    zero
    suc(Index)
}

inductive Value {
    value
}

define okay(value: Value, n: Index) -> Bool {
    true
}

structure TinyFin[n: Index] {
    value: Value
} constraint {
    okay(value, n)
}

let tiny_zero(n: Index) -> result: TinyFin[Index.suc(n)] satisfy {
    TinyFin[Index.suc(n)].new(Value.value) = Option.some(result)
} by {
    true
}
"#,
    )
    .unwrap();
    for (name, source) in [
        (
            "ctor",
            r#"
from tiny_fin_base import Index, Value, TinyFin, tiny_zero

theorem tiny_zero_constructor_replay(n: Index) {
    TinyFin[Index.suc(n)].new(Value.value) = Option.some(tiny_zero(n))
}
"#,
        ),
        (
            "projection",
            r#"
from tiny_fin_base import Index, TinyFin, okay

theorem tiny_field_projection_replay(n: Index, x: TinyFin[n]) {
    okay(x.value, n)
}
"#,
        ),
    ] {
        fs::write(dir.join(format!("{name}.ac")), source).unwrap();
        let seed = f.run(&["--certs", name]);
        assert!(seed.status.success(), "{}", text(&seed));
        let check = f.run(&["--reverify", name]);
        let report = text(&check);
        assert!(
            check.status.success()
                && report.contains("0 searches performed")
                && report.contains("1/1 OK"),
            "{report}"
        );
    }
}

#[test]
fn nested_generic_receivers_keep_their_own_type_arguments() {
    check_fresh_replay(
        "4409",
        r#"
structure Set[K] {
    contains: K -> Bool
}

attributes Set[K] {
    define subset(self, other: Set[K]) -> Bool {
        forall(x: K) {
            self.contains(x) implies other.contains(x)
        }
    }

    define superset(self, other: Set[K]) -> Bool {
        other.subset(self)
    }
}

theorem nested_subset_receiver[K](c1: Set[Set[K]], c2: Set[Set[K]]) {
    c1.subset(c2) = c1.subset(c2)
}
"#,
    );
}

#[test]
fn transport_a_function_over_equal_structure_indices() {
    check_fresh_replay(
        "t6",
        r#"
type Nat: axiom
type Item: axiom

structure Fin[n: Nat] {
    value: Nat
}

theorem goal(n: Nat, k: Nat, v: Fin[n] -> Item) {
    n = k implies true
} by {
    if n = k {
        let w: Fin[k] -> Item = transport v
        forall(i: Fin[n], j: Fin[k]) {
            i.value = j.value implies w(j) = v(i)
        }
    }
}
"#,
    );
}

#[test]
fn function_transport_requires_index_evidence() {
    let f = Fixture::new("transport_requires_index");
    fs::write(
        f.0.join("library/main.ac"),
        r#"type Nat: axiom
type Item: axiom

structure Fin[n: Nat] {
    value: Nat
}

theorem bad(n: Nat, k: Nat, v: Fin[n] -> Item) {
    true
} by {
    let w: Fin[k] -> Item = transport v
}"#,
    )
    .unwrap();
    let out = f.run(&["--no-cache", "main"]);
    let report = text(&out);
    assert_eq!(out.status.code(), Some(1), "{report}");
    assert!(report.contains("could not be verified"), "{report}");
}

#[test]
fn transport_preserves_a_value_of_the_exact_same_type() {
    check_fresh_replay(
        "t1",
        r#"
type Item: axiom

theorem exact_type(x: Item) {
    true
} by {
    let y: Item = transport x
    y = x
}
"#,
    );
}

#[test]
fn transport_reconstructs_an_indexed_structure() {
    check_fresh_replay(
        "t2",
        r#"
type Nat: axiom

structure Box[n: Nat] {
    value: Nat
}

theorem indexed_structure(n: Nat, k: Nat, x: Box[n]) {
    n = k implies true
} by {
    if n = k {
        let y: Box[k] = transport x
        y.value = x.value
    }
}
"#,
    );
}

#[test]
fn project_a_predicate_through_structure_transport() {
    check_fresh_replay(
        "t3",
        r#"
type Nat: axiom
let marked: Nat = axiom

structure Packet[n: Nat] {
    payload: Nat
}

define has_mark(n: Nat, p: Packet[n]) -> Bool {
    p.payload = marked
}

theorem transported_packet_has_mark(n: Nat, k: Nat, x: Packet[n]) {
    n = k implies (has_mark(n, x) implies exists(y: Packet[k]) {
        has_mark(k, y)
    })
} by {
    if n = k {
        if has_mark(n, x) {
            let y: Packet[k] = transport x
            has_mark(k, y)
        }
    }
}
"#,
    );
}

#[test]
fn transport_preserves_an_inductively_defined_tail() {
    check_fresh_replay(
        "t5",
        r#"
inductive List[T] {
    nil
    cons(T, List[T])
}

attributes List[T] {
    define tail(self) -> List[T] {
        match self {
            List.nil {
                List.nil[T]
            }
            List.cons(head, tail) {
                tail
            }
        }
    }
}

theorem transport_preserves_inductive_tail[T](xs: List[T]) {
    exists(ys: List[T], txs: List[T]) {
        ys = xs and txs = xs.tail and ys.tail = txs
    }
} by {
    let ys: List[T] = transport xs
    let txs: List[T] = transport xs.tail
    ys = xs
    txs = xs.tail
    ys.tail = txs
}
"#,
    );
}

#[test]
fn transported_vectors_preserve_indexed_entries() {
    check_fresh_replay(
        "vector_transport",
        r#"
type Nat: axiom
structure Fin[n: Nat] {
    value: Nat
}
structure Vector[T, n: Nat] {
    entry: Fin[n] -> T
}
theorem entry_eq[T](m: Nat, n: Nat, xs: Vector[T, m]) {
    m = n implies true
} by {
    if m = n {
        let ys: Vector[T, n] = transport xs
        forall(i: Fin[m], j: Fin[n]) {
            if i.value = j.value {
                ys.entry(j) = xs.entry(i)
            }
        }
    }
}
"#,
    );
}

#[test]
fn local_let_identity() {
    check_fresh_replay(
        "l1",
        r#"
type Nat: axiom

define local_identity(n: Nat) -> Nat {
    let x = n
    let y: Nat = x
    y
}

theorem local_identity_reduces(n: Nat) {
    local_identity(n) = n
}
"#,
    );
}

#[test]
fn local_let_dependent_annotation() {
    check_fresh_replay(
        "l2",
        r#"
type Nat: axiom

structure Box[n: Nat] {
    value: Nat
}

define local_dependent(n: Nat, box: Box[n]) -> Nat {
    let m = n
    let same: Box[m] = box
    same.value
}

theorem local_dependent_reduces(n: Nat, box: Box[n]) {
    local_dependent(n, box) = box.value
}
"#,
    );
}

#[test]
fn local_let_branches() {
    check_fresh_replay(
        "l3",
        r#"
type Nat: axiom

define local_if(p: Bool, a: Nat, b: Nat) -> Nat {
    if p {
        let x = a
        x
    } else {
        let y: Nat = b
        y
    }
}

theorem local_if_then(p: Bool, a: Nat, b: Nat) {
    p implies local_if(p, a, b) = a
}

theorem local_if_else(p: Bool, a: Nat, b: Nat) {
    not p implies local_if(p, a, b) = b
}
"#,
    );
}

#[test]
fn local_let_nested_branches() {
    check_fresh_replay(
        "l4",
        r#"
type Nat: axiom

define local_nested_if(p: Bool, q: Bool, a: Nat, b: Nat, c: Nat) -> Nat {
    if p {
        if q {
            let x = a
            x
        } else {
            let y = b
            y
        }
    } else {
        let z: Nat = c
        z
    }
}

theorem local_nested_if_then_then(p: Bool, q: Bool, a: Nat, b: Nat, c: Nat) {
    p and q implies local_nested_if(p, q, a, b, c) = a
}

theorem local_nested_if_then_else(p: Bool, q: Bool, a: Nat, b: Nat, c: Nat) {
    p and not q implies local_nested_if(p, q, a, b, c) = b
}

theorem local_nested_if_else(p: Bool, q: Bool, a: Nat, b: Nat, c: Nat) {
    not p implies local_nested_if(p, q, a, b, c) = c
}
"#,
    );
}

#[test]
fn local_let_pattern_scope() {
    check_fresh_replay(
        "l5",
        r#"
type Nat: axiom

inductive Option[T] {
    none
    some(T)
}

define local_match(opt: Option[Nat], fallback: Nat) -> Nat {
    match opt {
        Option.none {
            let y = fallback
            y
        }
        Option.some(x) {
            let z: Nat = x
            z
        }
    }
}

theorem local_match_none(fallback: Nat) {
    local_match(Option.none[Nat], fallback) = fallback
}

theorem local_match_some(x: Nat, fallback: Nat) {
    local_match(Option.some(x), fallback) = x
}
"#,
    );
}

#[test]
fn local_pattern_constructed_value() {
    check_fresh_replay(
        "l6",
        r#"
type Nat: axiom

inductive Option[T] {
    none
    some(T)
}

define local_unwrap_constructed(n: Nat) -> Nat {
    let Option.some(x) = Option.some(n)
    x
}

theorem local_unwrap_constructed_reduces(n: Nat) {
    local_unwrap_constructed(n) = n
}
"#,
    );
}

#[test]
fn local_pattern_generic_constructor() {
    check_fresh_replay(
        "l7",
        r#"
inductive Option[T] {
    none
    some(T)
}

define local_generic_rebuild[T](value: T) -> Option[T] {
    let Option.some(x) = Option.some(value)
    Option.some(x)
}

theorem local_generic_rebuild_reduces[T](value: T) {
    local_generic_rebuild(value) = Option.some(value)
}
"#,
    );
}

#[test]
fn local_pattern_structure_fields() {
    check_fresh_replay(
        "l15",
        r#"
type Nat: axiom

structure Pair {
    first: Nat
    second: Nat
}

define local_pair_rebuild(a: Nat, b: Nat) -> Pair {
    let Pair.new(x, y) = Pair.new(a, b)
    Pair.new(x, y)
}

theorem local_pair_rebuild_reduces(a: Nat, b: Nat) {
    local_pair_rebuild(a, b) = Pair.new(a, b)
}
"#,
    );
}

#[test]
fn local_transport_uses_the_branch_premise() {
    check_fresh_replay(
        "t9",
        r#"
type Nat: axiom

structure Box[n: Nat] {
    value: Nat
}

axiom branch_equal(p: Bool, n: Nat, k: Nat) {
    p implies n = k
}

define local_transport_if_with_proof(p: Bool, n: Nat, k: Nat, box: Box[n], fallback: Nat) -> Nat {
    if p {
        let y: Box[k] = transport box by {
            branch_equal(p, n, k)
        }
        y.value
    } else {
        fallback
    }
}

theorem local_transport_if_with_proof_then(
    p: Bool,
    n: Nat,
    k: Nat,
    box: Box[n],
    fallback: Nat
) {
    p implies local_transport_if_with_proof(p, n, k, box, fallback) = box.value
}
"#,
    );
}

#[test]
fn local_transport_can_cite_an_index_equality() {
    check_fresh_replay(
        "t10",
        r#"
type Nat: axiom

structure Box[n: Nat] {
    value: Nat
}

axiom all_equal(n: Nat, k: Nat) {
    n = k
}

define local_transport_with_proof(n: Nat, k: Nat, box: Box[n]) -> Nat {
    let y: Box[k] = transport box by {
        all_equal(n, k)
    }
    y.value
}

theorem local_transport_with_proof_value(n: Nat, k: Nat, box: Box[n]) {
    local_transport_with_proof(n, k, box) = box.value
}
"#,
    );
}

#[test]
fn local_satisfy_identity() {
    check_fresh_replay(
        "l8",
        r#"
type Nat: axiom

define local_satisfy_identity(n: Nat) -> Nat {
    let x: Nat satisfy {
        x = n
    }
    x
}

theorem local_satisfy_identity_reduces(n: Nat) {
    local_satisfy_identity(n) = n
}
"#,
    );
}

#[test]
fn local_satisfy_proof() {
    check_fresh_replay(
        "l9",
        r#"
type Nat: axiom

axiom equal_witness_exists(n: Nat) {
    exists(x: Nat) {
        x = n
    }
}

define local_satisfy_with_proof(n: Nat) -> Nat {
    let x: Nat satisfy {
        x = n
    } by {
        equal_witness_exists(n)
    }
    x
}

theorem local_satisfy_with_proof_reduces(n: Nat) {
    local_satisfy_with_proof(n) = n
}
"#,
    );
}

#[test]
fn local_satisfy_generic_receiver() {
    check_fresh_replay(
        "l10",
        r#"
structure Box[T] {
    value: T
}

attributes Box[T] {
    define get(self) -> T {
        let x: T satisfy {
            x = self.value
        }
        x
    }
}

type Nat: axiom
let n: Nat = axiom

theorem attribute_local_satisfy_reduces {
    Box.get(Box.new(n)) = n
}
"#,
    );
}

#[test]
fn local_satisfy_guard() {
    check_fresh_replay(
        "l11",
        r#"
type Nat: axiom

define local_satisfy_if(p: Bool, n: Nat, fallback: Nat) -> Nat {
    if p {
        let x: Nat satisfy {
            p and x = n
        }
        x
    } else {
        fallback
    }
}

theorem local_satisfy_if_then(p: Bool, n: Nat, fallback: Nat) {
    p implies local_satisfy_if(p, n, fallback) = n
}
"#,
    );
}

#[test]
fn local_satisfy_guarded_proof() {
    check_fresh_replay(
        "l12",
        r#"
type Nat: axiom

axiom branch_witness_exists(p: Bool, n: Nat) {
    p implies exists(x: Nat) {
        x = n
    }
}

define local_satisfy_if_with_proof(p: Bool, n: Nat, fallback: Nat) -> Nat {
    if p {
        let x: Nat satisfy {
            x = n
        } by {
            branch_witness_exists(p, n)
        }
        x
    } else {
        fallback
    }
}

theorem local_satisfy_if_with_proof_then(p: Bool, n: Nat, fallback: Nat) {
    p implies local_satisfy_if_with_proof(p, n, fallback) = n
}
"#,
    );
}

#[test]
fn line_selection_cannot_skip_false_local_conditions() {
    let f = Fixture::new("local_requirement_selection");
    fs::write(f.0.join("library/main.ac"),"define choose(p: Bool) -> Bool {\n let y: Bool satisfy { false and y = p }\n y\n}\ntheorem later { true }").unwrap();
    let out = f.run(&["--no-cache", "main", "--line", "5"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        text(&out).contains("unverified prerequisite"),
        "{}",
        text(&out)
    );
}

#[test]
fn line_selection_requires_verified_imports() {
    let f = Fixture::new("imported_prerequisite_selection");
    fs::write(
        f.0.join("library/main.ac"),
        "import broken\ntheorem later { true }",
    )
    .unwrap();
    let out = f.run(&["--no-cache", "main", "--line", "2"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(
        text(&out).contains("unverified prerequisite in broken"),
        "{}",
        text(&out)
    );
}

#[test]
fn unreachable_witness_cannot_prove_global_existence() {
    let f = Fixture::new("uninhabited_25");
    fs::write(
        f.0.join("library/main.ac"),
        r#"
type Empty: axiom

let picked: Bool = if false {
    let x: Empty satisfy {
        true
    }
    true
} else {
    true
}

theorem impossible {
    exists(x: Empty) {
        x = x
    }
}
"#,
    )
    .unwrap();
    let out = f.run(&["--no-cache", "main"]);
    let msg = text(&out);
    assert_eq!(out.status.code(), Some(1), "{msg}");
    assert!(msg.contains("impossible could not be verified"), "{msg}");
}

#[test]
fn two_empty_branches_cannot_create_a_value() {
    let f = Fixture::new("uninhabited_26");
    fs::write(
        f.0.join("library/main.ac"),
        r#"
type Empty: axiom

let bad: Empty = if true {
    let x: Empty satisfy {
        true
    }
    x
} else {
    let y: Empty satisfy {
        true
    }
    y
}

theorem impossible {
    exists(x: Empty) {
        x = x
    }
}
"#,
    )
    .unwrap();
    let out = f.run(&["--no-cache", "main"]);
    let msg = text(&out);
    assert_eq!(out.status.code(), Some(1), "{msg}");
    assert!(msg.contains("no concrete witness"), "{msg}");
}

#[test]
fn typeclass_law_cannot_hide_an_empty_witness() {
    let f = Fixture::new("uninhabited_27");
    fs::write(
        f.0.join("library/main.ac"),
        r#"
type Empty: axiom

typeclass B: Bad {
    bogus {
        if true {
            let x: Empty satisfy {
                true
            }
            x = x
        } else {
            true
        }
    }
}

inductive Unit {
    unit
}

instance Unit: Bad {}

theorem impossible {
    exists(x: Empty) {
        x = x
    }
}
"#,
    )
    .unwrap();
    let out = f.run(&["--no-cache", "main"]);
    let msg = text(&out);
    assert_eq!(out.status.code(), Some(1), "{msg}");
    assert!(msg.contains("no concrete witness"), "{msg}");
}

#[test]
fn a_local_pattern_can_reuse_the_matched_value() {
    check_fresh_replay(
        "l13",
        r#"
type Nat: axiom

inductive Option[T] {
    none
    some(T)
}

define local_unwrap_or(opt: Option[Nat], fallback: Nat) -> Nat {
    match opt {
        Option.none {
            fallback
        }
        Option.some(x) {
            let Option.some(y) = opt
            y
        }
    }
}

theorem local_unwrap_or_none(fallback: Nat) {
    local_unwrap_or(Option.none[Nat], fallback) = fallback
}

theorem local_unwrap_or_some(x: Nat, fallback: Nat) {
    local_unwrap_or(Option.some(x), fallback) = x
}
"#,
    );
}

#[test]
fn inhabited_local_in_theorem_and_proof() {
    check_fresh_replay(
        "l17",
        r#"
type Empty: axiom
let empty: Empty = axiom

define absurd(e: Empty) -> Bool {
    true
}

theorem theorem_claim {
    if true {
        let x: Empty satisfy {
            true
        }
        absurd(x)
    } else {
        true
    }
}

theorem proof_claim {
    true
} by {
    if true {
        let x: Empty satisfy {
            true
        }
        absurd(x)
    } else {
        true
    }
}
"#,
    );
}

#[test]
fn inhabited_local_in_satisfy_relation() {
    check_fresh_replay(
        "l18",
        r#"
type Empty: axiom
let empty: Empty = axiom

define absurd(e: Empty) -> Bool {
    true
}

let witness: Bool satisfy {
    if true {
        let x: Empty satisfy {
            true
        }
        absurd(x)
    } else {
        true
    }
}

let chooser(a: Bool) -> result: Bool satisfy {
    if a {
        let x: Empty satisfy {
            true
        }
        absurd(x)
    } else {
        result = result
    }
}
"#,
    );
}

#[test]
fn inhabited_local_in_destructured_value() {
    check_fresh_replay(
        "l19",
        r#"
inductive MyOption[T] {
    none
    some(T)
}

type Empty: axiom
let empty: Empty = axiom

let MyOption.some(y) = if true {
    let x: Empty satisfy {
        true
    }
    MyOption.some(x)
} else {
    MyOption.some(empty)
}
"#,
    );
}

#[test]
fn inhabited_local_in_if_condition() {
    check_fresh_replay(
        "l22",
        r#"
inductive MyOption[T] {
    none
    some(T)
}

theorem if_condition_local {
    if match MyOption.some(true) {
        MyOption.none {
            false
        }
        MyOption.some(e) {
            let x: Bool satisfy {
                true
            }
            true
        }
    } {
        true
    } else {
        true
    }
}
"#,
    );
}

#[test]
fn inhabited_local_in_match_scrutinee() {
    check_fresh_replay(
        "l23",
        r#"
inductive MyOption[T] {
    none
    some(T)
}

theorem match_scrutinee_local {
    match if true {
        let x: Bool satisfy {
            true
        }
        MyOption.some(x)
    } else {
        MyOption.none[Bool]
    } {
        MyOption.none {
            true
        }
        MyOption.some(e) {
            true
        }
    }
}
"#,
    );
}

#[test]
fn local_satisfy_in_a_constant_definition() {
    check_fresh_replay(
        "l16",
        r#"
type Nat: axiom
let seed: Nat = axiom

let picked: Nat = if true {
    let x: Nat satisfy {
        x = seed
    }
    x
} else {
    seed
}

theorem picked_is_seed {
    picked = seed
}
"#,
    );
}

#[test]
fn a_nested_satisfy_condition_keeps_its_own_checks() {
    check_fresh_replay(
        "l21",
        r#"
type Empty: axiom
let empty: Empty = axiom

define absurd(e: Empty) -> Bool {
    true
}

define nested_satisfy(flag: Bool) -> Bool {
    let x: Bool satisfy {
        if true {
            let e: Empty satisfy {
                true
            }
            absurd(e)
        } else {
            true
        }
    }
    x
}
"#,
    );
}

#[test]
fn transport_source_keeps_the_inner_witness_condition() {
    check_fresh_replay(
        "transport_source_local",
        r#"
type Nat: axiom
let zero: Nat = axiom
let copy: Nat = transport if true {
    let x: Nat satisfy { x = zero }
    x
} else { zero }
theorem result { copy = zero }
"#,
    );
}

#[test]
fn discard_unreachable_witness_without_exporting_an_inhabitant() {
    check_fresh_replay(
        "l24",
        r#"
type Empty: axiom
type Nat: axiom

let seed: Nat = axiom

define absurd(e: Empty) -> Nat {
    axiom
}

let picked: Nat = if false {
    let x: Empty satisfy {
        true
    }
    absurd(x)
} else {
    seed
}

theorem picked_uses_else {
    picked = seed
}

define choose_dead(p: Bool) -> Nat {
    if false {
        let x: Empty satisfy {
            true
        }
        absurd(x)
    } else {
        seed
    }
}

theorem choose_dead_uses_else(p: Bool) {
    choose_dead(p) = seed
}
"#,
    );
}

#[test]
fn destructure_a_branch_with_an_existing_inhabitant() {
    check_fresh_replay(
        "local_pattern_source",
        r#"
inductive MyOption[T] {
    none
    some(T)
}

type Empty: axiom
let empty: Empty = axiom

define unwrap_branch_local(flag: Bool) -> Empty {
    let MyOption.some(y) = if true {
        let x: Empty satisfy {
            true
        }
        MyOption.some(x)
    } else {
        MyOption.some(empty)
    }
    y
}
theorem unwrap_known { unwrap_branch_local(true) = empty }
"#,
    );
}

#[test]
fn local_transport_source_reuses_only_a_visible_inhabitant() {
    check_fresh_replay(
        "local_transport_source",
        r#"
inductive MyOption[T] {
    none
    some(T)
}

type Empty: axiom
let empty: Empty = axiom

define transport_branch_local(flag: Bool) -> MyOption[Empty] {
    let y: MyOption[Empty] = transport if true {
        let x: Empty satisfy {
            true
        }
        MyOption.some(x)
    } else {
        MyOption.some(empty)
    }
    y
}
theorem known_source { transport_branch_local(true) = MyOption.some(empty) }
"#,
    );
}

#[test]
fn a_local_branch_does_not_prove_its_converse() {
    let f = Fixture::new("guard_direction");
    fs::write(f.0.join("library/main.ac"),"define bad(p: Bool) -> Bool { if p { false } else {\n let x: Bool satisfy { p and x = true }\n x\n} }").unwrap();
    let out = f.run(&["--no-cache", "main"]);
    let report = text(&out);
    assert_eq!(out.status.code(), Some(1), "{report}");
    assert!(report.contains("could not be verified"), "{report}");
}

#[test]
fn an_explicit_pattern_proof_supplies_the_returned_witness() {
    check_fresh_replay(
        "l14",
        r#"
type Nat: axiom

inductive Option[T] {
    none
    some(T)
}

axiom every_option_some(y: Option[Nat]) {
    exists(x: Nat) {
        Option.some(x) = y
    }
}

define local_unwrap_with_proof(y: Option[Nat]) -> Nat {
    let Option.some(x) = y by {
        every_option_some(y)
    }
    x
}

theorem local_unwrap_with_proof_some(n: Nat) {
    local_unwrap_with_proof(Option.some(n)) = n
}
"#,
    );
}

#[test]
fn select_the_local_proof_line_and_its_enclosing_witness() {
    let f = Fixture::new("local_lines");
    fs::write(
        f.0.join("library/main.ac"),
        "define copy(p: Bool) -> Bool {\n let x: Bool satisfy { x = p } by {\n p = p\n }\n x\n}",
    )
    .unwrap();
    for line in ["2", "3"] {
        let out = f.run(&["--no-cache", "main", "--line", line]);
        assert!(out.status.success(), "{}", text(&out));
    }
}

#[test]
fn a_branch_equality_transports_a_local_field() {
    check_fresh_replay(
        "t8",
        r#"
type Nat: axiom

structure Box[n: Nat] {
    value: Nat
}

define local_transport_value(n: Nat, k: Nat, box: Box[n], fallback: Nat) -> Nat {
    if n = k {
        let y: Box[k] = transport box
        y.value
    } else {
        fallback
    }
}

theorem local_transport_value_then(n: Nat, k: Nat, box: Box[n], fallback: Nat) {
    n = k implies local_transport_value(n, k, box, fallback) = box.value
}
"#,
    );
}

#[test]
fn vector_tail_replays_through_a_partially_applied_indexed_entry() {
    check_fresh_replay(
        "t4",
        r#"
type Nat: axiom

define suc(n: Nat) -> Nat {
    axiom
}

structure Fin[n: Nat] {
    value: Nat
}

define fin_cast_suc(n: Nat, x: Fin[n]) -> Fin[suc(n)] {
    Fin[suc(n)].new(x.value)
}

theorem fin_cast_suc_value(n: Nat, x: Fin[n]) {
    fin_cast_suc(n, x).value = x.value
}

structure Vector[T, n: Nat] {
    entry: Fin[n] -> T
}

define vector_tail_entry[T](n: Nat, xs: Vector[T, suc(n)], i: Fin[n]) -> T {
    xs.entry(fin_cast_suc(n, i))
}

define vector_tail[T](n: Nat, xs: Vector[T, suc(n)]) -> Vector[T, n] {
    Vector[T, n].new(vector_tail_entry[T](n, xs))
}

theorem vector_tail_entry_eq[T](n: Nat, xs: Vector[T, suc(n)], i: Fin[n]) {
    vector_tail[T](n, xs).entry(i) = xs.entry(fin_cast_suc(n, i))
}

theorem transport_preserves_vector_tail[T](m: Nat, n: Nat, xs: Vector[T, suc(m)]) {
    m = n implies true
} by {
    if m = n {
        let ys: Vector[T, suc(n)] = transport xs
        let xt: Vector[T, m] = vector_tail[T](m, xs)
        let yt: Vector[T, n] = vector_tail[T](n, ys)
        let zt: Vector[T, n] = transport xt
        forall(i: Fin[m], j: Fin[n]) {
            if i.value = j.value {
                fin_cast_suc_value(m, i)
                fin_cast_suc_value(n, j)
                fin_cast_suc(m, i).value = fin_cast_suc(n, j).value
                yt.entry(j) = ys.entry(fin_cast_suc(n, j))
                xt.entry(i) = xs.entry(fin_cast_suc(m, i))
                ys.entry(fin_cast_suc(n, j)) = xs.entry(fin_cast_suc(m, i))
                yt.entry(j) = xt.entry(i)
            }
        }
    }
}
"#,
    );
}

#[test]
fn constructor_arguments_refine_a_local_transport_index() {
    check_fresh_replay(
        "t12",
        r#"
inductive Nat {
    zero
    suc(Nat)
}

structure Box[n: Nat] {
    value: Nat
}

define use_successor_box(n: Nat, box: Box[Nat.suc(n)]) -> Nat {
    box.value
}

define match_refines_index(n: Nat, box: Box[n]) -> Nat {
    match n {
        Nat.zero {
            box.value
        }
        Nat.suc(k) {
            let alt_box: Box[Nat.suc(k)] = transport box
            use_successor_box(k, alt_box)
        }
    }
}

theorem match_refines_index_suc(k: Nat, box: Box[Nat.suc(k)]) {
    match_refines_index(Nat.suc(k), box) = box.value
}
"#,
    );
}

#[test]
fn a_concrete_typeclass_rewrite_keeps_the_specialized_receiver() {
    check_fresh_replay(
        "g1",
        r#"
typeclass A: Add {
    add: (A, A) -> A
}

typeclass A: Zero {
    0: A
}

typeclass A: AddMonoid extends Add, Zero {
    add_identity_right(x: A) {
        x + A.0 = x
    }
}

typeclass A: HasLe {
    le: (A, A) -> Bool
}

attributes A: HasLe {
    define lt(self, other: A) -> Bool {
        A.le(self, other) and self != other
    }
}

structure Foo {
    value: Bool
}

instance Foo: Add {
    let add: (Foo, Foo) -> Foo = function(x: Foo, y: Foo) {
        x
    }
}

instance Foo: Zero {
    let 0: Foo = Foo.new(true)
}

instance Foo: AddMonoid

instance Foo: HasLe {
    let le: (Foo, Foo) -> Bool = function(x: Foo, y: Foo) {
        true
    }
}

let one: Foo = Foo.new(true)

define suc(x: Foo) -> Foo {
    one + x
}

theorem typeclass_attribute_rewrite_cert(m: Foo) {
    m < one implies m < suc(Foo.0)
}
"#,
    );
}

#[test]
fn package_target_checks_every_export_even_in_parallel() {
    let f = Fixture::new("package_target");
    let pkg = f.0.join("library/pkg");
    fs::create_dir(&pkg).unwrap();
    fs::write(pkg.join("interface.ac"), "let flag: Bool = true").unwrap();
    fs::write(pkg.join("impl.ac"), "let flag: Bool = false").unwrap();
    fs::write(f.0.join("library/broken.ac"), "theorem unrelated { true }").unwrap();
    for args in [
        &["--no-cache", "pkg"][..],
        &["--reverify", "--jobs", "2"][..],
    ] {
        let out = f.run(args);
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(
            text(&out).contains("does not match interface declaration"),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn a_package_theorem_is_saved_and_checked_with_its_implementation() {
    let f = Fixture::new("package_cert");
    let pkg = f.0.join("library/pkg");
    fs::create_dir(&pkg).unwrap();
    fs::write(pkg.join("interface.ac"), "theorem public { true }").unwrap();
    fs::write(
        pkg.join("proof.ac"),
        "theorem public { true } by {\n true\n}",
    )
    .unwrap();
    let fresh = f.run(&["--certs", "pkg"]);
    assert!(fresh.status.success(), "{}", text(&fresh));
    let checked = f.run(&["--reverify", "pkg"]);
    let report = text(&checked);
    assert!(
        checked.status.success() && report.contains("0 searches performed"),
        "{report}"
    );
    fs::write(f.0.join("library/main.ac"), "from pkg.proof import public").unwrap();
    let private = f.run(&["--no-cache", "main"]);
    assert_eq!(private.status.code(), Some(1));
    assert!(
        text(&private).contains("private to its package"),
        "{}",
        text(&private)
    );
}

#[test]
fn project_format_precedes_legacy_inventory_and_upgrades_explicitly() {
    let f = Fixture::new("source_format");
    let root = f.0.join("library");
    let file = root.join("acorn.toml");
    fs::create_dir(root.join("build")).unwrap();
    fs::write(root.join("build/manifest.json"), r#"{"version":999}"#).unwrap();
    fs::write(
        &file,
        "project_format_version = 22 # keep\n[tools]\nother = true\n",
    )
    .unwrap();
    let blocked = f.run(&["--certs", "main"]);
    assert!(
        text(&blocked).contains("--update-version"),
        "{}",
        text(&blocked)
    );
    let fresh = f.run(&["--certs", "--update-version", "main"]);
    assert!(fresh.status.success(), "{}", text(&fresh));
    assert!(root.join("certs/main.jsonl").is_file());
    assert!(root.join("certs/manifest.json").is_file());
    let updated = fs::read_to_string(&file).unwrap();
    assert_eq!(
        updated,
        "project_format_version = 24 # keep\n[tools]\nother = true\n"
    );
    let replay = f.run(&["--reverify", "main"]);
    assert!(replay.status.success(), "{}", text(&replay));
    fs::write(&file, "project_format_version = 999").unwrap();
    assert!(!f.run(&["--no-cache", "main"]).status.success());
}

#[test]
fn a_package_can_declare_numerals() {
    let f = Fixture::new("a_package_can_declare_numerals");
    let pkg = f.0.join("library/pkg");
    fs::create_dir(&pkg).unwrap();
    fs::write(
        pkg.join("interface.ac"),
        r#"
type Nat: axiom
numerals Nat
theorem public { true }
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("internal.ac"),
        r#"
type Nat: axiom
numerals Nat
theorem public { true } by {
 true
}
"#,
    )
    .unwrap();
    for mode in ["--certs", "--reverify"] {
        let r = f.run(&[mode, "pkg"]);
        assert!(r.status.success(), "{}", text(&r));
        if mode == "--reverify" {
            assert!(text(&r).contains("0 searches performed"));
        }
    }
}

#[test]
fn only_interface_names_require_unique_implementations() {
    let f = Fixture::new("only_interface_names_require_unique_implementations");
    let pkg = f.0.join("library/pkg");
    fs::create_dir(&pkg).unwrap();
    fs::write(
        pkg.join("interface.ac"),
        r#"
theorem public { true }
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("first.ac"),
        r#"
let export: Bool = true
theorem public { true }
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("second.ac"),
        r#"
let export: Bool = false
"#,
    )
    .unwrap();
    for mode in ["--certs", "--reverify"] {
        let r = f.run(&[mode, "pkg"]);
        assert!(r.status.success(), "{}", text(&r));
        if mode == "--reverify" {
            assert!(text(&r).contains("0 searches performed"));
        }
    }
}

#[test]
fn lemmas_are_available_only_inside_the_defining_file() {
    let f = Fixture::new("private_lemma");
    fs::write(
        f.0.join("library/base.ac"),
        "lemma helper { true }\ntheorem visible { helper }",
    )
    .unwrap();
    for src in [
        "from base import helper",
        "import base\ntheorem bad { base.helper }",
    ] {
        fs::write(f.0.join("library/main.ac"), src).unwrap();
        let r = f.run(&["main"]);
        assert_eq!(r.status.code(), Some(1), "{}", text(&r));
        assert!(text(&r).contains("private"), "{}", text(&r));
    }
    fs::write(
        f.0.join("library/main.ac"),
        "from base import visible\ntheorem ok { visible }",
    )
    .unwrap();
    for name in ["base", "main"] {
        let r = f.run(&["--certs", name]);
        assert!(r.status.success(), "{}", text(&r));
    }
}

#[test]
fn missing_exports_are_distinct_from_private_names() {
    let f = Fixture::new("missing_export");
    fs::write(f.0.join("library/base.ac"), "lemma helper { true }").unwrap();
    for (name, message) in [
        ("helper", "'helper' is private to module 'base'"),
        ("missing", "module 'base' does not export 'missing'"),
    ] {
        fs::write(
            f.0.join("library/main.ac"),
            format!("from base import {name}"),
        )
        .unwrap();
        let r = f.run(&["main"]);
        assert_eq!(r.status.code(), Some(1));
        assert!(text(&r).contains(message), "{}", text(&r));
    }
}

#[test]
fn strict_package_theorems_require_implementation_evidence() {
    let f = Fixture::new("strict_package_theorems_require_implementation_evidence");
    let pkg = f.0.join("library/pkg");
    fs::create_dir(&pkg).unwrap();
    fs::write(
        pkg.join("interface.ac"),
        r#"
theorem public { true }
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("internal.ac"),
        r#"
theorem public { true } by {
 true
}
"#,
    )
    .unwrap();
    let r = f.run(&["--certs", "pkg"]);
    assert!(r.status.success(), "{}", text(&r));
    let r = f.check_strict("pkg");
    assert!(r.status.success(), "{}", text(&r));
    fs::write(pkg.join("internal.ac"), "axiom public { true }").unwrap();
    let r = f.check_strict("pkg");
    assert_eq!(r.status.code(), Some(1), "{}", text(&r));
}

#[test]
fn package_members_follow_the_public_attribute_names() {
    let f = Fixture::new("package_members_follow_the_public_attribute_names");
    let pkg = f.0.join("library/pkg");
    fs::create_dir(&pkg).unwrap();
    fs::write(
        pkg.join("interface.ac"),
        r#"
structure Box {
 value: Bool
}
attributes Box {
 let flag: Bool = true
}
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("internal.ac"),
        r#"
structure Box {
 value: Bool
}
attributes Box {
 let other: Bool = false
 let flag: Bool = true
}
"#,
    )
    .unwrap();
    for mode in ["--certs", "--reverify"] {
        let r = f.run(&[mode, "pkg"]);
        assert!(r.status.success(), "{}", text(&r));
        if mode == "--reverify" {
            assert!(text(&r).contains("0 searches performed"));
        }
    }
}

#[test]
fn package_function_witness_uses_implementation_proof() {
    let f = Fixture::new("package_function_witness_uses_implementation_proof");
    let pkg = f.0.join("library/pkg");
    fs::create_dir(&pkg).unwrap();
    fs::write(
        pkg.join("interface.ac"),
        r#"
let pick(flag: Bool) -> result: Bool satisfy {
 result = result
}
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("internal.ac"),
        r#"
let pick(flag: Bool) -> result: Bool satisfy {
 result = result
} by {
}
"#,
    )
    .unwrap();
    for mode in ["--certs", "--reverify"] {
        let r = f.run(&[mode, "pkg"]);
        assert!(r.status.success(), "{}", text(&r));
        if mode == "--reverify" {
            assert!(text(&r).contains("0 searches performed"));
        }
    }
}

#[test]
fn proof_bodies_inside_contracts_are_invalid() {
    let f = Fixture::new("proof_bodies_inside_contracts_are_invalid");
    let pkg = f.0.join("library/pkg");
    fs::create_dir(&pkg).unwrap();
    fs::write(
        pkg.join("interface.ac"),
        r#"
theorem public { true } by {
 true
}
"#,
    )
    .unwrap();
    let r = f.run(&["pkg"]);
    assert_eq!(r.status.code(), Some(1));
    assert!(
        text(&r).contains("cannot have proof bodies"),
        "{}",
        text(&r)
    );
}

#[test]
fn joint_witness_contracts_bind_every_name() {
    let f = Fixture::new("joint_witness_contracts_bind_every_name");
    let pkg = f.0.join("library/pkg");
    fs::create_dir(&pkg).unwrap();
    fs::write(
        pkg.join("interface.ac"),
        r#"
let (left: Bool, right: Bool) satisfy {
 true
}
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("internal.ac"),
        r#"
let (left: Bool, right: Bool) satisfy {
 true
}
"#,
    )
    .unwrap();
    for mode in ["--certs", "--reverify"] {
        let r = f.run(&[mode, "pkg"]);
        assert!(r.status.success(), "{}", text(&r));
        if mode == "--reverify" {
            assert!(text(&r).contains("0 searches performed"));
        }
    }
}

#[test]
fn destructured_names_in_package_interfaces() {
    let f = Fixture::new("destructured_names_in_package_interfaces");
    let pkg = f.0.join("library/pkg");
    fs::create_dir(&pkg).unwrap();
    fs::write(
        pkg.join("interface.ac"),
        r#"
inductive Option[T] {
 none
 some(T)
}
let Option.some(public_flag) = Option.some(true)
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("internal.ac"),
        r#"
inductive Option[T] {
 none
 some(T)
}
let Option.some(public_flag) = Option.some(true) by {
}
"#,
    )
    .unwrap();
    for mode in ["--certs", "--reverify"] {
        let r = f.run(&[mode, "pkg"]);
        assert!(r.status.success(), "{}", text(&r));
        if mode == "--reverify" {
            assert!(text(&r).contains("0 searches performed"));
        }
    }
}

#[test]
fn inherited_methods_do_not_depend_on_declaration_order() {
    let f = Fixture::new("late_base");
    fs::write(
        f.0.join("library/main.ac"),
        r#"
typeclass B: Base {
    seed: B
}
typeclass E: Early extends Base {
    early(a: E) { a = a }
}
attributes B: Base {
    define identity(self, flag: Bool) -> B { self }
}
typeclass L: Late extends Base {
    late(a: L) { a = a }
}
let before[E: Early]: E -> E = function(x: E) { x.identity(true) }
let after[L: Late]: L -> L = function(x: L) { x.identity(true) }
"#,
    )
    .unwrap();
    let r = f.run(&["--no-cache", "main"]);
    assert!(r.status.success(), "{}", text(&r));
}

#[test]
fn surface_directories_replace_the_fallback_and_do_not_publish_proofs() {
    let f = Fixture::new("configured_drafts");
    let root = f.0.join("library");
    for d in ["src", "pending", "drafts"] {
        fs::create_dir(root.join(d)).unwrap();
    }
    fs::write(
        root.join("acorn.toml"),
        "[check]\nsurface_check_dirs = [\"drafts\"]",
    )
    .unwrap();
    fs::write(
        root.join("pending/broken.ac"),
        "theorem invalid { unknown }",
    )
    .unwrap();
    fs::write(root.join("drafts/todo.ac"), "theorem open { false }").unwrap();
    let r = f.cli(&["check"]);
    assert!(
        r.status.success() && text(&r).contains("1 pending goals elaborated"),
        "{}",
        text(&r)
    );
    assert!(!root.join("drafts/certs").exists());
    fs::write(root.join("acorn.toml"), "surface_check_dirs = [\"src\"]").unwrap();
    assert_eq!(f.cli(&["check"]).status.code(), Some(1));
}

#[test]
fn modern_projects_resolve_default_as_an_ordinary_file() {
    let f = Fixture::new("named_default");
    let root = f.0.join("library");
    fs::write(root.join("acorn.toml"), "project_format_version = 24").unwrap();
    fs::create_dir(root.join("group")).unwrap();
    fs::write(root.join("group.ac"), "let flag: Bool = false").unwrap();
    fs::write(
        root.join("group/default.ac"),
        "let flag: Bool = true\ntheorem ordinary { flag }",
    )
    .unwrap();
    let r = f.run(&["--certs", "group.default"]);
    assert!(r.status.success(), "{}", text(&r));
    assert!(root.join("group/certs/default.jsonl").is_file());
    fs::write(
        root.join("main.ac"),
        "import group\nfrom group.default import flag\ntheorem distinct { flag != group.flag }",
    )
    .unwrap();
    let r = f.run(&["--certs", "main"]);
    assert!(r.status.success(), "{}", text(&r));
}

#[test]
fn strict_surface_axioms_never_exempt_verified_modules() {
    let f = Fixture::new("surface_strict");
    let root = f.0.join("library");
    for d in ["src", "pending"] {
        fs::create_dir(root.join(d)).unwrap();
    }
    fs::write(root.join("acorn.toml"), "").unwrap();
    fs::write(root.join("pending/example.ac"), "axiom draft { false }").unwrap();
    let r = f.cli(&["check", "--strict"]);
    assert!(r.status.success(), "{}", text(&r));
    fs::write(root.join("src/example.ac"), "axiom bad { false }").unwrap();
    let r = f.cli(&["check", "--strict"]);
    assert_eq!(r.status.code(), Some(1), "{}", text(&r));
}

#[test]
fn evaluate_a_function_valued_product_under_each_available_policy() {
    let f = Fixture::new("function_product_eval");
    fs::write(
        f.0.join("library/main.ac"),
        r#"
type Item: axiom
let op: (Item, Item) -> Item = axiom
define pointwise(f: Item -> Item, g: Item -> Item) -> Item -> Item {
    function(x: Item) { op(f(x),g(x)) }
}
theorem product(f: Item -> Item,g: Item -> Item,a: Item,b: Item) {
    pointwise(f,g)(op(a,b)) = op(f(op(a,b)),g(op(a,b)))
}
"#,
    )
    .unwrap();
    let seed = f.run(&["--certs", "main"]);
    assert!(seed.status.success(), "{}", text(&seed));
    for policy in ["handcrafted", "depth-first", "onnx", "onnx-no-shallow"] {
        if !cfg!(feature = "onnx") && policy.starts_with("onnx") {
            continue;
        }
        let r = f.cli(&["eval", "main:7", "--policy", policy, "--skip", "0"]);
        assert!(r.status.success(), "{}", text(&r));
    }
    let r = f.run(&["--reverify", "main"]);
    assert!(r.status.success(), "{}", text(&r));
}

#[test]
fn strict_replay_rejects_stale_package_dependencies() {
    let f = Fixture::new("strict_replay_rejects_stale_package_dependencies");
    let pkg = f.0.join("library/pkg");
    fs::create_dir(&pkg).unwrap();
    fs::write(
        pkg.join("interface.ac"),
        r#"
from base import enabled
theorem public { enabled }
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("internal.ac"),
        r#"
from base import enabled
theorem public { enabled }
"#,
    )
    .unwrap();
    let root = f.0.join("library");
    fs::write(root.join("acorn.toml"), "project_format_version = 24").unwrap();
    fs::write(root.join("base.ac"), "let enabled: Bool = true").unwrap();
    let r = f.run(&["--certs", "pkg"]);
    assert!(r.status.success(), "{}", text(&r));
    let r = f.check_strict("pkg");
    assert!(r.status.success(), "{}", text(&r));
    fs::write(
        pkg.join("certs/manifest.json"),
        r#"{"dependencies":{"base":"wrong"}}"#,
    )
    .unwrap();
    let r = f.check_strict("pkg");
    assert_eq!(r.status.code(), Some(1), "{}", text(&r));
    assert!(text(&r).contains("out of date"), "{}", text(&r));
}

#[test]
fn export_evaluation_trace_and_keep_existing_files() {
    let f = Fixture::new("eval_trace");
    fs::write(f.0.join("library/main.ac"),"let p: Bool = axiom\nlet q: Bool = axiom\naxiom left { p }\naxiom imp { p implies q }\ntheorem result { q }").unwrap();
    let folder = f.0.join("library/.venticorn-cache/certificates");
    fs::create_dir_all(&folder).unwrap();
    fs::write(
        folder.join("main.jsonl"),
        r#"{"goal":"result","proof":["untrusted"]}"#,
    )
    .unwrap();
    let args = [
        "eval",
        "main",
        "--policy",
        "handcrafted",
        "--skip",
        "0",
        "--trace-out",
        "run.jsonl",
    ];
    let r = f.cli(&args);
    assert!(
        r.status.success() && text(&r).contains("1/1 solved"),
        "{}",
        text(&r)
    );
    let path = f.0.join("run.jsonl");
    let metadata: serde_json::Value =
        serde_json::from_slice(&fs::read(f.0.join("run.meta.json")).unwrap()).unwrap();
    assert_eq!(metadata["schema"], "acorn-activated-step-trace-v2");
    assert_eq!(metadata["feature_vector"][8], "depth");
    let raw = fs::read_to_string(&path).unwrap();
    let rows: Vec<serde_json::Value> = raw
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    assert!(!rows.is_empty(), "{}", text(&r));
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row["activation_index"], i);
        assert_eq!(row["schema"], metadata["schema"]);
        assert!(row.get("features").is_none());
        assert_eq!(row["feature_vector"].as_array().unwrap().len(), 9);
        assert_eq!(row["policy"], "handcrafted");
        assert!(row["used_in_final_proof"].is_boolean());
    }
    assert!(!f.cli(&args).status.success());
    assert_eq!(raw, fs::read_to_string(&path).unwrap());
    fs::remove_file(&path).unwrap();
    assert!(!f.cli(&args).status.success());
    assert!(!path.exists());
    let mut zipped = args;
    *zipped.last_mut().unwrap() = "compressed.jsonl.gz";
    let r = f.cli(&zipped);
    assert!(r.status.success(), "{}", text(&r));
    let file = fs::File::open(f.0.join("compressed.jsonl.gz")).unwrap();
    let mut decoded = String::new();
    std::io::Read::read_to_string(&mut flate2::read::GzDecoder::new(file), &mut decoded).unwrap();
    assert_eq!(decoded, raw);
    assert_eq!(
        fs::read(f.0.join("compressed.meta.json")).unwrap(),
        fs::read(f.0.join("run.meta.json")).unwrap()
    );
}

#[test]
fn scanning_packages_checks_each_contract_and_every_member() {
    let f = Fixture::new("scan_packages");
    let lib = f.0.join("library");
    fs::remove_file(lib.join("broken.ac")).unwrap();
    for name in ["left", "right"] {
        let dir = lib.join(name);
        fs::create_dir(&dir).unwrap();
        fs::write(dir.join("interface.ac"), "theorem public { true }").unwrap();
        fs::write(dir.join("a.ac"), "theorem public { true }").unwrap();
        fs::write(dir.join("b.ac"), "theorem local { true }").unwrap();
    }
    for mode in ["--certs", "--reverify"] {
        let out = f.run(&[mode]);
        assert!(
            out.status.success() && text(&out).contains("5/5 OK"),
            "{}",
            text(&out)
        );
    }
    fs::write(lib.join("right/b.ac"), "theorem local { false }").unwrap();
    let out = f.run(&["--no-cache"]);
    assert!(
        !out.status.success() && text(&out).contains("local could not be verified"),
        "{}",
        text(&out)
    );
    fs::write(lib.join("right/b.ac"), "theorem public { true }").unwrap();
    let out = f.run(&["--no-cache"]);
    assert!(
        !out.status.success() && text(&out).contains("multiple implementations"),
        "{}",
        text(&out)
    );
}
