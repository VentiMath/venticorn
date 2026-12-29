// Modified for Venticorn.
use super::*;
#[test]
fn append_preserves_unused_occurrences_in_file_order() {
    let proof = |name: &str, line: &str| Certificate::new(name.into(), Some(vec![line.into()]));
    let mut work = CertificateStore {
        certs: vec![
            proof("a", "first"),
            proof("b", "keep"),
            Certificate::placeholder("a".into()),
            proof("a", "used"),
            proof("c", "removed"),
            proof("b", "last"),
        ],
    }
    .into_worklist();
    work.skip_occurrences("a", 1);
    assert_eq!(work.take_matching("a", |_| true), Some(proof("a", "used")));
    assert!(work.remove("c", 4));
    let expected = vec![
        proof("b", "keep"),
        Certificate::placeholder("a".into()),
        proof("b", "last"),
    ];
    assert_eq!(work.iter_unused().cloned().collect::<Vec<_>>(), expected);
    assert_eq!(work.unused(), expected.len());
    let mut out = CertificateStore {
        certs: vec![proof("first", "new")],
    };
    out.append(work);
    out.append(CertificateWorklist::default());
    assert_eq!(out.certs[0], proof("first", "new"));
    assert_eq!(out.certs[1..], expected);
}

#[test]
fn take_matching_keeps_a_rejected_duplicate_for_another_context() {
    let mut pending = CertificateStore {
        certs: vec![
            Certificate::placeholder("x".into()),
            Certificate::new("x".into(), Some(vec!["later".into()])),
            Certificate::new("x".into(), Some(vec![])),
        ],
    }
    .into_worklist();
    assert_eq!(
        pending
            .take_matching("x", |c| c.proof.as_ref().unwrap().is_empty())
            .unwrap()
            .proof,
        Some(vec![])
    );
    assert!(pending.get_cert(2).is_none());
    assert_eq!(pending.get_indexes("x"), &[0, 1]);
    assert!(pending.take_matching("x", |_| true).is_some());
    assert!(pending.take_matching("x", |_| true).is_none());
}

#[test]
fn worklists_consume_duplicate_names_one_occurrence_at_a_time() {
    let mut pending = CertificateWorklist::new(CertificateStore {
        certs: ["x", "y", "x"]
            .map(|name| Certificate::placeholder(name.into()))
            .to_vec(),
    });
    assert_eq!(pending.get_indexes("x"), &[0, 2]);
    assert!(!pending.remove("y", 2));
    assert!(pending.remove("x", 2));
    assert!(!pending.remove("x", 2));
    assert_eq!(pending.get_indexes("x"), &[0]);
    assert!(pending.get_cert(3).is_none());
    assert!(pending.remove("x", 0));
    assert!(pending.get_indexes("x").is_empty());
    assert_eq!(pending.get_indexes("y"), &[1]);
}

#[test]
fn ordered_json_lines_round_trip_and_reject_partial_records() {
    let root = std::env::temp_dir().join(format!(
        "venticorn_certs_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir(&root).unwrap();
    let path = root.join("proofs.jsonl");
    let set = CertificateSet {
        certs: vec![
            Certificate::new("same".into(), Some(vec!["first\nsecond".into()])),
            Certificate::new("same".into(), Some(vec![])),
            Certificate::placeholder("unproved".into()),
        ],
    };
    assert!(set.certs[1].has_proof());
    assert!(!set.certs[2].has_proof());
    set.save(&path).unwrap();
    let text = fs::read_to_string(&path).unwrap();
    assert_eq!(text.lines().count(), 3);
    assert!(text.lines().last().unwrap().contains(r#""proof":null"#));
    fs::write(&path, format!("\n {text} \r\n")).unwrap();
    assert_eq!(CertificateSet::load(&path).unwrap(), set);
    fs::write(&path, format!("{text}{{")).unwrap();
    let err = CertificateSet::load(&path).unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("proofs.jsonl:4:"));
    CertificateSet::default().save(&path).unwrap();
    assert!(CertificateSet::load(&path).unwrap().certs.is_empty());
    assert!(set.save(&root).is_err());
    fs::remove_file(path).unwrap();
    fs::remove_dir(root).unwrap();
}
#[test]
fn serialize_named_proof_lines_without_reinterpreting_them() {
    let cert = Certificate::new("∀ n".into(), Some(vec!["x = y".into(), "quote \\".into()]));
    let value = serde_json::to_value(&cert).unwrap();
    assert_eq!(value["goal"], "∀ n");
    assert_eq!(value["proof"][0], "x = y");
    assert_eq!(serde_json::from_value::<Certificate>(value).unwrap(), cert);
    assert!(serde_json::from_str::<Certificate>(r#"{"proof":[]}"#).is_err());
}

#[test]
fn failed_output_preserves_the_previous_file_and_cleans_up() {
    let root = std::env::temp_dir().join(format!("venticorn_failed_output_{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let path = root.join("manifest.json");
    fs::write(&path, b"previous").unwrap();
    let err = write_atomic(&path, |out| {
        out.write_all(b"partial")?;
        Err(io::Error::other("incomplete"))
    });
    assert!(err.is_err());
    assert_eq!(fs::read(&path).unwrap(), b"previous");
    assert_eq!(fs::read_dir(&root).unwrap().count(), 1);
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn submitted_lines_require_the_selected_goal_and_an_explicit_proof() {
    let missing = Certificate::placeholder("a".into());
    let empty = Certificate::new("a".into(), Some(vec![]));
    assert!(missing.lines_for("a").is_err());
    assert!(empty.lines_for("b").is_err());
    assert!(empty.lines_for("a").unwrap().is_empty());
}
