use lean_kernel::types::{
    ApiError, Blame, BuildId, DiagnosticSeverity, Identifier, KernelError, LayerName,
    LspDiagnostic, OneBasedCol, OneBasedLine, OneBasedPos, RelPath, SessionGen, Sha256Hex,
    WorkspaceId, sha256_hex,
};
use lean_kernel::validation::{LeanDeclName, LeanModuleName, validate_warm_imports};
use serde_json::json;

#[test]
fn identifiers_validate_and_reject_bad_inputs() {
    assert_eq!(
        Identifier::parse("mathlib_v4.35-rc1").unwrap().as_str(),
        "mathlib_v4.35-rc1"
    );
    assert_eq!(LayerName::parse("layer-1").unwrap().as_str(), "layer-1");
    assert_eq!(WorkspaceId::parse("ws_01").unwrap().as_str(), "ws_01");
    assert_eq!(BuildId::parse("build.42").unwrap().as_str(), "build.42");
    assert!(Identifier::parse(&"a".repeat(128)).is_ok());

    for bad in [
        "",
        "..",
        ".",
        ".hidden",
        "-leading",
        "_leading",
        "foo..bar",
        "foo/bar",
        "foo bar",
        "foo\nbar",
        &"a".repeat(129),
    ] {
        let err = Identifier::parse(bad).unwrap_err();
        assert_eq!(err.status, 400, "expected 400 for {bad:?}");
        assert_eq!(err.blame, Blame::Client);
    }
}

#[test]
fn relpath_normalizes_and_enforces_workspace_safety() {
    assert_eq!(
        RelPath::parse("src/Demo/Basic.lean").unwrap().as_str(),
        "src/Demo/Basic.lean"
    );
    assert_eq!(
        RelPath::parse("src//Demo/Basic.lean").unwrap().as_str(),
        "src/Demo/Basic.lean"
    );
    assert!(
        !RelPath::parse("src/Demo.lean")
            .unwrap()
            .is_forbidden_workspace_path()
    );

    let lake_path = RelPath::parse(".lake/build/lib/lean/Foo.olean").unwrap();
    assert!(lake_path.is_forbidden_workspace_path());
    assert_eq!(
        RelPath::parse_writable(".lake/build/Foo.olean")
            .unwrap_err()
            .status,
        400
    );
    assert_eq!(
        RelPath::parse_writable(".git/HEAD").unwrap_err().status,
        400
    );

    for bad in [
        "",
        "/",
        "/etc/passwd",
        ".",
        "..",
        "a/../b",
        "a/./b",
        "a\\b.lean",
        "a\0b.lean",
        "a\nb.lean",
    ] {
        let err = RelPath::parse(bad).unwrap_err();
        assert_eq!(err.status, 400, "expected 400 for {bad:?}");
    }
}

#[test]
fn sha256_and_coords_and_session_gen() {
    let empty_hash = sha256_hex(b"");
    assert_eq!(
        empty_hash.as_str(),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(Sha256Hex::parse(empty_hash.as_str()).unwrap(), empty_hash);
    assert_eq!(
        Sha256Hex::parse(&empty_hash.as_str().to_uppercase())
            .unwrap_err()
            .status,
        400
    );
    assert_eq!(Sha256Hex::parse("abcd").unwrap_err().status, 400);

    assert_eq!(OneBasedLine::new(0).unwrap_err().status, 400);
    assert_eq!(OneBasedCol::new(0).unwrap_err().status, 400);
    let line = OneBasedLine::new(5).unwrap();
    let col = OneBasedCol::new(3).unwrap();
    assert_eq!(line.to_lsp_zero_based(col), (4, 2));
    assert_eq!(OneBasedLine::from_lsp_zero_based(4, 2), (line, col));
    let pos = OneBasedPos::from_lsp_zero_based(0, 0);
    assert_eq!((pos.line.get(), pos.col.get()), (1, 1));
    assert_eq!(pos.to_lsp_zero_based(), (0, 0));

    let g1 = SessionGen::new(1);
    assert_eq!(g1.next(), SessionGen::new(2));
}

#[test]
fn api_error_wire_envelope_and_diagnostic_severity_exact_format() {
    let err: KernelError = ApiError::new(
        504,
        "check_timeout",
        Blame::Timeout,
        true,
        "elaboration exceeded deadline",
    )
    .with_details(json!({ "timeout_s": 30 }));

    let wire = err.to_wire_json();
    assert_eq!(
        wire,
        json!({
            "ok": false,
            "error": {
                "code": "check_timeout",
                "blame": "timeout",
                "retryable": true,
                "message": "elaboration exceeded deadline",
                "details": { "timeout_s": 30 }
            }
        })
    );
    assert_eq!(err.status, 504);

    assert_eq!(
        serde_json::to_value(Blame::HostFault).unwrap(),
        json!("host_fault")
    );
    assert_eq!(
        serde_json::to_value(DiagnosticSeverity::Error).unwrap(),
        json!("error")
    );
    assert_eq!(
        serde_json::to_value(DiagnosticSeverity::Warning).unwrap(),
        json!("warning")
    );
    assert_eq!(
        serde_json::to_value(DiagnosticSeverity::Info).unwrap(),
        json!("info")
    );
    assert_eq!(
        serde_json::to_value(DiagnosticSeverity::Hint).unwrap(),
        json!("hint")
    );
    assert_eq!(
        DiagnosticSeverity::from_lsp_code(3),
        DiagnosticSeverity::Info
    );

    let diag = LspDiagnostic {
        file: "Demo.lean".to_owned(),
        line: OneBasedLine::new(1).unwrap(),
        col: OneBasedCol::new(2).unwrap(),
        end_line: OneBasedLine::new(1).unwrap(),
        end_col: OneBasedCol::new(5).unwrap(),
        severity: DiagnosticSeverity::Info,
        message: "ok".to_owned(),
    };
    let diag_json = serde_json::to_value(&diag).unwrap();
    assert_eq!(diag_json["severity"], json!("info"));
    assert_eq!(diag_json["col"], json!(2));
}

#[test]
fn lean_validation_accepts_unicode_and_guillemets() {
    let m1 = LeanModuleName::parse("Mathlib.Data.Nat.Basic").unwrap();
    assert_eq!(m1.segments(), &["Mathlib", "Data", "Nat", "Basic"]);

    let m2 = LeanModuleName::parse("Demo.t₁").unwrap();
    assert_eq!(m2.segments(), &["Demo", "t₁"]);

    let m3 = LeanModuleName::parse("Demo.core_α₁").unwrap();
    assert_eq!(m3.segments(), &["Demo", "core_α₁"]);

    let d1 = LeanDeclName::parse("Foo.«a.b».bar'").unwrap();
    assert_eq!(d1.segments(), &["Foo", "a.b", "bar'"]);

    let d2 = LeanDeclName::parse("Demo.f′.decide!.find?").unwrap();
    assert_eq!(d2.segments(), &["Demo", "f′", "decide!", "find?"]);

    let d3 = LeanDeclName::parse("ℕ.ℝ.add_comm").unwrap();
    assert_eq!(d3.segments(), &["ℕ", "ℝ", "add_comm"]);
}

#[test]
fn lean_validation_rejects_adversarial_injection_and_traversal() {
    let bad_modules = [
        "",
        ".Foo",
        "Foo.",
        "Foo..Bar",
        "1Foo",
        "Foo.2Bar",
        "«../evil»",
        "«a/b»",
        "«a\\b»",
        "«a.b»",
        "«.hidden»",
        "«»",
        "«a«b»",
        "«unclosed",
        "«a»b",
        "a«b»",
        "Init\n#eval 1",
        "Foo\rBar",
        "Foo\tBar",
        "Foo\0Bar",
        "Foo\x7fBar",
        "Foo Bar",
        "Foo\"Bar",
        "Foo;Bar",
    ];
    for bad in bad_modules {
        let err = LeanModuleName::parse(bad).unwrap_err();
        assert_eq!(err.status, 400, "module {bad:?} must be rejected with 400");
        assert_eq!(err.blame, Blame::Client);
    }

    let bad_decls = [
        "",
        ".Foo",
        "Foo.",
        "Foo..Bar",
        "1Foo",
        "Init\n#eval 1",
        "Foo\rBar",
        "Foo\0Bar",
        "Foo\"Bar",
        "«»",
        "«a«b»",
        "«a»b",
        "Foo Bar",
    ];
    for bad in bad_decls {
        let err = LeanDeclName::parse(bad).unwrap_err();
        assert_eq!(err.status, 400, "decl {bad:?} must be rejected with 400");
    }

    let warm = validate_warm_imports(&[
        "Init".to_owned(),
        "Mathlib.Data.Nat.Basic".to_owned(),
        "Init".to_owned(),
    ])
    .unwrap();
    assert_eq!(warm.len(), 2);
    assert_eq!(warm[0].as_str(), "Init");
    assert_eq!(warm[1].as_str(), "Mathlib.Data.Nat.Basic");

    let err = validate_warm_imports(&["Init".to_owned(), "Init\n#eval IO.println 1".to_owned()])
        .unwrap_err();
    assert_eq!(err.status, 400);
}
