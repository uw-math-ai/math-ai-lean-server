use lean_kernel::axioms::{
    AXIOMS_JSON_PREFIX, AxiomEntry, parse_axioms_output, render_axioms_driver,
};
use lean_kernel::imports::{
    IR_ARTIFACT_SUFFIXES, LIB_ARTIFACT_SUFFIXES, LakeLibSpec, artifact_relpaths_for_module,
    compute_reverse_import_closure, extract_import_header_sha256, extract_lean_imports,
    find_shared_slot_lib_root, module_to_rel_stem, parse_lakefile_libs, parse_lakefile_src_dirs,
    parse_lean_header, relpath_to_module, strip_lean_comments_and_strings,
};
use lean_kernel::types::Blame;
use lean_kernel::validation::{LeanDeclName, LeanModuleName};
use std::collections::BTreeMap;

#[test]
fn strip_comments_and_extract_header_only_imports() {
    let src = r#"
/-! Module doc with nested /- comment import Fake.Nested -/ -/
-- import Fake.LineComment
module
prelude
public import Foo.Bar Foo.Baz
private meta import all Quux.α₁
import Foo.Bar -- duplicate should be deduplicated

def s := "import Fake.InString\n\"still string\""

theorem t : True := by
  -- import Fake.AfterHeader
  trivial
import Fake.BodyImport
"#;
    let stripped = strip_lean_comments_and_strings(src);
    assert!(!stripped.contains("Fake.Nested"));
    assert!(!stripped.contains("Fake.LineComment"));
    assert!(!stripped.contains("Fake.InString"));
    assert_eq!(stripped.lines().count(), src.lines().count());

    let imports = extract_lean_imports(src);
    assert_eq!(imports, vec!["Foo.Bar", "Foo.Baz", "Quux.α₁"]);

    let h1 =
        extract_import_header_sha256("import Mathlib\n-- comment\ntheorem a : True := trivial");
    let h2 = extract_import_header_sha256("import Mathlib\n\ntheorem b : 1 = 1 := rfl");
    let h3 = extract_import_header_sha256("public import Mathlib\ntheorem b : 1 = 1 := rfl");
    assert_eq!(h1, h2);
    assert_ne!(h1, h3);
}

#[test]
fn parse_lakefile_src_dirs_and_relpath_mapping() {
    let toml = r#"
name = "demo"
# srcDir = "ignored_comment"
srcDir = "./src/"

[[lean_lib]]
name = "Extra"
srcDir = "extra/lean"
"#;
    let lean = r#"
/- srcDir := "ignored_block" -/
lean_lib Demo where
  srcDir := "src"
  -- srcDir := "ignored_line"
lean_lib Bad where
  srcDir := "../escape"
"#;
    let dirs = parse_lakefile_src_dirs(Some(toml), Some(lean));
    assert_eq!(dirs, vec!["src", "extra/lean", ""]);
    assert_eq!(parse_lakefile_src_dirs(None, None), vec![""]);

    assert_eq!(
        relpath_to_module("src/Foo/Bar.lean", &dirs).as_deref(),
        Some("Foo.Bar")
    );
    assert_eq!(
        relpath_to_module("extra/lean/Baz/Qux.lean", &dirs).as_deref(),
        Some("Baz.Qux")
    );
    assert_eq!(
        relpath_to_module("RootMod.lean", &dirs).as_deref(),
        Some("RootMod")
    );
    assert_eq!(module_to_rel_stem("Foo.Bar.Baz"), "Foo/Bar/Baz");
    assert_eq!(module_to_rel_stem("Foo.«Bar Baz».Qux"), "Foo/Bar Baz/Qux");
}

#[test]
fn reverse_import_closure_kahn_topological_order_and_artifacts() {
    // Diamond DAG:
    //   A <- B, A <- C, B <- D, C <- D, unrelated E
    let mut module_imports = BTreeMap::new();
    module_imports.insert("A".into(), vec!["Init".into()]);
    module_imports.insert("B".into(), vec!["A".into()]);
    module_imports.insert("C".into(), vec!["A".into()]);
    module_imports.insert("D".into(), vec!["B".into(), "C".into()]);
    module_imports.insert("E".into(), vec!["Init".into()]);

    let mut mod_to_file = BTreeMap::new();
    for m in ["A", "B", "C", "D", "E"] {
        mod_to_file.insert(m.into(), format!("src/{m}.lean"));
    }

    let dirs = vec!["src".into(), "".into()];
    let closure = compute_reverse_import_closure(
        &module_imports,
        &mod_to_file,
        &["src/A.lean".into()],
        &dirs,
    );
    assert_eq!(closure.changed_modules, vec!["A"]);
    // Deterministic Kahn order: A before B & C (B < C lex), both before D!
    assert_eq!(closure.affected_modules, vec!["A", "B", "C", "D"]);
    assert_eq!(
        closure.affected_files,
        vec!["src/A.lean", "src/B.lean", "src/C.lean", "src/D.lean"]
    );

    let artifacts = artifact_relpaths_for_module("Foo.Bar");
    assert_eq!(
        artifacts.len(),
        LIB_ARTIFACT_SUFFIXES.len() * 2 + IR_ARTIFACT_SUFFIXES.len()
    );
    assert!(artifacts.contains(&".lake/build/lib/lean/Foo/Bar.olean.private".to_owned()));
    assert!(artifacts.contains(&".lake/build/lib/lean/Foo/Bar.olean.server".to_owned()));
    assert!(artifacts.contains(&".lake/build/lib/Foo/Bar.ilean".to_owned()));
    assert!(artifacts.contains(&".lake/build/ir/Foo/Bar.c".to_owned()));
    assert!(artifacts.contains(&".lake/build/ir/Foo/Bar.c.o.export".to_owned()));
    assert!(artifacts.contains(&".lake/build/ir/Foo/Bar.c.o.noexport".to_owned()));
    assert!(artifacts.contains(&".lake/build/ir/Foo/Bar.ir".to_owned()));
    assert!(artifacts.contains(&".lake/build/ir/Foo/Bar.ir.sig".to_owned()));
    assert!(artifacts.contains(&".lake/build/ir/Foo/Bar.ir.hash".to_owned()));
    assert!(artifacts.contains(&".lake/build/ir/Foo/Bar.irsetup.json".to_owned()));
    assert!(artifacts.contains(&".lake/build/ir/Foo/Bar.setup.json".to_owned()));
}

#[test]
fn axioms_driver_renderer_and_policy_free_parser() {
    let module = LeanModuleName::parse("Demo.Core_α₁").unwrap();
    let d1 = LeanDeclName::parse("Demo.Core_α₁.t₁").unwrap();
    let d2 = LeanDeclName::parse("Foo.«a.b».bar'").unwrap();
    let d3 = LeanDeclName::parse("Demo.missing").unwrap();

    let driver = render_axioms_driver(&module, &[d1.clone(), d2.clone(), d3.clone()]);
    assert!(driver.contains("Lean.importModules"));
    assert!(driver.contains("Lean.collectAxioms"));
    assert!(driver.contains("(Name.str (Name.str Name.anonymous \"Demo\") \"Core_α₁\")"));
    assert!(
        driver.contains("(Name.str (Name.str (Name.str Name.anonymous \"Foo\") \"a.b\") \"bar'\")")
    );
    assert!(driver.contains(AXIOMS_JSON_PREFIX));

    let stdout = format!(
        "warning: some lean note\n{AXIOMS_JSON_PREFIX}{{\"Demo.Core_α₁.t₁\":{{\"found\":true,\"axioms\":[\"propext\",\"Classical.choice\"]}},\"Foo.«a.b».bar'\":{{\"found\":true,\"axioms\":[\"sorryAx\"]}}}}"
    );
    let parsed = parse_axioms_output(
        &stdout,
        &[d1.clone(), d2.clone(), d3.clone()],
        module.as_str(),
    )
    .unwrap();

    assert_eq!(
        parsed.get("Demo.Core_α₁.t₁"),
        Some(&AxiomEntry {
            found: true,
            axioms: vec!["propext".into(), "Classical.choice".into()],
        })
    );
    // Strictly policy-free: sorryAx is reported raw without opinionated flags!
    assert_eq!(
        parsed.get("Foo.«a.b».bar'"),
        Some(&AxiomEntry {
            found: true,
            axioms: vec!["sorryAx".into()],
        })
    );
    assert_eq!(
        parsed.get("Demo.missing"),
        Some(&AxiomEntry {
            found: false,
            axioms: vec![],
        })
    );

    // Invalid JSON after prefix returns 500 axioms_parse_error attributed to Blame::Lean.
    let err = parse_axioms_output(
        "AXIOMS_JSON:{not json",
        std::slice::from_ref(&d1),
        module.as_str(),
    )
    .unwrap_err();
    assert_eq!(err.status, 500);
    assert_eq!(err.code, "axioms_parse_error");
    assert_eq!(err.blame, Blame::Lean);

    // Empty stdout returns 500 axioms_parse_error.
    assert_eq!(
        parse_axioms_output("", std::slice::from_ref(&d1), module.as_str())
            .unwrap_err()
            .code,
        "axioms_parse_error"
    );

    // Fallback bare JSON object and legacy list/ok shapes parse cleanly.
    let fallback_out = "{\"Demo.Core_α₁.t₁\":[\"propext\"]}";
    let parsed_fb = parse_axioms_output(fallback_out, &[d1], module.as_str()).unwrap();
    assert_eq!(
        parsed_fb.get("Demo.Core_α₁.t₁"),
        Some(&AxiomEntry {
            found: true,
            axioms: vec!["propext".into()],
        })
    );
}

#[test]
fn reverse_import_closure_handles_cycles_defensively() {
    let mut module_imports = BTreeMap::new();
    module_imports.insert("A".into(), vec!["B".into()]);
    module_imports.insert("B".into(), vec!["A".into()]);
    let mod_to_file =
        BTreeMap::from([("A".into(), "A.lean".into()), ("B".into(), "B.lean".into())]);
    let closure = compute_reverse_import_closure(&module_imports, &mod_to_file, &["A".into()], &[]);
    assert_eq!(closure.affected_modules, vec!["A", "B"]);
    assert_eq!(closure.affected_files, vec!["A.lean", "B.lean"]);
}

#[test]
fn p0_1_parse_lakefile_libs_shared_slot_matching_and_malformed_header_guard() {
    // 1. lakefile.toml parsing: default lib, explicit Glob.submodules (.+), explicit Glob.one, srcDir inheritance.
    let toml = r#"
name = "demo"
srcDir = "src"

[[lean_lib]]
name = "DefaultLib"

[[lean_lib]]
name = "SubOnly"
roots = ["P2M.Sol"]
globs = ["P2M.Sol.+"]

[[lean_lib]]
name = "SingleMod"
srcDir = "."
globs = ["SingleMod"]

[[lean_lib]]
name = "CFSG"
srcDir = ""
globs = ["CFSG.*"]
"#;
    let libs = parse_lakefile_libs(toml);
    assert_eq!(libs.len(), 4);
    assert_eq!(
        libs[0],
        LakeLibSpec {
            name: "DefaultLib".into(),
            src_dir: "src".into(),
            roots: vec!["DefaultLib".into()],
            globs: vec!["DefaultLib.*".into()],
        }
    );
    assert_eq!(
        find_shared_slot_lib_root("src/DefaultLib/A.lean", &libs).as_deref(),
        Some("src/DefaultLib")
    );
    assert_eq!(
        find_shared_slot_lib_root("src/P2M/Sol/Prob1.lean", &libs).as_deref(),
        Some("src/P2M/Sol")
    );
    // Strict `Glob.submodules` (.+) does NOT match the root module itself!
    assert_eq!(find_shared_slot_lib_root("src/P2M/Sol.lean", &libs), None);
    // Single-module `Glob.one` MUST return None (forces WorkspaceDedicated)!
    assert_eq!(find_shared_slot_lib_root("SingleMod.lean", &libs), None);
    assert_eq!(
        find_shared_slot_lib_root("SingleMod/Child.lean", &libs),
        None
    );
    // Explicit `Glob.andSubmodules` (.*) matches root and submodules.
    assert_eq!(
        find_shared_slot_lib_root("CFSG/Basic.lean", &libs).as_deref(),
        Some("CFSG")
    );
    // Root-level file matching no lean_lib MUST return None!
    assert_eq!(find_shared_slot_lib_root("Scratch.lean", &libs), None);
    assert_eq!(
        find_shared_slot_lib_root("Unmatched/File.lean", &libs),
        None
    );

    // 2. lakefile.lean parsing: package srcDir, Glob.submodules, Glob.andSubmodules, Glob.one.
    let lean = r#"
import Lake
open Lake DSL

package demo where
  srcDir := "lean"

@[default_target]
lean_lib Foo where
  globs := #[.submodules `Foo]

lean_lib OneOnly where
  srcDir := ""
  globs := #[Glob.one `OneOnly]

lean_lib DefaultLeanLib
"#;
    let lean_libs = parse_lakefile_libs(lean);
    assert_eq!(lean_libs.len(), 3);
    assert_eq!(
        find_shared_slot_lib_root("lean/Foo/Bar.lean", &lean_libs).as_deref(),
        Some("lean/Foo")
    );
    assert_eq!(find_shared_slot_lib_root("lean/Foo.lean", &lean_libs), None);
    assert_eq!(find_shared_slot_lib_root("OneOnly.lean", &lean_libs), None);
    assert_eq!(
        find_shared_slot_lib_root("lean/DefaultLeanLib/Sub.lean", &lean_libs).as_deref(),
        Some("lean/DefaultLeanLib")
    );

    // 3. Header syntax guard: malformed import line sets `has_malformed_import = true`.
    let good = parse_lean_header("import Foo.Bar\npublic import Baz\ndef x := 1\n");
    assert!(!good.has_malformed_import);
    assert_eq!(good.imports, vec!["Foo.Bar", "Baz"]);

    for bad_src in [
        "import\nimport LocalMod\n",
        "import 123bad\nimport LocalMod\n",
        "public import Foo..Bar\nimport LocalMod\n",
        "private import ;\nimport LocalMod\n",
        "meta import Bad@Mod\nimport LocalMod\n",
    ] {
        let parsed = parse_lean_header(bad_src);
        assert!(
            parsed.has_malformed_import,
            "expected has_malformed_import=true for {bad_src:?}"
        );
    }

    // Normal body starting with `private def` must NOT trip `has_malformed_import`.
    let body_priv = parse_lean_header("import Foo\nprivate def helper := 1\n");
    assert!(!body_priv.has_malformed_import);

    // 4. P0-2: Verify Lean 4.33-4.36 suffixes are present in artifact tables.
    let arts = artifact_relpaths_for_module("Pkg.Bar");
    for expected in [
        ".lake/build/ir/Pkg/Bar.c.o.export.trace",
        ".lake/build/ir/Pkg/Bar.c.o.export.hash",
        ".lake/build/ir/Pkg/Bar.c.o.noexport.trace",
        ".lake/build/ir/Pkg/Bar.c.o.noexport.hash",
        ".lake/build/ir/Pkg/Bar.bc.o",
        ".lake/build/ir/Pkg/Bar.bc.o.hash",
        ".lake/build/ir/Pkg/Bar.bc.o.trace",
        ".lake/build/lib/lean/Pkg/Bar.olean.private.trace",
        ".lake/build/lib/lean/Pkg/Bar.olean.server.trace",
        ".lake/build/lib/lean/Pkg/Bar.ir.trace",
        ".lake/build/lib/lean/Pkg/Bar.setup.json.hash",
        ".lake/build/ir/Pkg/Bar.irsetup.json.trace",
        ".lake/build/ir/Pkg/Bar.irsetup.json.hash",
        ".lake/build/lib/lean/Pkg/Bar.extra",
        ".lake/build/lib/lean/Pkg/Bar.log",
    ] {
        assert!(
            arts.contains(&expected.to_owned()),
            "missing suffix {expected}"
        );
    }
}

#[test]
fn parse_lakefile_toml_inline_array_of_tables_cfsg_style() {
    let cfsg_toml = r#"
name = "cfsg"
defaultTargets = ["Certificates", "CFSG"]

lean_lib = [
  { name = "CFSG", globs = ["CFSG", "CFSG.+"], requiresModuleSystem = true },
  { name = "Certificates", requiresModuleSystem = true },
  { name = "SubSrc", srcDir = "extra/src", globs = ["SubSrc.*"] },
  { name = "Certificates.Data.CFSGNative", globs = ["Certificates.Data.CFSGNative", "Certificates.Data.CFSGNative.Th.Core"] },
]
"#;
    let libs = parse_lakefile_libs(cfsg_toml);
    assert_eq!(libs.len(), 4);
    assert_eq!(
        find_shared_slot_lib_root(
            "CFSG/ThirdParty/QiuzhenCFSG/FeitThompson/BenchWave2_0.lean",
            &libs
        )
        .as_deref(),
        Some("CFSG")
    );
    assert_eq!(
        find_shared_slot_lib_root("Certificates/Core.lean", &libs).as_deref(),
        Some("Certificates")
    );
    assert_eq!(
        find_shared_slot_lib_root("extra/src/SubSrc/Lemma.lean", &libs).as_deref(),
        Some("extra/src/SubSrc")
    );
    // Explicit Glob.one list must still return None (forces WorkspaceDedicated).
    assert_eq!(
        find_shared_slot_lib_root("Certificates/Data/CFSGNative/Th/Core.lean", &libs),
        None
    );

    let dirs = parse_lakefile_src_dirs(Some(cfsg_toml), None);
    assert!(dirs.contains(&"extra/src".to_owned()));
}
