//! Policy-free `Lean.collectAxioms` driver renderer and stdout parser (Lean 4.35–4.38 safe).

use crate::types::{ApiError, Blame};
use crate::validation::{LeanDeclName, LeanModuleName};
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};
use std::collections::BTreeMap;

/// Line prefix emitted by the rendered axioms driver before its compact JSON payload.
pub const AXIOMS_JSON_PREFIX: &str = "AXIOMS_JSON:";

/// Strictly policy-free kernel axiom report for a single declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AxiomEntry {
    pub found: bool,
    pub axioms: Vec<String>,
}

fn lean_name_expr(segments: &[String]) -> String {
    let mut expr = String::from("Name.anonymous");
    for seg in segments {
        let quoted = serde_json::to_string(seg).expect("String JSON serialization cannot fail");
        expr = format!("(Name.str {expr} {quoted})");
    }
    expr
}

/// Render a Lean 4.35–4.38 safe `Lean.importModules` + `Lean.collectAxioms` driver script.
///
/// Uses `serde_json::to_string` on every validated segment so Unicode identifiers and
/// `«...»` segments containing dots/symbols are safely encoded without Lean syntax injection.
pub fn render_axioms_driver(module: &LeanModuleName, decls: &[LeanDeclName]) -> String {
    let mod_expr = lean_name_expr(module.segments());
    let decl_items: Vec<String> = decls
        .iter()
        .map(|d| {
            let key_lit =
                serde_json::to_string(d.as_str()).expect("String JSON serialization cannot fail");
            let name_expr = lean_name_expr(d.segments());
            format!("({key_lit}, {name_expr})")
        })
        .collect();
    let decls_array = decl_items.join(", ");

    format!(
        "import Lean\n\
         open Lean\n\
         private def runAxiomsCheck : IO Unit := do\n  \
           initSearchPath (← findSysroot)\n  \
           let modName : Name := {mod_expr}\n  \
           let env ← Lean.importModules #[{{ module := modName }}] {{}} 0 (loadExts := false)\n  \
           let decls : Array (String × Name) := #[{decls_array}]\n  \
           let mut entries : List (String × Json) := []\n  \
           for (declStr, decl) in decls do\n    \
             if !env.contains decl then\n      \
               entries := entries ++ [(declStr, Json.mkObj [(\"found\", Json.bool false), (\"axioms\", Json.arr #[])])]\n    \
             else\n      \
               let coreCtx : Core.Context := {{ fileName := \"<axioms>\", fileMap := FileMap.ofString \"\" }}\n      \
               let coreState : Core.State := {{ env := env }}\n      \
               try\n        \
                 let (axioms, _) ← ((Lean.collectAxioms decl : CoreM (Array Name))).toIO coreCtx coreState\n        \
                 entries := entries ++ [(declStr, Json.mkObj [(\"found\", Json.bool true), (\"axioms\", Json.arr (Array.map (fun n => Json.str n.toString) axioms))])]\n      \
               catch _ =>\n        \
                 entries := entries ++ [(declStr, Json.mkObj [(\"found\", Json.bool false), (\"axioms\", Json.arr #[])])]\n  \
           IO.println (\"{AXIOMS_JSON_PREFIX}\" ++ (Json.mkObj entries).compress)\n\
         #eval runAxiomsCheck\n"
    )
}

fn parse_json_object(raw: &str) -> Option<Map<String, Value>> {
    serde_json::from_str::<Value>(raw)
        .ok()
        .and_then(|v| match v {
            Value::Object(map) => Some(map),
            _ => None,
        })
}

fn extract_axioms_vec(val: Option<&Value>, decl: &str) -> Result<Vec<String>, ApiError> {
    let Some(v) = val else {
        return Ok(Vec::new());
    };
    let Some(arr) = v.as_array() else {
        return Err(ApiError::new(
            500,
            "axioms_parse_error",
            Blame::Lean,
            false,
            format!("expected array of axiom names for declaration {decl:?}"),
        ));
    };
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let Some(s) = item.as_str() else {
            return Err(ApiError::new(
                500,
                "axioms_parse_error",
                Blame::Lean,
                false,
                format!("non-string axiom entry for declaration {decl:?}"),
            ));
        };
        out.push(s.to_owned());
    }
    Ok(out)
}

fn stdout_tail(stdout: &str, max_chars: usize) -> String {
    let chars: Vec<char> = stdout.chars().collect();
    if chars.len() <= max_chars {
        stdout.to_owned()
    } else {
        chars[chars.len() - max_chars..].iter().collect()
    }
}

/// Parse stdout emitted by [`render_axioms_driver`] into strictly policy-free [`AxiomEntry`] records.
pub fn parse_axioms_output(
    stdout: &str,
    requested: &[LeanDeclName],
    module: &str,
) -> Result<BTreeMap<String, AxiomEntry>, ApiError> {
    let mut payload: Option<Map<String, Value>> = None;
    let mut fallback: Option<Map<String, Value>> = None;

    for raw_line in stdout.lines().rev() {
        let line = raw_line.trim();
        if let Some(rest) = line.strip_prefix(AXIOMS_JSON_PREFIX) {
            payload = Some(parse_json_object(rest).ok_or_else(|| {
                ApiError::new(
                    500,
                    "axioms_parse_error",
                    Blame::Lean,
                    false,
                    "invalid JSON after AXIOMS_JSON prefix",
                )
                .with_details(json!({ "module": module }))
            })?);
            break;
        }
        if fallback.is_none() && line.starts_with('{') && line.ends_with('}') {
            fallback = parse_json_object(line);
        }
    }

    let obj = payload.or(fallback).ok_or_else(|| {
        ApiError::new(
            500,
            "axioms_parse_error",
            Blame::Lean,
            false,
            "failed to locate JSON axiom report in Lean output",
        )
        .with_details(json!({
            "module": module,
            "stdout_tail": stdout_tail(stdout, 500),
        }))
    })?;

    let mut out = BTreeMap::new();
    for decl in requested {
        let key = decl.as_str();
        let entry = match obj.get(key) {
            None => AxiomEntry {
                found: false,
                axioms: Vec::new(),
            },
            Some(Value::Array(_)) => AxiomEntry {
                found: true,
                axioms: extract_axioms_vec(obj.get(key), key)?,
            },
            Some(Value::Object(map)) => {
                let found = map
                    .get("found")
                    .and_then(Value::as_bool)
                    .or_else(|| map.get("ok").and_then(Value::as_bool))
                    .unwrap_or(false);
                let axioms = if found {
                    extract_axioms_vec(map.get("axioms"), key)?
                } else {
                    Vec::new()
                };
                AxiomEntry { found, axioms }
            }
            Some(_) => {
                return Err(ApiError::new(
                    500,
                    "axioms_parse_error",
                    Blame::Lean,
                    false,
                    format!("unexpected axiom entry shape for declaration {key:?}"),
                ));
            }
        };
        out.insert(key.to_owned(), entry);
    }

    Ok(out)
}
