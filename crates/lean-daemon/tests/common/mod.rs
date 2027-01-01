#![allow(dead_code)]

use axum::body::Body;
use axum::http::{Request, StatusCode};
use http_body_util::BodyExt;
use lean_daemon::config::ProjectSpec;
use lean_kernel::types::LayerName;
use serde_json::{Value, json};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use tower::ServiceExt;

/// Write a tiny self-contained Python 3 mock Lean 4 LSP server supporting:
/// initialize, initialized, didOpen, didChange, didClose, waitForDiagnostics,
/// publishDiagnostics (including error triggers on `ERROR_LINE` / `SETUP_FAIL`),
/// $/lean/plainGoal, textDocument/hover, textDocument/definition, didChangeWatchedFiles, shutdown.
pub fn write_mock_lsp_script(dir: &Path) -> PathBuf {
    let script = dir.join("mock_lsp.py");
    let code = r#"#!/usr/bin/env python3
import json, os, sys, time

docs = {}

def send(obj):
    raw = json.dumps(obj).encode("utf-8")
    sys.stdout.buffer.write(f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii") + raw)
    sys.stdout.buffer.flush()

def read_msg():
    hdr = b""
    while b"\r\n\r\n" not in hdr:
        ch = sys.stdin.buffer.read(1)
        if not ch:
            return None
        hdr += ch
    length = 0
    for line in hdr.split(b"\r\n"):
        if line.lower().startswith(b"content-length:"):
            length = int(line.split(b":", 1)[1].strip())
    body = b""
    while len(body) < length:
        chunk = sys.stdin.buffer.read(length - len(body))
        if not chunk:
            return None
        body += chunk
    return json.loads(body.decode("utf-8"))

while True:
    msg = read_msg()
    if msg is None:
        break
    method = msg.get("method")
    req_id = msg.get("id")
    params = msg.get("params") or {}

    if method == "initialize":
        send({"jsonrpc": "2.0", "id": req_id, "result": {"capabilities": {"textDocumentSync": 2}}})
    elif method == "shutdown":
        send({"jsonrpc": "2.0", "id": req_id, "result": None})
    elif method == "exit":
        break
    elif method == "textDocument/didOpen":
        td = params["textDocument"]
        docs[td["uri"]] = {"version": td["version"], "text": td["text"]}
    elif method == "textDocument/didChange":
        td = params["textDocument"]
        uri = td["uri"]
        cur = docs.get(uri, {"version": 0, "text": ""})
        cur["version"] = td["version"]
        for ch in params.get("contentChanges", []):
            if "range" not in ch or ch["range"] is None:
                cur["text"] = ch["text"]
            else:
                lines = cur["text"].splitlines(keepends=True)
                sl = ch["range"]["start"]["line"]
                cur["text"] = "".join(lines[:sl]) + ch["text"]
        docs[uri] = cur
    elif method == "textDocument/didClose":
        docs.pop(params["textDocument"]["uri"], None)
    elif method == "textDocument/waitForDiagnostics":
        uri = params["uri"]
        doc = docs.get(uri, {"version": 1, "text": ""})
        diags = []
        for idx, ln in enumerate(doc["text"].splitlines()):
            if "SLEEP_MS=" in ln:
                try:
                    ms = int(ln.split("SLEEP_MS=", 1)[1].split()[0])
                    time.sleep(ms / 1000.0)
                except Exception:
                    pass
            if "ERROR_LINE" in ln:
                diags.append({
                    "range": {"start": {"line": idx, "character": 0}, "end": {"line": idx, "character": 5}},
                    "severity": 1,
                    "message": f"mock error on line {idx + 1}",
                })
                # Emit a duplicate diagnostic on the same line to verify error_goals line deduplication!
                diags.append({
                    "range": {"start": {"line": idx, "character": 6}, "end": {"line": idx, "character": 10}},
                    "severity": 1,
                    "message": f"duplicate error on line {idx + 1}",
                })
            elif "SETUP_FAIL" in ln:
                diags.append({
                    "range": {"start": {"line": idx, "character": 0}, "end": {"line": idx, "character": 5}},
                    "severity": 1,
                    "message": "lake setup-file failed: invalid header",
                })
            elif "WARN_LINE" in ln:
                diags.append({
                    "range": {"start": {"line": idx, "character": 0}, "end": {"line": idx, "character": 4}},
                    "severity": 2,
                    "message": "mock warning",
                })
        send({
            "jsonrpc": "2.0",
            "method": "textDocument/publishDiagnostics",
            "params": {"uri": uri, "version": doc["version"], "diagnostics": diags},
        })
        send({"jsonrpc": "2.0", "id": req_id, "result": None})
    elif method == "$/lean/plainGoal":
        pos = params["position"]
        send({"jsonrpc": "2.0", "id": req_id, "result": {"goals": [f"⊢ goal@{pos['line']+1}:{pos['character']+1}"]}})
    elif method == "textDocument/hover":
        pos = params["position"]
        send({
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "contents": {"kind": "markdown", "value": "```lean\nNat : Type\n```"},
                "range": {"start": pos, "end": {"line": pos["line"], "character": pos["character"] + 3}},
            },
        })
    elif method == "textDocument/definition":
        uri = params["textDocument"]["uri"]
        doc = docs.get(uri, {"text": ""})
        # If the source mentions ESCAPE_DEF, return /etc/passwd to verify allowed_roots blocks it!
        if "ESCAPE_DEF" in doc["text"]:
            target = "file:///etc/passwd"
        else:
            target = uri
        send({
            "jsonrpc": "2.0",
            "id": req_id,
            "result": [{
                "uri": target,
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 7}},
            }],
        })
    elif req_id is not None:
        send({"jsonrpc": "2.0", "id": req_id, "result": None})
"#;
    fs::write(&script, code).unwrap();
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
    script
}

pub fn write_fake_lake_bin(tc_dir: &Path) {
    let bin_dir = tc_dir.join("bin");
    fs::create_dir_all(&bin_dir).unwrap();
    let lake = bin_dir.join("lake");
    let script = r#"#!/bin/sh
if [ "$1" = "--old" ]; then shift; fi
if [ "$1" = "build" ]; then
  if [ "$FAKE_BUILD_SLEEP" != "" ]; then
    sleep "$FAKE_BUILD_SLEEP"
  fi
  echo "fake lake build ok: $*"
  exit 0
fi
if [ "$1" = "env" ] && [ "$2" = "lean" ]; then
  if [ "$3" != "--stdin" ]; then
    echo "expected --stdin, got $3" >&2
    exit 2
  fi
  # Drain stdin to verify driver script is piped via --stdin.
  cat >/dev/null
  echo 'AXIOMS_JSON:{"Demo.thm":{"found":true,"axioms":["propext"]}}'
  exit 0
fi
exit 0
"#;
    fs::write(&lake, script).unwrap();
    fs::set_permissions(&lake, fs::Permissions::from_mode(0o755)).unwrap();
}

pub fn setup_test_project(tmp: &Path, name: &str, tc_dir: &Path) -> ProjectSpec {
    let proj_dir = tmp.join(name);
    fs::create_dir_all(proj_dir.join(".lake/packages/dep")).unwrap();
    fs::create_dir_all(proj_dir.join(".lake/build/lib/lean")).unwrap();
    fs::create_dir_all(proj_dir.join(".lake/config")).unwrap();
    fs::write(
        proj_dir.join("lean-toolchain"),
        "leanprover/lean4:v4.37.0\n",
    )
    .unwrap();
    fs::write(
        proj_dir.join("lakefile.toml"),
        format!("name = \"{name}\"\n"),
    )
    .unwrap();
    fs::write(
        proj_dir.join("BaseMod.lean"),
        "theorem base_ok : True := trivial\n",
    )
    .unwrap();
    ProjectSpec {
        name: LayerName::parse(name).unwrap(),
        path: fs::canonicalize(&proj_dir).unwrap(),
        toolchain: "v4.37.0".to_owned(),
        toolchain_dir: fs::canonicalize(tc_dir).unwrap(),
        promoted: false,
        parent_project: None,
    }
}

pub async fn send_req(app: &axum::Router, req: Request<Body>) -> (StatusCode, Value) {
    let resp = app.clone().oneshot(req).await.unwrap();
    let status = resp.status();
    let bytes = resp.into_body().collect().await.unwrap().to_bytes();
    let json_val = serde_json::from_slice(&bytes).unwrap_or_else(|_| json!({}));
    (status, json_val)
}
