#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pin the reviewed console substitutions and consumers without importing either application."""

import ast
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CONSOLE = ROOT / "scripts/serve_contract_console.py"
SHELL = ROOT / "scripts/current_torii_contract.py"
MODEL = ROOT / "formal/SoraSwap/DiagnosticText.lean"
POLICY = MODEL.with_name("PrivacySource.lean")

# Exact source of selected AST nodes. A change requires reviewing capture
# boundaries and replacement order against the executable Lean definitions.
GROUPS = {
    "patterns": (
        "LOCAL_RUNTIME_PATH_RE", "LOCAL_USER_PATH_RE",
        "SENSITIVE_DIAGNOSTIC_QUOTED_VALUE", "SENSITIVE_DIAGNOSTIC_FLAG_KEYS",
        "SENSITIVE_DIAGNOSTIC_FLAG_SKIP", "SENSITIVE_DIAGNOSTIC_FLAG_PATTERN",
        "SENSITIVE_DIAGNOSTIC_ASSIGNMENT_RE", "SENSITIVE_DIAGNOSTIC_CLI_FLAG_VALUE_RE",
        "SENSITIVE_DIAGNOSTIC_QUERY_VALUE_RE", "SENSITIVE_DIAGNOSTIC_AUTH_VALUE_RE",
    ),
    "callbacks": (
        "_normalized_request_key", "sensitive_request_key", "warning_path_name",
        "redact_local_warning_paths",
        "redact_diagnostic_text",
    ),
    "health": ("public_preflight_health_diagnostic_issues",),
    "transport": ("PUBLIC_FAILURE_CODES", "_successful_response"),
    "admission": ("_closed_json_object", "_read_request", "_require_exact_fields",
                  "_validate_request", "_validate_shape", "main"),
}
REVIEWED = {
    "patterns": "7b9c130b33836f340e4973c38feeca021765b952cb9dce78f8f0fa6a2c7e25bf",
    "callbacks": "d1ebacddd0eb55dafd6698cc66d56d973e5027c2ac7e28f40e48176a92b06d2b",
    "health": "38dadbf16a051aa49ba5a0c2ea3198d48812c6b613391c5c601498191380f8c1",
    "transport": "59d0e089778908a95fd9002d505902c675425a41f0831545d85c4738d8a60cf6",
    "admission": "8794f948c05f64a68752b8ac4083f4726a278f3cd8da2c56e568e20a2f141020",
}
SHELL_EXIT = "489d65836813bc4419530ae024ee1428113f55673aa4d6ed35bf2577cb729c27"
LEAN_DEFINITIONS = "704ee0d5e0a4a84607668562b6896b133e294f4e92df91a1215c61b62d16ca6e"


def definitions(tree: ast.Module, source: str, names: tuple[str, ...]) -> str:
    lines = source.splitlines()
    selected = []
    for name in names:
        matches = [node for node in tree.body if (
            isinstance(node, ast.FunctionDef) and node.name == name
        ) or (
            isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name
                                                  for t in node.targets)
        )]
        if len(matches) != 1 or getattr(matches[0], "decorator_list", None):
            raise ValueError(f"expected a unique undecorated {name}")
        node = matches[0]
        selected.extend(lines[node.lineno - 1:node.end_lineno])
    return sha256("\n".join(selected).encode()).hexdigest()


def local_labels(app: ast.Module) -> set[str]:
    calls = [n for n in app.body if isinstance(n, ast.FunctionDef)
             and n.name == "execute_detached_contract_call"]
    if len(calls) != 1:
        raise ValueError("expected one detached signing flow")
    codes = []
    for n in ast.walk(calls[0]):
        if isinstance(n, ast.Dict):
            codes.extend(v for k, v in zip(n.keys, n.values)
                         if isinstance(k, ast.Constant) and k.value == "error_code")
        if isinstance(n, ast.Assign) and any(isinstance(t, ast.Subscript)
                and isinstance(t.slice, ast.Constant) and t.slice.value == "error_code" for t in n.targets):
            codes.append(n.value)
    if any(not isinstance(n, ast.Constant) or not isinstance(n.value, str) for n in codes):
        raise ValueError("review nonliteral detached failure label")
    return {n.value for n in codes}


def check(console: str, shell: str, model: str) -> None:
    app, transport = ast.parse(console), ast.parse(shell)
    for group, names in GROUPS.items():
        tree, source = (transport, shell) if group in {"transport", "admission"} else (app, console)
        if definitions(tree, source, names) != REVIEWED[group]:
            raise ValueError(f"review diagnostic {group} against DiagnosticText.lean")
    exit_path = ast.get_source_segment(shell, transport.body[-1])
    if not exit_path or sha256(exit_path.encode()).hexdigest() != SHELL_EXIT:
        raise ValueError("review shell error output and exit status")
    imports = sorted(n.module for n in ast.walk(transport) if isinstance(n, ast.ImportFrom)
                     for a in n.names if a.name == "redact_diagnostic_text" and not a.asname)
    if imports != ["scripts.serve_contract_console", "serve_contract_console"]:
        raise ValueError("review diagnostic helper imports")
    for tree, expected in ((app, 1), (transport, 2)):
        uses = [n for n in ast.walk(tree) if isinstance(n, ast.Name)
                and n.id == "redact_diagnostic_text"]
        if len(uses) != expected or any(not isinstance(n.ctx, ast.Load) for n in uses):
            raise ValueError("review additional diagnostic helper uses")
    keys = [n.value for n in app.body if isinstance(n, ast.Assign)
            and any(isinstance(t, ast.Name) and t.id == "SENSITIVE_REQUEST_KEYS" for t in n.targets)]
    if len(keys) != 1 or not isinstance(keys[0], ast.Set):
        raise ValueError("expected a literal diagnostic key policy")
    policy = json.dumps(sorted(ast.literal_eval(keys[0])))
    flags = [n.value for n in app.body if isinstance(n, ast.Assign)
             and any(isinstance(t, ast.Name) and t.id == "SENSITIVE_DIAGNOSTIC_FLAG_KEYS"
                     for t in n.targets)]
    if len(flags) != 1 or sorted(ast.literal_eval(flags[0])) != sorted(ast.literal_eval(keys[0])):
        raise ValueError("diagnostic CLI pattern must cover the entire classified policy")
    if f"def requestKeys : List String :=\n  {policy}\n" not in POLICY.read_text():
        raise ValueError("diagnostic classification differs from PrivacySource")
    bindings = [n for n in ast.walk(transport) if isinstance(n, ast.Name)
                and n.id == "PUBLIC_FAILURE_CODES" and not isinstance(n.ctx, ast.Load)]
    labels = [n.value for n in transport.body if isinstance(n, ast.Assign) and n.targets == bindings]
    if len(bindings) != 1 or len(labels) != 1 or not isinstance(labels[0], ast.Tuple):
        raise ValueError("expected a single literal diagnostic code allowlist")
    codes = ast.literal_eval(labels[0])
    if set(codes) != local_labels(app):
        raise ValueError("allowlist must match the local detached call failure labels")
    # Pin shared policy calls, exceptional keywords, pass order and clipping.
    lean = " ".join(re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S).split())
    for fragment in (
        'def order : List Pass := [.runtime,.localPath,.userinfo,.bearer,.assignment,.flag,.query]',
        'def strict : List String := ["secret", "mnemonic", "token", "password", "passphrase", "authorization"]',
        'if name == "authorization" && !key.toList.head?.any quoted && schemeWord value then false',
        'else if strict.contains name && !assigned then false else sensitive key',
        'String.ofList ((redact h x).toList.take 512)',
        '| none => "detached signing failed" | some x => clipped h x',
        f'def publicCodes : List String := {json.dumps(codes)}',
        '| some c => if publicCodes.contains c then some c else none | none => none',
        'match f.attempted with | some hash => if publicCode f.code == some "contract_call_submission_failed" '
        '&& !hasStatus then "Torii request failed. Check transaction " ++ hash ++ "." '
        'else response h f body | none => response h f body',
        '"preflight.latest.json health issue: " ++ redact h x',
    ):
        if lean.count(fragment) != 1:
            raise ValueError(f"unexpected Lean diagnostic projection at {fragment}")
    # Reject additional output or altered classifiers outside these fragments.
    declarations = re.findall(r"^(?:def|structure|inductive) [^\n]+(?:\n +[^\n]+)*", model, flags=re.M)
    if sha256("\n".join(declarations).encode()).hexdigest() != LEAN_DEFINITIONS:
        raise ValueError("review the Lean diagnostics definitions against both Python consumers")


if __name__ == "__main__":
    check(CONSOLE.read_text(), SHELL.read_text(), MODEL.read_text())
    print("Checked diagnostic regexes, replacement callbacks, health issues and shell error branches")
