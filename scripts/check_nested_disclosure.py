#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind both browser POST credential rejections and payload handoffs to Lean.

The independent privacy, detached signing and body codec checks cover the
key inventory, signing dictionary and proxy. This check follows the parsed
object up to the existing estimated-call projection.
"""
from __future__ import annotations

import ast
import json
import re

from check_call_budget import CONSOLE, TRADER, browser_call
from check_canonical_request import block
from check_privacy import (
    OUTPUT, ROOT, assigned, check_js_key_policy, check_key_policy, function, only, same, same_target,
)

MODEL = OUTPUT.with_name("NestedDisclosure.lean")


def handler(module: ast.Module, *, trader: bool):
    fn = function(module, "do_POST")
    prefix = "contract_console." if trader else ""
    checker = "contract_console.explicit_sensitive_key_error" if trader else "self.reject_explicit_sensitive_key"
    start = 2 if trader else 3
    if fn.decorator_list or len(fn.body) <= start or not isinstance(fn.body[start], ast.Try):
        raise ValueError("unexpected POST request parser")
    extra = "" if trader else """
        if parsed.path == "/api/bridge/inspect":
            self.handle_bridge_inspect()
            return"""
    paths = '{"/api/view", "/api/view/batch", "/api/call", "/api/launchpad/allocation"}' if trader else (
        '{"/api/view", "/api/call"}')
    block("browser POST routes", fn.body[:start], f"""
        parsed = urllib.parse.urlparse(self.path){extra}
        if parsed.path not in {paths}:
            {prefix}json_response(self, HTTPStatus.NOT_FOUND, {{"ok": False, "error": "unknown API path"}})
            return
    """)
    # The guard must run on every parsed object before any branch can
    # resolve a signer, access a payload, or dispatch a request.
    block("parsed POST credential rejection", fn.body[start:start+3], f"""
        try:
            body = {prefix}parse_request_body(self)
        except ValueError as exc:
            {prefix}json_response(self, HTTPStatus.BAD_REQUEST, {{"ok": False, "error": str(exc)}})
            return
        sensitive_key_error = {checker}(body)
        if sensitive_key_error:
            {prefix}json_response(self, HTTPStatus.BAD_REQUEST, {{"ok": False, "error": sensitive_key_error}})
            return
    """)
    end = only((i for i, s in enumerate(fn.body) if same_target(s, "estimate_gas")), "gas selection")
    # Exclude branches that unconditionally leave do_POST on other routes.
    before_estimate = []
    for s in fn.body[start+3:end]:
        if trader and isinstance(s, ast.If) and any(
            same(s.test, f"parsed.path == '{path}'")
            for path in ("/api/launchpad/allocation", "/api/view/batch")
        ):
            if s.orelse or not isinstance(s.body[-1], ast.Return):
                raise ValueError("unexpected alternate POST route")
            continue
        if any(isinstance(n, ast.Name) and n.id == "body" for n in ast.walk(s)):
            before_estimate.append(s)
    block("browser selector reads after credential gate", before_estimate, """
        environment = body.get("environment", "")
        contract_address = str(body.get("contract_address") or "").strip()
        entrypoint = str(body.get("entrypoint") or "").strip()
        authority = body.get("authority", signer.authority)
    """)
    browser_call(module, trader=trader)


def check(console: str, trader: str, model: str):
    module = ast.parse(console)
    common = CONSOLE.with_name("common.sh").read_text().split("soraswap_redact_sensitive_text() {", 1)[1]
    evidence = ast.parse(common.split("python3 -c '", 1)[1].split("\n' ", 1)[0])
    check_key_policy(module, evidence)
    keys = sorted(ast.literal_eval(assigned(module, "SENSITIVE_REQUEST_KEYS")))
    if f"def requestKeys : List String :=\n  {json.dumps(keys)}\n" not in OUTPUT.read_text():
        raise ValueError("review the parsed request credential names")
    error = ast.literal_eval(assigned(module, "EXPLICIT_SENSITIVE_KEY_ERROR"))
    if not isinstance(error, str) or not error:
        raise ValueError("the credential error must stop browser submission")
    explicit = function(module, "explicit_sensitive_key_error")
    wrapper = function(module, "reject_explicit_sensitive_key")
    if explicit.decorator_list or wrapper.decorator_list:
        raise ValueError("review decorated credential gate")
    block("credential failure", explicit.body, """
        if contains_sensitive_request_value(body):
            return EXPLICIT_SENSITIVE_KEY_ERROR
        return None
    """)
    block("console credential wrapper", wrapper.body, """
        return explicit_sensitive_key_error(body)
    """)
    handler(module, trader=False)
    handler(ast.parse(trader), trader=True)
    for directory in ("contract_console", "trader"):
        check_js_key_policy((ROOT / "ui" / directory / "app.js").read_text())

    for name, expected in (
        ("classify", "def classify (lower : Lower) (key : String) := FieldNames.project (lower key)"),
        ("selected", """def selected (fields : Fields) :=
            (fields.lookup "payload").filter (fun value => value != .null)"""),
        ("dispatch", """def dispatch (lower : Lower) (fields : Fields) (i : Input c) :=
            if reject (request lower fields) then none else i.send"""),
    ):
        actual = only(re.findall(rf"^def {name}\b.*?(?=\n\n)", model, re.M | re.S), name)
        if actual.split() != expected.split():
            raise ValueError(f"unexpected Lean projection of {name}")


if __name__ == "__main__":
    check(*(path.read_text() for path in (CONSOLE, TRADER, MODEL)))
    print("Checked both browser POST credential gates and the estimated-call payload handoff")
