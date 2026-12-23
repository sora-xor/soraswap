#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the compact outer object in BodyCodec to the signed request path.

Read source only. The existing budget and detached signing checks cover the
browser builders, stage order, exact dictionary values and callback wiring.
"""
from __future__ import annotations

import ast
import json
import re

import check_canonical_request as canonical
from check_privacy import assigned, calls, function, only, same

CONSOLE = canonical.CONSOLE
SHELL = CONSOLE.with_name("current_torii_contract.py")
MODEL = canonical.LEAN.with_name("BodyCodec.lean")


def field_names(console: str, shell: str) -> list[str]:
    # The shell accepts the browser schema plus an optional alias selector.
    validate = function(ast.parse(shell), "_validate_request")
    branch = only((s for s in validate.body if isinstance(s, ast.If)
                   and same(s.test, 'command == "call"')), "contract call schema")
    schema = only(calls(branch, "_require_exact_fields"), "exact call fields")
    required, optional = (
        ast.literal_eval(only((kw.value for kw in schema.keywords if kw.arg == name), name))
        for name in ("required", "optional")
    )
    if not isinstance(required, set) or not isinstance(optional, set) or required & optional:
        raise ValueError("expected disjoint sets of literal call fields")

    submit = assigned(function(ast.parse(console), "execute_detached_contract_call"),
                      "submission_request")
    if not (isinstance(submit, ast.Dict) and submit.keys and submit.keys[0] is None
            and same(submit.values[0], "request_payload")
            and all(isinstance(k, ast.Constant) for k in submit.keys[1:])):
        raise ValueError("expected one request expansion followed by literal overwrites")
    extra = [k.value for k in submit.keys[1:]]
    if (len(extra) != len(set(extra)) or not all(isinstance(k, str) and k.isascii()
                                                for k in [*extra, *required, *optional])):
        raise ValueError("expected unique ASCII submission names")
    if set(extra) & (required | optional) != {"fee_payment"}:
        raise ValueError("only the quoted fee may replace a preparation field")
    return sorted(required | optional | set(extra))


def check(console: str, shell: str, model: str) -> None:
    # This checks ensure_ascii=False, sort_keys=True, compact separators,
    # UTF-8, and the same encoded bytes reaching the signer and HTTP opener.
    canonical.check(canonical.AUTH.read_text(), console, canonical.LEAN.read_text())
    keys = field_names(console, shell)
    # Submission.Fields stores numbers and nested values as rendered JSON.
    raw = ["creation_time_ms", "fee_payment", "payload", "transaction_ttl_ms"]
    expected = f"""def keys := {json.dumps(keys)}

def raw (k : String) := {json.dumps(raw)}.contains k"""
    actual = only(re.findall(r"^def keys\b.*?(?=^def Valid\b)", model, re.M | re.S),
                  "Lean body schema")
    if actual.split() != expected.split():
        raise ValueError("review the sorted call field names and JSON value types in BodyCodec")


if __name__ == "__main__":
    check(*(path.read_text() for path in (CONSOLE, SHELL, MODEL)))
    print("Checked detached call field order, value types and signed body handoff")
