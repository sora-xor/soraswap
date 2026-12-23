"""Offline controls for SoraSwap.DecodedReply with synthetic reply trees."""
from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import serve_contract_console as console


def quote(s):
    return json.dumps(s, ensure_ascii=False)


def option(s):
    return "none" if s is None else f"(some {quote(s)})"


class ObjectPairs(tuple):
    """Keep every object member in source order, distinct from JSON arrays."""


def tree(obj):
    if isinstance(obj, str):
        return f"(.text {quote(obj)})"
    tail = ".other"
    if isinstance(obj, (dict, ObjectPairs)):
        pairs = obj.items() if isinstance(obj, dict) else obj
        for name, value in reversed(pairs):
            tail = f"(.field {quote(name)} {tree(value)} {tail})"
    elif isinstance(obj, list):
        for value in reversed(obj):
            tail = f"(.item {tree(value)} {tail})"
    return tail


def evaluate(code):
    build_lean_modules("SoraSwap.DecodedReply")
    prelude = """
import Lean
import SoraSwap.DecodedReply
open SoraSwap SoraSwap.ResponseTokens SoraSwap.DecodedReply

def space (c : Char) := [9, 10, 13, 32, 160].contains c.toNat
"""
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=ROOT / "formal", input=prelude + code, text=True, capture_output=True, timeout=60,
    )
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return result.stdout


class DecodedReplyTest(unittest.TestCase):
    def test_kernel_controls(self):
        evaluate(r'''
def codec : Codecs := ⟨id, id, fun _ => "ZGVtbw=="⟩
def hs : Headers := [("X-Iroha-Nonce", "demo")]
def raw := "{\"code\":\"d\\u0065mo\"}"
def reply : Json := .field "code" (.text "demo") .other
example : suppressedReply codec none hs .null raw none = false := by decide +kernel
example : selected space reply none = ["demo"] := by decide +kernel
example : blocked codec none hs .null raw none reply = true := by decide +kernel
example : gate ["demo"] raw none reply = some true := by decide +kernel
example : gate [] raw none reply = some false := by decide +kernel

-- The source has a hidden value. Display preserves the original key order.
def duplicates : Json := .field "code" (.text "demo")
  (.field "x" (.text "second") (.field "code" (.text "safe") .other))
example : collapse duplicates =
    .field "code" (.text "safe") (.field "x" (.text "second") .other) := by decide +kernel
example : strings (pairTree duplicates) = ["code","demo","x","second","code","safe"] :=
  by decide +kernel
example : gate ["demo"] "" none (pairTree duplicates) = some true := by decide +kernel
example : gate ["demo"] "" none (collapse duplicates) = some false := by decide +kernel

-- The last object key is inspected before its value and earlier siblings.
def object : Json := .field "a" .other (.field "demo" (.text "b") .other)
example : scan (hit ["demo"]) 2 [object] = some true := by decide +kernel
example : scan (hit ["b"]) 2 [object] = none := by decide +kernel
example : scan (hit ["b"]) 3 [object] = some true := by decide +kernel
example : scan (hit ["b"]) 2 [.item (.text "a") (.item (.text "b") .other)] = some true :=
  by decide +kernel
-- Joining separate leaves is outside the single-copy guarantee.
def fragments : Json := .item (.text "de") (.item (.text "mo") .other)
example : gate ["demo"] "[\"de\",\"mo\"]" none fragments = some false := by decide +kernel
''')

    def test_scan_gate_and_copied_fields(self):
        # Use a third decoder representation independent of the scanner and
        # display helpers. Preserve object order, repeated names and array nesting.
        rows = [
            (r'{"code":"d\u0065mo"}', None, "demo"),
            (r'[{"n":[0,{"abc\u0064emo":false},null]}]', None, "demo"),
            (r'{"x":{"Y":"a\/b"}}', None, "a/b"),
            (r'{"error":{"error_code":" \u005aGVtbw== "}}', None, "demo"),
            (r'{"status":{"kind":"a\u00252Fb"}}', None, "a/b"),
            (r'{"tx_hash_hex":"\u00a0d\u0065mo \n"}', None, "demo"),
            (r'"\u0064emo"', None, "demo"),
            (r'{"error_code":"\u0064emo","error_code":"public"}', None, "demo"),
            (r'{"code":"safe","c\u006fde":"d\u0065mo"}', None, "demo"),
            (r'{"a":[{"x":"first","x":"d\u0065mo","b":0,"x":"last"}]}', None, "demo"),
            (r'{"a":[{"d\u0065mo":null}],"b":"ok","\u0061":false}', None, "demo"),
            (r'{"error":{"code":"d\u0065mo"},"status":{"kind":"old","x":null,"kind":"ok"},'
             r'"error":{"code":"safe"}}', None, "demo"),
            (r'{"tx_hash_hex":"x","status":{"kind":"old"},"code":"first","tx_hash_hex":" y ",'
             r'"c\u006fde":" final ","status":{"kind":" ready "}}', None, "demo"),
            (r'{"code":"d\u0065mo","code":"safe"}', None, None),
            (r'[{"":"v1","":"v2","k":[{},[]]},["x","v"],null]', None, "demo"),
            (r'{"code":"d\\u0065mo"}', None, "demo"),
            ('{"de":"mo"}', None, "demo"),
            ('{"code":"a", "error_code":"b", "error":{"code":"c"}}', None, "demo"),
            (r'{"code":"\t","error_code":23,"error":{"code":" nested ","error_code":"no"}}',
             None, "demo"),
            (r'{"error_code":" b ","error":{"code":"c"},"status":{"kind":" ok "},"tx_hash_hex":" x "}',
             "application/json", "demo"),
            ('{"Code":"demo","status":"absent","tx_hash_hex":false}', None, None),
            ('{"submitted":false,"nested":["雪",42,""],"status":{"kind":true}}', None, "demo"),
            ('{"x":1}', "text/demo", "demo"),
            ("bad_request invalid_lookup", None, "demo"),
            ("not JSON demo", None, "demo"),
            (r'failure d\u0065mo', None, "demo"),
            (r'{"error":{"code":"d\u0065mo', None, "demo"),
            (r'\ud800"\u0064emo"', None, "demo"),
            (r'bad \uD83D\ude80\u96Ea', None, "🚀雪"),
            ("ok", r'text/plain; error="d\u0065mo"', "demo"),
            ("ok", r'text/\u005aGVtbw==', "demo"),
            (r'd\\u0065mo', None, "demo"),
            (r'\u0064e', r'\u006do', "demo"),
            (r'\u0064emo', r'\u0064emo', None),
            ("", None, "demo"),
        ]
        inputs, expected = [], []
        for body, content_type, nonce in rows:
            headers = None if nonce is None else {"X-Iroha-Nonce": nonce}
            tokens = console._response_credential_tokens(None, None, headers)
            try:
                source = json.loads(body, object_pairs_hook=ObjectPairs)
            except json.JSONDecodeError:
                source = None
            scan_tree = console._credential_scan_tree(body)
            obj = console.decode_json_maybe(body)
            match = re.search(r"\b[a-z0-9]+(?:_[a-z0-9]+)+\b", body)
            fallback = match.group(0) if match else None
            inputs.append(f"({quote(sorted(tokens))}, {quote(body)}, {option(content_type)}, "
                          f"{tree(source)}, {tree(scan_tree)}, {tree(obj)}, {option(fallback)})")
            try:
                console.reject_upstream_credential_echo(body, basic_auth=None, request_payload=None,
                    canonical_headers=headers, content_type=content_type)
            except OSError as exc:
                self.assertIn("credential material", str(exc))
                denied = True
            else:
                denied = False
            fields = [console.extract_error_code(obj, body), console.extract_tx_hash_hex(obj),
                      console.extract_status_kind(obj)]
            expected.append([True, True, console._decoded_credential_echo(scan_tree, tokens), denied,
                             [s for s in fields if s]])
        out = evaluate("""
abbrev Row := List String × String × Option String × Json × Json × Json × Option String
def cases' : List Row := [""" + ",\n".join(inputs) + """]
def run (row : Row) :=
  let (ts, body, ct, source, expectedScan, expectedDisplay, fallback) := row
  let parsed := pairTree source
  let display := collapse source
  let scanned := scan (hit ts) (weight parsed) [parsed]
  let denied := wireGate ts body ct parsed
  Lean.Json.arr #[Lean.toJson (decide (parsed = expectedScan)),
    Lean.toJson (decide (display = expectedDisplay)), Lean.toJson scanned, Lean.toJson denied,
    Lean.toJson (selected space display fallback)]
#eval IO.println (Lean.toJson (cases'.map run)).compress
""")
        for row, answer, want in zip(rows, json.loads(out), expected, strict=True):
            with self.subTest(body=row[0]):
                self.assertEqual(answer, want)


if __name__ == "__main__":
    unittest.main()
