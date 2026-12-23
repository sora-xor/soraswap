"""Compare the Lean exception model with all three callers on synthetic JSON."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_native_authorization as checker
from lean_test_support import build_lean_modules
from native_authorization import is_public_authorization, manifest_policies
from serve_contract_console import contains_sensitive_diagnostic_value


def alias(payload):
    return {"manage_alias_permission": {"payload": payload, "name": "CanManageAccountAlias"},
            "account_exists": False}


def manifest(policy, name="Role_2"):
    return {"abi_hash": "b", "code_hash": "a", "compiler_fingerprint": "test",
            "permissions": [{"name": name}],
            "entrypoints": [{"name": "run", "authorization": policy}]}


def examples():
    key = "authorization"
    for kind, value, allowed in (("Anyone", None, True), ("RuntimeLifecycle", None, True),
                                 ("Anyone", False, False), ("Other", None, False),
                                 ("Permission", "Role_2", True), ("Permission", "Other", False)):
        policy = {"value": value, "kind": kind}
        yield [0, {"nested": [manifest(policy)]}], key, policy, allowed, allowed

    for name in ("_", "_Ok9", "9invalid", "Bad-name", "Aà", ""):
        policy = {"kind": "Permission", "value": name}
        ok = name in ("_", "_Ok9")
        yield manifest(policy, name), key, policy, ok, ok

    policy = {"kind": "Permission", "value": "Role_2"}
    for field, bad in (("code_hash", False), ("permissions", {}), ("compiler_fingerprint", None)):
        yield {**manifest(policy), field: bad}, key, policy, False, False
    extra = {**policy, "extra": 1}
    yield manifest(extra), key, extra, False, False
    # An unrelated manifest cannot supply a declaration. Identical objects at
    # two locations must not inherit one another's identity-based exemption.
    clone = policy.copy()
    yield [manifest(policy), manifest(clone, "Other")], key, clone, False, False
    yield [manifest(policy), {key: clone}], key, clone, False, False

    approved = alias({"scope": {"scope": "domain", "value": "public"}})
    yield {key: approved}, key, approved, True, True
    for changed in ("AUTHORIZATION", "authoriz界ation"):
        yield {changed: approved}, changed, approved, False, False
    for bad in ({**approved, "account_exists": 1}, {**approved, "extra": 1}, alias([]),
                {**approved, "manage_alias_permission": {"name": "Other", "payload": {}}}):
        yield {key: bad}, key, bad, False, False

    for value in (None, "", "[redacted]", "credential", [{"unexpected": True}]):
        yield {key: value}, key, value, False, value == "[redacted]"
    for secret in ("priv界ateKey", "authorization", "secret"):
        outer = alias({"nested": [[{secret: "fixture-hidden"}]]})
        yield {key: outer}, key, outer, True, False


def lean_row(document, key, value):
    identities = {}

    def encode(x):
        if x is None:
            return ".null"
        if isinstance(x, bool):
            return "(.boolean " + json.dumps(x) + ")"
        if isinstance(x, str):
            return "(.text " + json.dumps(x, ensure_ascii=False) + ")"
        if isinstance(x, int):
            return f'(.number "{x}")'
        items = list(x.items()) if isinstance(x, dict) else [("", item) for item in x]
        tail = ".stop"
        for name, child in reversed(items):
            tail = f'(.field {json.dumps(name, ensure_ascii=False)} {encode(child)} {tail})'
        if isinstance(x, list):
            return f"(.arr {tail})"
        ident = identities.setdefault(id(x), len(identities))
        return f"(.obj {ident} {tail})"

    return f"({encode(document)}, {json.dumps(key, ensure_ascii=False)}, {encode(value)})"


def lean_results(rows):
    build_lean_modules("SoraSwap.NativeAuthorization")
    code = """
import SoraSwap.NativeAuthorization
open SoraSwap.NativeAuthorization SoraSwap.Privacy

def containsText (needle : String) : Tree → Bool
  | .text s => s == needle
  | .entry _ _ v r => containsText needle v || containsText needle r
  | _ => false

def answer (row : Json × String × Json) : List Bool :=
  let (doc, key, value) := row
  let result := release String.toLower doc doc
  [exempt doc key value, accepts .phase String.toLower doc doc,
   accepts .diagnostic String.toLower doc doc,
   containsText "[redacted]" result, containsText "fixture-hidden" result]

#eval [""" + ",\n".join("answer " + lean_row(*row[:3]) for row in rows) + "]\n"
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT / "formal",
                            input=code, text=True, capture_output=True)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return json.loads(result.stdout)


def phase_accepts(document):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "synthetic.json"
        path.write_text(json.dumps(document))
        script = ('source "$1/scripts/release_phase_guards.sh"; '
                  'release_phase_guard_require_no_sensitive_diagnostic_leaks test "$2"')
        result = subprocess.run(["zsh", "-f", "-c", script, "test", str(ROOT), str(path)],
                                text=True, capture_output=True)
        if result.returncode and "contains unredacted sensitive diagnostics" not in result.stderr + result.stdout:
            raise AssertionError(result.stdout + result.stderr)
        return result.returncode == 0


class NativeAuthorizationProof(unittest.TestCase):
    def test_synthetic_records_match_lean_and_evidence_helpers(self):
        rows = list(examples())
        answers = lean_results(rows)
        records = [row[0] for row in rows]
        result = subprocess.run(
            ["zsh", "-f", "-c", 'source "$1/scripts/common.sh"; soraswap_redact_sensitive_text',
             "test", str(ROOT)], input=json.dumps(records), text=True, capture_output=True, check=True)
        redacted = json.loads(result.stdout)
        self.assertEqual(len(rows), len(answers))
        self.assertEqual(len(rows), len(redacted))
        for index, ((doc, key, value, eligible, phase), actual, output) in enumerate(zip(rows, answers, redacted)):
            with self.subTest(index=index, key=key):
                self.assertEqual(is_public_authorization(key, value, manifest_policies(doc)), eligible)
                self.assertEqual(actual, [eligible, phase, not contains_sensitive_diagnostic_value(doc),
                                          '"[redacted]"' in json.dumps(output), False])
                self.assertNotIn("fixture-hidden", json.dumps(output))
        self.assertTrue(phase_accepts([doc for doc, _, _, _, ok in rows if ok]))
        self.assertFalse(phase_accepts(records[-1]))
        self.assertTrue(phase_accepts(redacted))

    def test_policy_or_recursion_drift_fails_closed(self):
        sources = checker.sources()
        checker.check(**sources)
        for source, old, new in (
            ("native", "pending.extend(node.values())", "pass"),
            ("native", "re.ASCII", "re.UNICODE"),
            ("native", "policy.keys() !=", "policy.keys() <"),
            ("native", 'policy["value"] in names', "True"),
            ("native", "id(value) in policies", "bool(policies)"),
            ("native", 'key != "authorization"', 'key.lower() != "authorization"'),
            ("native", 'value["account_exists"], bool', 'value["account_exists"], int'),
            ("native", 'permission["payload"], dict', 'permission["payload"], list'),
            ("common", "else redacted_json(item)", "else json.dumps(item)"),
            ("console", "if contains_sensitive_diagnostic_value(entry, policies):",
                        "if not native_authorization and contains_sensitive_diagnostic_value(entry, policies):"),
            ("guards", "if has_sensitive(item):", "if not native_authorization and has_sensitive(item):"),
            ("guards", "policies = manifest_policies(document)", "policies = set()"),
        ):
            self.assertIn(old, sources[source])
            with self.subTest(source=source, old=old), self.assertRaises(ValueError):
                checker.check(**{**sources, source: sources[source].replace(old, new)})


if __name__ == "__main__":
    unittest.main()
