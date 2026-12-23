# SPDX-License-Identifier: Apache-2.0
"""Offline diagnostics from synthetic capture groups, health records and failed responses."""

from contextlib import ExitStack
import json
from pathlib import Path
import re
import subprocess
import sys
import unittest
from unittest.mock import patch

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_diagnostic_text as proof
import current_torii_contract as shell
import serve_contract_console as console

REPO = Path("/fixtures/work/site")
PASSES = {
    "LOCAL_RUNTIME_PATH_RE": "runtime",
    "LOCAL_USER_PATH_RE": "localPath",
    "SENSITIVE_DIAGNOSTIC_AUTH_VALUE_RE": "bearer",
    "SENSITIVE_DIAGNOSTIC_ASSIGNMENT_RE": "assignment",
    "SENSITIVE_DIAGNOSTIC_CLI_FLAG_VALUE_RE": "flag",
    "SENSITIVE_DIAGNOSTIC_QUERY_VALUE_RE": "query",
}
DETACHED = "contract_call_detached_signing_failed"
SUBMISSION = "contract_call_submission_failed"
LABELS = [DETACHED, "contract_call_simulation_failed", SUBMISSION,
          "invalid_contract_call_submission_response"]
CODE_CASES = LABELS + [
    "", "unknown_code", SUBMISSION.upper(), DETACHED + " ", "private_key=sample",
    "Proxy-Authorization: Basic eDp5", 'line\n"next" 雪', "secret" * 128,
]
SCHEMES = [
    "Authorization: Basic dGVzdDph", "aUtHoRiZaTiOn = bAsIc\tdGVzdDpi",
    "PROXY-authorization: bASic  dGVzdDpj==, ok", "--authorization=Basic dGVzdDpk",
    "Proxy-Authorization: Basic 'several words' ok", 'Proxy-Authorization: "Basic dGVzdDpl" ok',
    '{"Authorization":"Basic dGVzdDpm"}', "'Proxy-Authorization': 'Basic dGVzdDpn'",
    "Authorization: Basic", "Authorization: Basic \nServer: ok",
    'Proxy-Authorization: "Basic " "extra"', "Basic prose", 'Authorization: "Basic"',
    "authorization: Basic 'unfinished", "Proxy-Authorization: Basic " + "A" * 600,
]


def quote(x):
    return json.dumps(x, ensure_ascii=False)


def capture(stage, m):
    if stage in ("runtime", "localPath"):
        return "", "", m["path"]
    if stage == "userinfo":
        return m[1], "", m[0][len(m[1]):-1]
    if stage in ("bearer", "query"):
        return m["prefix"], "", m["value"]
    return m["flag" if stage == "flag" else "key"], m["sep"], m["value"]


def recorded(samples):
    """Collect matches on the actual intermediate strings, before each callback."""
    scans, basenames = {}, {}
    original = re.sub

    def record(stage, pattern, x):
        pieces, start = [], 0
        for m in pattern.finditer(x):
            if m.start() > start:
                pieces.append(".gap " + quote(x[start:m.start()]))
            lead, sep, value = capture(stage, m)
            if stage in ("runtime", "localPath"):
                parts = Path(value).parts
                basenames[value] = ("[user]" if len(parts) == 3 and parts[1] in {"home", "Users"}
                                    else Path(value).name)
            assert lead + sep + value + ("@" if stage == "userinfo" else "") == m[0]
            pieces.append(".hit " + " ".join(map(quote, (lead, sep, value))))
            start = m.end()
        if pieces:
            if start < len(x):
                pieces.append(".gap " + quote(x[start:]))
            scans[stage, x] = "[" + ",".join(pieces) + "]"

    class Observe:
        def __init__(self, stage, pattern):
            self.stage, self.pattern = stage, pattern

        def sub(self, replacement, x):
            record(self.stage, self.pattern, x)
            return self.pattern.sub(replacement, x)

    def uri(pattern, repl, x, **kwargs):
        if "://" in pattern:
            record("userinfo", re.compile(pattern, kwargs["flags"]), x)
        return original(pattern, repl, x, **kwargs)

    with ExitStack() as context:
        context.enter_context(patch.object(console, "REPO_ROOT", REPO))
        for name, stage in PASSES.items():
            context.enter_context(patch.object(console, name, Observe(stage, getattr(console, name))))
        context.enter_context(patch.object(re, "sub", uri))
        results = [console.redact_diagnostic_text(x) for x in samples]
    return scans, basenames, results


WITNESSES = r"""
-- Two independently edited fields. The assignment pass sees the original CLI flag.
-- The CLI pass sees the marker left by the assignment.
def demo : Host :=
  ⟨"/demo/iroha","/demo/app","app","/demo",id,fun p x =>
     match p,x with
     | .assignment,"token=a --api-key=b" => [.hit "token" "=" "a",.gap " --api-key=b"]
     | .assignment,"token=long --api-key=b" => [.hit "token" "=" "long",.gap " --api-key=b"]
     | .assignment,"token=long --api-key=c" => [.hit "token" "=" "long",.gap " --api-key=c"]
     | .flag,"token=[redacted] --api-key=b" => [.gap "token=[redacted] ",.hit "--api-key" "=" "b"]
     | .flag,"token=[redacted] --api-key=c" => [.gap "token=[redacted] ",.hit "--api-key" "=" "c"]
     | .bearer,"Proxy-Authorization: Basic a" => [.hit "Proxy-Authorization: Basic " "" "a"]
     | .bearer,"Proxy-Authorization: Basic bbb" => [.hit "Proxy-Authorization: Basic " "" "bbb"]
     | _,_ => [.gap x]⟩

theorem twoEdits : Variants demo "token=a --api-key=b" "token=long --api-key=c" := by
  apply Variants.chain (y := "token=long --api-key=b")
  · apply Variants.captures [.runtime,.localPath,.userinfo,.bearer] .assignment [.flag,.query] rfl
    change Aligned demo .assignment [.hit "token" "=" "a",.gap " --api-key=b"]
        [.hit "token" "=" "long",.gap " --api-key=b"]
    exact .change (by decide) (by decide) (.keep _ .nil)
  · apply Variants.captures [.runtime,.localPath,.userinfo,.bearer,.assignment] .flag [.query] rfl
    change Aligned demo .flag [.gap "token=[redacted] ",.hit "--api-key" "=" "b"]
        [.gap "token=[redacted] ",.hit "--api-key" "=" "c"]
    exact .keep _ (.change (by decide) (by decide) .nil)

example : redact demo "token=a --api-key=b" = "token=[redacted] --api-key=[redacted]" := rfl
example : redact demo "Proxy-Authorization: Basic a" = redact demo "Proxy-Authorization: Basic bbb" :=
  authorization (lead := "Proxy-Authorization: Basic ") (a := "a") (b := "bbb")
    (before := []) (after := []) rfl rfl
def detachedError : Failure := ⟨"call","503",some "contract_call_detached_signing_failed",none⟩
example : failure demo detachedError none (some "token=a --api-key=b") =
    failure demo detachedError (some "ignored") (some "token=long --api-key=c") :=
  transport (h := demo) _ twoEdits
example : hidden .assignment "secret" " " "word" = false := by decide
example : hidden .assignment "authorization" ":" "'Bearer'" = false := by decide
example : hidden .assignment "authorization" ":" "bAsIc" = false := by decide
example : hidden .assignment "authorization" ":" "'Basic'" = true := by decide
example : hidden .assignment "\"authorization\"" ":" "\"Bearer\"" = true := by decide
example : hidden .assignment "private-key" " " "value" = true := by decide
example : hidden .flag "--public" "=" "word" = false := by decide
def nested : Body := ⟨.text "token=a --api-key=b", .text "outer", .text "error"⟩
def fallback : Body := ⟨.other false, .text "", .text "token=long --api-key=c"⟩
def httpError : Failure := ⟨"call","503",none,none⟩
def uncertainCall : Failure :=
  {httpError with attempted := some "tx", code := some "contract_call_submission_failed"}
example : report demo uncertainCall false nested =
    "Torii request failed. Check transaction tx." := rfl
example : report demo uncertainCall true nested =
    response demo uncertainCall nested := rfl
example : report demo {httpError with code := some "password=first"} true nested =
    report demo {httpError with code := some "password=second"} true fallback :=
  report_public (a := nested) (b := fallback) true rfl twoEdits
example (code : Option String) :
    (publicCode code == some "contract_call_submission_failed") =
    (code == some "contract_call_submission_failed") := recognized code (by decide)
example : response demo httpError nested = response demo httpError fallback :=
  selected_field (h := demo) (f := httpError) (a := nested) (b := fallback) twoEdits
example : selected httpError {nested with nested := .other true} = none := rfl
example : selected detachedError nested = some "error" := rfl
example : selected {detachedError with attempted := some "tx"} nested =
    some "token=a --api-key=b" := rfl
"""


def evaluate(samples, scans, names):
    build_lean_modules("SoraSwap.DiagnosticText")
    rows = [f"((.{stage},{quote(x)}),{pieces})" for (stage, x), pieces in scans.items()]
    pairs = [f"({quote(path)},{quote(name)})" for path, name in names.items()]
    code = """
import Lean
import SoraSwap.DiagnosticText
open SoraSwap.DiagnosticText
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
""" + WITNESSES + """
def table : List ((Pass × String) × List Piece) := [""" + ",\n".join(rows) + """]
def names : List (String × String) := [""" + ",".join(pairs) + """]
def host : Host :=
  ⟨"/fixtures/work/iroha","/fixtures/work/site","site","/fixtures/work",
   fun x => (names.lookup x).getD "unknown", fun p x => (table.lookup (p,x)).getD [.gap x]⟩
def casesList : List String := """ + quote(samples) + """
def outputs (x : String) := [redact host x, clipped host x,
    failure host httpError (some x) none, failure host detachedError none (some x)]
def codes : List String := """ + quote(CODE_CASES) + """
def reports (x : String) :=
  let body : Body := ⟨.text "Authorization: Basic dGVzdDph", .text "outer", .text "token=a --api-key=b"⟩
  let f := {httpError with code := some x}
  let tx := {f with attempted := some "tx"}
  [report host f true body, report host tx true body, report host {tx with status := "None"} false body]
#eval IO.println (Lean.toJson (casesList.map outputs, codes.map reports)).compress
"""
    proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                          cwd=ROOT / "formal", input=code, text=True, capture_output=True, timeout=90)
    if proc.returncode:
        raise AssertionError((proc.stdout + proc.stderr)[:1400])
    return json.loads(proc.stdout)


def failure(fields, *, status=True):
    try:
        metadata = {"upstream_status": 503} if status else {}
        shell._successful_response({"ok": False, **metadata, **fields}, context="call")
    except shell.ContractTransportError as exc:
        return type(exc), str(exc)
    raise AssertionError("a failed synthetic result must raise")


class DiagnosticTextTests(unittest.TestCase):
    def test_lean_and_python(self):
        samples = [
            "", "public", "token=a --api-key=b", "token=long --api-key=c",
            "/fixtures/work/site/file /fixtures/work/iroha/x /fixtures/work/other",
            "/private/tmp/noise/ready.log /Users/sample/abc/health.log /var/folders/m/test",
            "/Users/first /home/second/ /home/third/check.log /Users/first/./",
            "Authorization: Bearer first; BEARER second, password='many words'",
            "Callback HTTP://person:demo@node.invalid/p?access_token=sample&count=3",
            "api-key: demo; secret note; token=demo; passphrase pass; PRIVATE KEY sample",
            "token count: 3, Authorization: 'Bearer', --public=OK --api-token=foo",
            "--token \"two words\"", "unknown=sample", '{"private_key":"sample"}',
            "authorization: Basic word", "private_key: first word", "secret warning",
            "?token=value#token=foo", "?TOKEN=abc,def", "API_KEY = 'quoted dummy'",
            "private key test\n--token=x", "雪" * 510 + "token=tail",
            "password=" + "q" * 550 + "; public end", "snow " + "雪" * 540,
            '--token "a \\"quoted\\" value" visible', "--client-secret='line\nnext' ok",
            '{"private_key":"a \\"quoted\\" value","public":"ok"}',
            '{"authorization":"Bearer"}', '--password="truncated\\',
            '{"api-key":"two\nlines"}', '--public "ok --token tail"', '--prİvateKey "two words"',
            r'--token "Bearer \"sample nested\" tail"', r'{"token":"Bearer foo\"mid\" tail"}',
        ] + SCHEMES
        for key in sorted(console.SENSITIVE_REQUEST_KEYS):
            samples += [key.upper() + ": sample", "--" + key + "=flag", key + " word"]
        scans, names, results = recorded(samples)
        self.assertEqual({stage for stage, _ in scans}, {*PASSES.values(), "userinfo"})
        expected = []
        with patch.object(console, "REPO_ROOT", REPO):
            for x, text in zip(samples, results):
                ordinary = failure({"response_json": {"message": x}, "error": x})[1]
                detached = failure({"error_code": DETACHED, "error": x})[1]
                expected.append([text, text[:512], ordinary, detached])
        reports = []
        for code in CODE_CASES:
            fields = {"response_json": {"error": {"message": SCHEMES[0]}, "message": "outer"},
                      "error": "token=a --api-key=b", "error_code": code}
            attempted = {**fields, "attempted_tx_hash": "tx"}
            reports.append([failure(fields)[1], failure(attempted)[1],
                            failure(attempted, status=False)[1]])
        self.assertEqual(evaluate(samples, scans, names), [expected, reports])

    def test_health_history(self):
        health = {"http_status": "200", "json_available": True}
        for value in ("a", "Z" * 690):
            endpoint = {"health_issues": [None, "", "token=" + value,
                                         "warning password: '" + value + " example'"],
                        "health": {"status": health, "sumeragi": health}}
            self.assertEqual(console.public_preflight_health_diagnostic_issues(endpoint), [
                "preflight.latest.json health issue: token=[redacted]",
                "preflight.latest.json health issue: warning password: [redacted]",
            ])

    def test_authorization_credentials_in_health_and_shell(self):
        health = {"http_status": "200", "json_available": True}
        for value in ("dGVzdDph", "dGVzdDpi==", '"two words"', "'open", "Z" * 800):
            for prefix in ("Authorization: Basic ", "pRoxy-AuThorization: bAsIc\t", "Authorization=Basic "):
                detail = prefix + value
                expected = prefix + "[redacted]"
                endpoint = {"health_issues": [detail], "health": {"status": health, "sumeragi": health}}
                with self.subTest(prefix=prefix, credential_length=len(value)):
                    self.assertEqual(console.public_preflight_health_diagnostic_issues(endpoint),
                                     ["preflight.latest.json health issue: " + expected])
                    self.assertEqual(failure({"error_code": DETACHED, "error": detail}),
                                     (shell.ContractTransportError, "call failed: " + expected))
                    self.assertEqual(failure({"attempted_tx_hash": "tx", "response_json": {"message": detail}}),
                                     (shell.ContractSubmissionError,
                                      "call failed for tx (Torii HTTP 503) — " + expected))
        for field in ('"Authorization": "Basic dGVzdDph"', "Proxy-Authorization: 'Basic dGVzdDph'",
                      "--proxy-authorization 'Basic dGVzdDph'", "--authorization=Basic dGVzdDph"):
            with self.subTest(field=field):
                self.assertNotIn("dGVzdDph", console.redact_diagnostic_text(field))
        for text in ("Basic prose", "Authorization: Basic", "Proxy-Authorization: Basic \nServer: ok",
                     'Proxy-Authorization: "Basic " "extra"'):
            self.assertEqual(console.redact_diagnostic_text(text), text)

    def test_upstream_code_is_not_a_shell_diagnostic(self):
        signer = console.SignerBinding("synthetic", None, None, None, None, None, None, None, [])
        untrusted = "private_key=sample\nTorii HTTP 503"
        for key in ("code", "error_code"):
            for item in ({key: untrusted}, {"error": {key: untrusted}}):
                item["message"] = "Authorization: Basic dGVzdDph"
                result = console.build_proxy_result(
                    environment="synthetic", torii_url="https://fixture.invalid",
                    signer=signer, mode="view", path="/v1/contracts/view", query=None,
                    request_payload=None, upstream_status=400, upstream_content_type="application/json",
                    response_text=quote(item),
                )
                self.assertEqual(result["error_code"], untrusted)
                self.assertEqual(failure(result), (shell.ContractTransportError,
                    "call failed with Torii HTTP 400 — Authorization: Basic [redacted]"))
                self.assertEqual(failure({**result, "attempted_tx_hash": "tx"}),
                                 (shell.ContractSubmissionError,
                                  "call failed for tx (Torii HTTP 400) — Authorization: Basic [redacted]"))
        fallback = console.extract_error_code(None, "remote_failure_code")
        self.assertEqual(fallback, "remote_failure_code")
        for code in (fallback, None, 4, {"code": "sample"}, ["test"], "x" * 50000, SUBMISSION + "\n"):
            self.assertEqual(failure({"error_code": code})[1], "call failed with Torii HTTP 503")
        for code in LABELS:
            self.assertEqual(failure({"attempted_tx_hash": "tx", "error_code": code}),
                             (shell.ContractSubmissionError, f"call failed for tx (Torii HTTP 503 ({code}))"))
        self.assertEqual(failure({"attempted_tx_hash": "tx", "error_code": SUBMISSION,
                                  "error": untrusted}, status=False),
                         (shell.ContractSubmissionError, "Torii request failed. Check transaction tx."))

    def test_error_selection(self):
        detail = "password=" + "X" * 700 + "; retained"
        for code in (None, DETACHED):
            fields = {"response_json": {"message": "outer", "error": {"message": detail}},
                      "error": "token=sample", "error_code": code}
            context = "call failed for hash (Torii HTTP 503" + (f" ({code})" if code else "") + ")"
            self.assertEqual(failure({**fields, "attempted_tx_hash": "hash"}),
                             (shell.ContractSubmissionError, context + " — password=[redacted]; retained"))
            expected = ("call failed: token=[redacted]" if code else
                        "call failed with Torii HTTP 503 — password=[redacted]; retained")
            self.assertEqual(failure(fields), (shell.ContractTransportError, expected))
        self.assertEqual(failure({"error_code": DETACHED, "error": {"message": "unused"}})[1],
                         "call failed: detached signing failed")
        for nested, outer, tail in (
            ({"truthy": True}, "skipped", ""), ("", "outer", " — outer"),
            (None, "", " — token=[redacted]"), ([], False, " — token=[redacted]"),
        ):
            fields = {"response_json": {"message": outer, "error": {"message": nested}},
                      "error": "token=sample"}
            self.assertEqual(failure(fields)[1], "call failed with Torii HTTP 503" + tail)

    def test_visible_limits(self):
        for x, expected in [
            ("route token count", "route token count"),
            ("secret word", "secret word"),
            ("authorization: Basic hidden", "authorization: Basic [redacted]"),
            ('--token "two words"', '--token [redacted]'),
            ('{"private_key":"sample"}', '{"private_key":[redacted]}'),
            ("/Users/sample/a/demo.log", "[local-path]/demo.log"),
            ("?access_token=sample&public=ok", "?access_token=[redacted]"),
        ]:
            with self.subTest(x=x):
                self.assertEqual(console.redact_diagnostic_text(x), expected)

    def test_quoted_values(self):
        for key in sorted(console.SENSITIVE_REQUEST_KEYS):
            for lead, sep in ((f'"{key}"', ": "), (f"'{key}'", "="), (f"--{key}", " "),
                              ("-" + "-".join(key.upper()), "= "), ("--" + "ı".join(key), " ")):
                for value in ('"two words"', "'escaped \\' quote'", '"first\nsecond"',
                              '"escaped \\" quote"', "'a, b; c )]}'", '"backslash\\\\"'):
                    x = lead + sep + value + " visible"
                    with self.subTest(x=x):
                        self.assertEqual(console.redact_diagnostic_text(x), lead + sep + "[redacted] visible")
                for value in ('"first second', "'first\nsecond\\", '"escaped \\" trailing'):
                    self.assertEqual(console.redact_diagnostic_text(lead + sep + value), lead + sep + "[redacted]")
        for x in ('--public "ordinary flag"', '{"public":"two words"}', '"secret" phrase'):
            self.assertEqual(console.redact_diagnostic_text(x), x)
        for x in ('--token "' + r'\"' * 20000, "--token '" + "x" * 80000 + "\\"):
            self.assertEqual(console.redact_diagnostic_text(x), "--token [redacted]")
        self.assertNotIn("inner", console.redact_diagnostic_text('--public "other --token inner"'))
        self.assertEqual(console.redact_diagnostic_text(r'--token "Bearer \"sample nested\" tail" ok'),
                         "--token [redacted] ok")
        self.assertEqual(console.redact_diagnostic_text(r'{"token":"Bearer foo\"mid\" tail"}'),
                         '{"token":[redacted]}')

    def test_source_drift(self):
        args = [p.read_text() for p in (proof.CONSOLE, proof.SHELL, proof.MODEL)]
        proof.check(*args)
        for i, a, b in (
            (0, "SENSITIVE_DIAGNOSTIC_AUTH_VALUE_RE.sub", "SENSITIVE_DIAGNOSTIC_QUERY_VALUE_RE.sub"),
            (0, r"Basic[ \t]++", r"Other[ \t]++"),
            (0, r"(?!(?P=opening))", ""),
            (0, 'match.group("value").lower() == "basic"', 'True'),
            (0, '"contract_call_simulation_failed"', '"extra_failure_label"'),
            (0, 'normalized_key == "authorization"', 'normalized_key == "password"'),
            (0, 'if sensitive_request_key(flag_key):', 'if False:'),
            (0, "redact_diagnostic_text(str(health_issue))", "str(health_issue)"),
            (0, "client_secret|api_key|api-token", "client_secret|api-token"),
            (1, "redact_diagnostic_text(detail)[:512]", "detail[:512]"),
            (1, "redact_diagnostic_text(error)[:512]", "error"),
            (1, 'else "detached signing failed"', 'else str(error)'),
            (1, '"upstream_status" not in result', '"upstream_status" in result'),
            (1, 'code in PUBLIC_FAILURE_CODES', 'code'),
            (1, '"request JSON contains duplicate field"', 'f"duplicate {key}"'),
            (1, 'contains unsupported field(s)"', 'contains {unexpected}"'),
            (1, '_validate_shape(args.command, request)', 'pass'),
            (1, 'current Torii contract request failed: {exc}', 'failure: {exc!r}'),
            (2, 'else stop "request JSON contains duplicate field"', 'else next'),
            (2, 's.context ++ " request contains unsupported field(s)"', 's.context'),
            (1, '"contract_call_simulation_failed",', '"remote_failure",'),
            (1, 'body = result.get("response_json")', 'suffix += str(code)\n        body = result.get("response_json")'),
            (2, '&& !hasStatus then', '&& hasStatus then'),
            (2, '== "basic".toList', '== "Basic".toList'),
            (2, 'if publicCodes.contains c then', 'if true then'),
            (2, 'match publicCode f.code with', 'match f.code with'),
            (2, '"contract_call_simulation_failed"', '"extended_label"'),
            (2, '++ f.suffix ++ diagnostic h detail', '++ (f.code.getD "") ++ diagnostic h detail'),
            (2, "take 512", "take 513"),
            (2, ".flag,.query", ".query,.flag"),
        ):
            changed = args.copy()
            self.assertIn(a, changed[i])
            changed[i] = changed[i].replace(a, b)
            with self.subTest(change=a), self.assertRaises(ValueError):
                proof.check(*changed)


if __name__ == "__main__":
    unittest.main()
