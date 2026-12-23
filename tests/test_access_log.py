"""Offline correspondence for the two access log emitters and the Lean scanner."""
from contextlib import redirect_stderr
from io import StringIO
from types import SimpleNamespace
import json
from pathlib import Path
import random
import subprocess
import sys
from typing import NamedTuple
import unittest
from urllib.parse import quote_plus

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_access_log as proof
import serve_contract_console as console
import serve_trader_ui as trader
from lean_test_support import build_lean_modules

ADDRESS = "192.0.2.17"
HANDLERS = (console.ContractConsoleHandler, trader.TraderUiHandler)
HEAD = '"GET /api/view?'
TAIL = ' HTTP/1.1" 200 45'


class UserInfo(NamedTuple):
    scheme: str
    login: str


def raw(part):
    return part.scheme + part.login + "@" if isinstance(part, UserInfo) else part


def emitted(cls, message):
    handler = object.__new__(cls)
    handler.address_string = lambda: ADDRESS
    state = SimpleNamespace(signers={})
    handler.server = SimpleNamespace(state=state if cls is HANDLERS[0] else SimpleNamespace(contract_console_state=state))
    stream = StringIO()
    with redirect_stderr(stream):
        if message.startswith('"GET ') and message.endswith(TAIL):
            handler.requestline = message[1:-len('" 200 45')]
            handler.log_request(200, 45)
        else:
            handler.log_message("%s", message)
    return stream.getvalue()


# Synthetic match groups for the external nested regexes. The scanner
# receives these inputs after its own percent and plus decoding.
GROUPS = {
    '{"a":{"prIVate_key":"nested-sample"}}': ([], ["a", "prIVate_key"], [], []),
    "{'PASS-phRASE': 'nested-sample'}": ([], ["PASS-phRASE"], [], []),
    "public=42 token=assignment-sample": ([], ["public", "token"], [], []),
    "private key: freeform-sample": ([], ["key"], ["private key"], []),
    "client secret = freeform-sample": ([], ["secret"], ["client secret"], []),
    "ctl --api_key option-sample": ([], [], [], ["api_key"]),
    "ctl --access-token=option-sample": ([], [], [], ["access-token"]),
    "https://guest:uri-sample@example.invalid/path": ([("guest", "uri-sample")], [], [], []),
    "https://guest@example.invalid": ([("guest", "")], [], [], []),
    "https://:uri-sample@example.invalid": ([("", "uri-sample")], [], [], []),
    "https://example.invalid": ([("", "")], [], [], []),
    "token_count=3": ([], ["token_count"], [], []),
    "ctl --public option-sample": ([], [], [], ["public"]),
}


def examples():
    yield ("",)
    yield ("no queries",)
    yield ('"GET ', UserInfo("https://", "guest:uri-sample"), "node.invalid/path HTTP/1.1\" 200 45")
    yield ('"GET ', UserInfo("HTTP://", "guest"), "node.invalid/path?token=sample&visible=ok", TAIL)
    yield ("before ", UserInfo("grpc+tls://", "first"), "a.invalid > ",
           UserInfo("http://", "second:b"), "b.invalid?password=fake")
    for key in sorted(console.SENSITIVE_REQUEST_KEYS):
        aliases = [key, "-".join(key.upper()), "".join(f"%{ord(c):02X}" for c in key)]
        yield (HEAD + "&".join(f"{a}=classified-{i}" for i, a in enumerate(aliases)) + "&ok=x" + TAIL,)
    for key in ("PRIVATE+KEY", "prİvateKey", "prİvate%EF%BC%81Key", "p%72I_vAtE.keY",
                "%74%6fke%6E", "api%ffkey", "aPi%4Bey", "pass🌿word", "auth%oriZation", "token2", "public", "x"):
        yield (HEAD + f"{key}=alpha=bravo?public=ok&{key}=&visible=value" + TAIL,)
    for raw_value in GROUPS:
        yield (HEAD + "callback=" + quote_plus(raw_value) + "&public=ok" + TAIL,)
    for count in (0, 1, 255, 256, 257, 384):
        yield (HEAD + "private_key=" + "Q" * count + "&text=" + "雪" * count + TAIL,)
    for message in ("?password=", "?password=x&token=y", "?visible=&private_key=long?x=y", "n&token=a==b#c",
                    "?x=keep&x=keep&api_key=a&api_key=b", "?q=a&empty&token=last", "?=x&password=z",
                    "?x=1&?password=x", "?token=x\"&token=x", "&&&token=x", "?q=?x=y&secret=2",
                    "diagnostic ?a=one ?token=ok"):
        yield (message,)
    # Include malformed public text to check the implementation separately
    # from the well-formed-query theorem.
    rng = random.Random(2751)
    for _ in range(64):
        noise = "".join(rng.choice('ab23 ?&"=+#') for _ in range(35))
        yield (noise + "&token=abc&public=42",)
    for delim in ("\t", "\n", "\r", "\v", "\x1f", "\u0085", "\u00a0", "\u2002", "\u2028", "\u3000"):
        yield ("?token=example" + delim + "?private_key=second",)


def lean_string(text):
    if any(ord(ch) < 32 or ch.isspace() and ch != " " for ch in text):
        return "(String.ofList (" + str(list(map(ord, text))) + ".map Char.ofNat))"
    return json.dumps(text, ensure_ascii=False)


def lean_probe(text, groups):
    urls, *captures = groups
    pairs = ", ".join(f"({lean_string(u)}, {lean_string(p)})" for u, p in urls)
    keys = ", ".join(json.dumps(xs) for xs in captures)
    return f"  if s = {lean_string(text)} then ⟨[{pairs}], {keys}⟩ else\n"


def lean_parts(parts):
    def encode(part):
        if isinstance(part, UserInfo):
            return f".userinfo {lean_string(part.scheme)} {lean_string(part.login)}"
        return ".text " + lean_string(part)

    return "[" + ", ".join(map(encode, parts)) + "]"


def evaluate(cases):
    build_lean_modules("SoraSwap.AccessLog")
    groups = "".join(lean_probe(raw, captures) for raw, captures in GROUPS.items())
    rows = ",\n".join(map(lean_parts, cases))
    program = f"""import SoraSwap.AccessLog
open SoraSwap.AccessLog SoraSwap.AccessLog.Projection
def probes (s : String) : Matches :=
{groups}  ⟨[], [], [], []⟩
def host : Host := ⟨fun bytes => if bytes == [97,112,105,255,107,101,121] then "api�key" else "", probes⟩
def both (parts : List Part) : List (List Nat) :=
  [Handler.console, Handler.trader].map fun handler =>
    (log host handler "{ADDRESS}" parts).toList.map Char.toNat
#eval ([{rows}] : List (List Part)).map both
"""
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", text=True, input=program, capture_output=True)
    if result.returncode:
        raise AssertionError(result.stdout[:1600] + result.stderr)
    return [["".join(map(chr, line)) for line in row] for row in json.loads(result.stdout)]


class AccessLog(unittest.TestCase):
    def test_handlers(self):
        cases = list(examples())
        for parts, pair in zip(cases, evaluate(cases), strict=True):
            message = "".join(map(raw, parts))
            for cls, expected in zip(HANDLERS, pair, strict=True):
                with self.subTest(cls=cls.__name__, message=message):
                    self.assertEqual(emitted(cls, message), expected)

    def test_different_hidden_values_have_identical_logs(self):
        for cls in HANDLERS:
            for key in sorted(console.SENSITIVE_REQUEST_KEYS):
                escaped = quote_plus(".".join(key.upper()))
                rows = []
                for value in ("", "synthetic-a", "a=b?c", quote_plus("alpha&beta"), "λ" * 800):
                    nested = quote_plus(json.dumps({"PrIvAtE_key": value}))
                    request = HEAD + f"{key}={value}&env=local&{escaped}={value}&json={nested}" + TAIL
                    rows.append(emitted(cls, request))
                with self.subTest(cls=cls.__name__, key=key):
                    self.assertEqual(len(set(rows)), 1)
                    self.assertIn(f"{key}=[redacted]&env=local&{escaped}=[redacted]&json=[redacted]", rows[0])
                    self.assertNotIn("[truncated", rows[0])
            uri = lambda account: emitted(cls, "GET https://" + account + "@node.invalid/path")
            self.assertEqual(uri("username"), uri("placeholder:synthetic"))
            public = lambda value: emitted(cls, HEAD + "public=" + value + TAIL)
            self.assertNotEqual(public("A"), public("B"))
            self.assertIn("a" * 256, public("a" * 256))
            self.assertIn("[truncated:257]", public("λ" * 257))
            self.assertEqual(public("b" * 257), public("c" * 257))
            self.assertNotEqual(public("b" * 257), public("b" * 258))

    def test_source_drift(self):
        console_src, trader_src, model = (path.read_text() for path in (proof.CONSOLE, proof.TRADER, proof.MODEL))
        proof.check(console_src, trader_src, model)
        for old, new in (
            ("ACCESS_LOG_QUERY_VALUE_CHARS = 256", "ACCESS_LOG_QUERY_VALUE_CHARS = 512"),
            ('"accesstoken",', '"accesstokenx",'),
            ("LARGE_SIGNING_REQUEST_KEYS = {", 'SENSITIVE_REQUEST_KEYS.clear()\nLARGE_SIGNING_REQUEST_KEYS = {'),
            ('r"[^a-z0-9]"', 'r"[^a-z0-9_]"'), ("str(key).lower()", "str(key)"),
            ("if parsed.username or parsed.password:", "if parsed.username and parsed.password:"),
            ("string_contains_sensitive_key(raw_value)", "False"),
            ("SENSITIVE_KEY_ASSIGNMENT_RE.finditer(decoded)", "SENSITIVE_CLI_FLAG_RE.finditer(decoded)"),
            ("SENSITIVE_FREEFORM_KEY_RE.finditer(decoded)", "[]"),
            ("SENSITIVE_CLI_FLAG_RE.finditer(decoded)", "[]"),
            ("private\\s+key", "private_key"), ("{1,64}", "{1,10}"),
            ("unquote_plus(raw_key)", "unquote(raw_key)"),
            ("unquote_plus(raw_value)", "unquote(raw_value)"),
            ("sensitive_request_key(decoded_key) or", "sensitive_request_key(decoded_key) and"),
            ("query_value_contains_sensitive_key(raw_value):", "False:"),
            ("len(raw_value) > ACCESS_LOG_QUERY_VALUE_CHARS", "len(raw_value) >= ACCESS_LOG_QUERY_VALUE_CHARS"),
            (r"\1[redacted]@", r"\1\g<0>"), ("([?&])", "([?])"),
            ("{raw_key}=[redacted]", "{raw_key}={raw_value}"),
            ("[truncated:{len(raw_value)}]", "{raw_value}"),
            ("redact_access_log_message(fmt % args)", "fmt % args"),
            ("[contract-console] {self.address_string()}", "[contract-console] {fmt}"),
            ("emit_access_log(self.state.signers, line)", "sys.stderr.write(line)"),
            ("for signer in signers.values():", "for signer in []:"),
            ('config["basic_auth"] = {"web_login": login, "password": password}', "pass"),
            ("for view in dict.fromkeys(views):", "for view in (raw,):"),
            ('raw.replace(b"+", b" ")', 'raw'),
            ("assert_output_has_no_credentials(view, config,", "assert_output_has_no_credentials(raw, config,"),
            ("sys.stderr.write(line)", "sys.stderr.write(str(signers))"),
            ("sys.stdout.write(line)", "sys.stdout.write(message)"),
            ("if console_line_safe(signers, line):", "if True:"),
            ('print_startup(signers, f"      warning: {warning}")', 'print(warning)'),
            ('print_startup(signers, f"  - {issue}", error=True)', 'print(issue, file=sys.stderr)'),
            ('print_startup(signers, f"SoraSwap', 'print_startup({}, f"SoraSwap'),
            ("    def log_message(self,", "    def log_request(self): pass\n    def log_message(self,"),
        ):
            with self.subTest(console=old):
                self.assertIn(old, console_src)
                with self.assertRaises(ValueError):
                    proof.check(console_src.replace(old, new), trader_src, model)
        for old, new in (
            ("contract_console.redact_access_log_message(fmt % args)", "fmt % args"),
            ("[trader-ui] {self.address_string()}", "[trader-ui] {args}"),
            ("self.state.contract_console_state.signers, line", "{}, line"),
            ("import serve_contract_console as contract_console", "import other as contract_console"),
            ("class TraderUiHandler(BaseHTTPRequestHandler)", "class TraderUiHandler(other)"),
            ('contract_console.print_startup(signers, f"      warning: {warning}")', 'print(warning)'),
            ('contract_console.print_startup(signers, f"  - {issue}", error=True)', 'print(issue)'),
            ("contract_console.print_startup(signers,", "contract_console.print_startup({},"),
            ("signers = contract_console.build_signer_bindings(", "signers = dict("),
        ):
            with self.subTest(trader=old):
                self.assertIn(old, trader_src)
                with self.assertRaises(ValueError):
                    proof.check(console_src, trader_src.replace(old, new), model)

    def test_model_drift(self):
        sources = proof.CONSOLE.read_text(), proof.TRADER.read_text()
        model = proof.MODEL.read_text()
        shorter = sources[0].replace("ACCESS_LOG_QUERY_VALUE_CHARS = 256", "ACCESS_LOG_QUERY_VALUE_CHARS = 5")
        self.assertIn("def limit : Nat := 5\n", proof.project(shorter, sources[1]))
        for old, new in (
            ("c.toNat = 304", "c.toNat = 333"), ("c.toLower", "c.toUpper"),
            ("FieldNames.project", "id"), ("requestKeys.contains", "largeKeys.contains"),
            ("32 :: unquote", "43 :: unquote"), ("16 * hi + lo", "16 * lo + hi"),
            ("!u.isEmpty || !p.isEmpty", "!u.isEmpty && !p.isEmpty"),
            ("m.flags.any sensitive", "false"), ("|| nested", "&& nested"),
            ("f.value.length > limit", "f.value.length ≥ limit"), ("then Release.redacted", "then .clear f.value"),
            ("visible h ⟨name", "visible h ⟨\"\""), ("c == '?' ||", "false ||"),
            ("c != '&'", "c != '#'"), ("c != '='", "c != '?'"), ("rev ≠ []", "rev = []"),
            ("if inValue c then", "if inKey c then"), ("scheme ++", "credentials ++"),
            ("[trader-ui]", "[other]"), ("scan h .plain (scrub parts)", "scrub parts"),
        ):
            with self.subTest(model=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(*sources, model.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
