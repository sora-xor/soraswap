# SPDX-License-Identifier: Apache-2.0
"""Offline conformance checks for client validation and the prelaunch gate."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_curl_credentials as proof
import secure_client_config as client
from lean_test_support import build_lean_modules


def evaluate(program):
    build_lean_modules("SoraSwap.CurlCredentials")
    head = """import Lean
import SoraSwap.CurlCredentials
open SoraSwap SoraSwap.CurlCredentials.Projection
"""
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", capture_output=True, text=True, input=head + program)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return json.loads(result.stdout)


def literal(value):
    # Include C0 and DEL without relying on the Lean source string lexer.
    return "(String.ofList (" + str(list(map(ord, value))) + ".map Char.ofNat))"


def table(data):
    if "basic_auth" not in data:
        return ".absent"
    fields = data["basic_auth"]
    if not isinstance(fields, dict):
        return ".invalid"
    values = [f"({literal(name)}, " + (f".text {literal(value)}" if isinstance(value, str) else ".other") + ")"
              for name, value in fields.items()]
    return ".table [" + ",".join(values) + "]"


def parsed(url):
    # Both models start after successful URL splitting and port access.
    u = urlsplit(url)
    port = "none" if u.port is None else f"some {u.port}"
    flags = (u.username is not None or u.password is not None, bool(u.query), bool(u.fragment))
    return (f"⟨{literal(u.scheme.lower())},{literal((u.hostname or '').lower())},{port}," +
            ",".join(str(flag).lower() for flag in flags) + "⟩")


class CurlCredentials(unittest.TestCase):
    def test_basic_table(self):
        tables = [None, False, "string", [], {}, {"web_login": "u"}, {"password": "p"},
                  {"web_login": "u", "password": "p", "extra": False},
                  {"password": "p:雪", "web_login": "operator"}]
        for value in ["", 13, False, ["text"], ":", "a:b", "x\x00", "\n", "a\r", "a\x1f",
                      "\x7f", " ", "a\u0085", "使用者", "a:雪:🙂"]:
            tables.extend([{"web_login": value, "password": "p"},
                           {"web_login": "u", "password": value}])
        rows, expected = [], []
        for scheme in ["http", "https"]:
            for fields in tables:
                data = {} if fields is None else {"basic_auth": fields}
                rows.append(f'("{scheme}",{table(data)})')
                try:
                    pair = client._validate_auth(data, scheme=scheme)
                except client.ConfigError:
                    expected.append(["invalid"])
                else:
                    expected.append(["anonymous"] if pair is None else
                                    ["basic", pair["web_login"], pair["password"],
                                     client.curl_auth_directive(data)])
        program = """
def inspect (row : String × Basic) :=
  match validate row.1 row.2 with
  | none => ["invalid"]
  | some none => ["anonymous"]
  | some (some (login,password)) =>
    ["basic",login,password,CurlBinding.Projection.directive (some (login,password))]
def inputs : List (String × Basic) := [""" + ",".join(rows) + """]
#eval IO.println (Lean.toJson (inputs.map inspect)).compress
"""
        self.assertEqual(evaluate(program), expected)

    def test_origins(self):
        urls = [
            "https://Torii.InValid/", "https://torii.invalid.:443/a", "https://torii.invalid..:80/b",
            "https://[2001:db8::1]/", "https://[2001:db8::1]:8443/", "http://torii.invalid:80",
            "http://torii.invalid:443", "https://torii.invalid:0", "https://torii.invalid/a?x=1",
            "https://torii.invalid/#value", "https://user@torii.invalid", "https://:pass@torii.invalid",
            "https:///missing", "ftp://torii.invalid",
        ]
        observed = []
        for url in urls:
            try:
                configured = client._parse_http_url(url, "test")[2]
            except client.ConfigError:
                configured = None
            result = subprocess.run(["zsh", "-fc", 'source scripts/common.sh; soraswap_url_origin "$1"', "zsh", url],
                                    cwd=ROOT, text=True, capture_output=True)
            observed.append([configured, result.stdout.rstrip("\n") if not result.returncode else None])
        program = """
def inputs : List Parsed := [""" + ",".join(map(parsed, urls)) + """]
#eval IO.println (Lean.toJson (inputs.map fun u => [origin true u,origin false u])).compress
"""
        self.assertEqual(evaluate(program), observed)

    def test_before_launch(self):
        # No call to curl. Record every attempted launch, then fail the
        # release deliberately so a refusal cannot mask an earlier send.
        shell = r"""
source scripts/common.sh
soraswap_release_curl_output() { return 1; }
record_launch() {
  print -r -- attempted > "$FIXTURE/status"
  [[ "$6" == --config ]] || return 70
  IFS= read -r captured < "$7" || return 71
  [[ "$captured" == "$(< "$FIXTURE/header")" ]] || return 72
  [[ "${@[-2]}" == -- && "${@[-1]}" == "$TARGET" ]] || return 73
  print -r -- sent > "$FIXTURE/status"
  return 7
}
SORASWAP_CURL_BIN=record_launch soraswap_curl_for_config "$FIXTURE/client.toml" -sS "$TARGET"
"""
        host = "https://torii.invalid"
        target = host + "/status"
        for config, url, login, password, launch in [
            (host, target, "u", "p:雪", True),
            (host + "./", target, "u", "p:雪", True),
            (host, "https://torii.invalid./status", "u", "p", False),
            (host, "https://torii.invalid:444/status", "u", "p", False),
            (host, "https://other.invalid/status", "u", "p", False),
            (host, "http://torii.invalid/status", "u", "p", False),
            ("http://torii.invalid", "http://torii.invalid/status", "u", "p", False),
            (host, target, "u:x", "p", False),
            (host, target, "u", "", False),
            (host, target, "u", "p\n", False),
        ]:
            with self.subTest(config=config, url=url, login=login, password=password), tempfile.TemporaryDirectory() as d:
                base = Path(d)
                path = base / "client.toml"
                path.write_text(f"""chain = "curl-auth-fixture"
network_id = "hash:32C903E5B3497E34C2B844EBFE8A39C19E6CF8F95D44C1FFB8BA9DCB42F91149#A2F0"
torii_url = {json.dumps(config)}
[account]
chain_discriminant = 991
[basic_auth]
web_login = {json.dumps(login)}
password = {json.dumps(password, ensure_ascii=False)}
""")
                path.chmod(0o600)
                data = {"basic_auth": {"web_login": login, "password": password}}
                (base / "header").write_text(client.curl_auth_directive(data))
                status = base / "status"
                env = {"PATH": os.environ["PATH"], "FIXTURE": d, "TMPDIR": d, "HOME": d, "TARGET": url}
                result = subprocess.run(["zsh", "-fc", shell], cwd=ROOT, env=env, capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(status.read_text().strip() if status.exists() else None,
                                 "sent" if launch else None, result.stderr)

    def test_correspondence(self):
        source = proof.echo.CLIENT.read_text()
        shell = proof.echo.SHELL.read_text()
        model = proof.MODEL.read_text()
        proof.check(source, shell, model)
        for index, before, after in [
            (0, 'set(auth) != {"web_login", "password"}', 'not auth'),
            (0, "ord(char) == 0x7F", "False"),
            (0, 'if ":" in login:', 'if ":" in password:'),
            (0, 'if scheme != "https":', 'if False:'),
            (0, "_validate_auth(data, scheme=parsed.scheme.lower())", '_validate_auth(data, scheme="https")'),
            (0, 'parsed.hostname.lower().rstrip(".")', "parsed.hostname.lower()"),
            (0, '"torii_origin": origin', '"torii_origin": torii_url'),
            (0, '"basic_auth_configured": auth is not None', '"basic_auth_configured": False'),
            (0, 'return data, opened, metadata', 'return {}, opened, metadata'),
            (1, '--format "$mode"', '--format metadata'),
            (1, 'host = parsed.hostname.lower()', 'host = parsed.hostname.lower().rstrip(".")'),
            (1, 'if [[ "$request_origin" != "$configured_origin" ]]', 'if false'),
            (2, 'scheme == "https"', 'scheme == "http"'),
            (2, '32 ≤ c.toNat', '31 ≤ c.toNat'),
            (2, 'clean login && clean password', 'clean login'),
            (2, 'if config then', 'if true then'),
            (2, 'out.filterMap target = [url]', 'True'),
            (2, 'u.scheme = "https" ∧ u.userinfo = false', 'True'),
            (2, 'authority false u = authority true config', 'True'),
            (2, 'saved line ≠ ""', 'True'),
            (2, 'validate scan.scheme second = some k.login', 'True'),
            (2, 'CurlBinding.Guarded [(true,bs)] s.password', 'True'),
        ]:
            with self.subTest(before=before):
                inputs = [source, shell, model]
                self.assertIn(before, inputs[index])
                inputs[index] = inputs[index].replace(before, after, 1)
                with self.assertRaises(ValueError):
                    proof.check(*inputs)
