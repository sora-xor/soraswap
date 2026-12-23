# SPDX-License-Identifier: Apache-2.0
"""Exercise protected request parsing without credentials or network calls."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
URL = "https://torii.invalid/v1/status"
OTHER = "https://unrelated.invalid/"

SHELL = r"""
source scripts/common.sh
soraswap_inspect_client_config() { print -r -- https://torii.invalid; print -r -- fixture; }
public_env_for_config() { print -r -- testnet; }
soraswap_secure_temp_file() {
  if [[ "$1" == curl-response ]]; then
    local number=0
    [[ ! -e "$FIXTURE/count" ]] || number="$(< "$FIXTURE/count")"
    print -r -- "$(( number + 1 ))" > "$FIXTURE/count"
    print -r -- "$FIXTURE/$1.$number"
  else
    print -r -- "$FIXTURE/$1"
  fi
}
soraswap_secure_unlink_owned_files() { return 0; }
soraswap_release_curl_output() {
  IFS= read -r line <&3
  [[ "$line" == fixture ]]
}
record_request() {
  [[ "$1" == -q && "$2" == --globoff && "$3" == --compressed && "$4" == --dump-header &&
     "$5" == "$FIXTURE/curl-headers" && "$6" == --config ]] || return 25
  IFS= read -r line < "$7"
  [[ "$line" == fixture ]] || return 26
  shift 7
  builtin printf '%s\0' "$@" > "$FIXTURE/request"
}
SORASWAP_CURL_BIN=record_request soraswap_curl_for_config unused "$@"
"""

LEAN = r"""
import Lean
import SoraSwap.CurlPlan
open SoraSwap.CurlPlan Projection
def origin (s : String) := if s == "https://torii.invalid/v1/status"
  then some "https://torii.invalid" else none
def plan (args : List String) : Option (List String) := do
  let ps := split args
  guard (accepted origin "https://torii.invalid" ps)
  let out ← stage ps ((List.range (ps.filterMap file).length).map fun i => "CAPTURE." ++ toString i)
  let opts := out.flatMap fun p => match p with
    | .flag name => [name]
    | .pair name value => [name, value]
    | _ => []
  return opts ++ ["--"] ++ out.filterMap target
#eval IO.println (Lean.toJson ((CASES : List (List String)).map plan)).compress
"""


class CurlPlan(unittest.TestCase):
    def test_inspection_hidden_from_trace_and_children(self):
        shell = r"""
source scripts/common.sh
soraswap_inspect_client_config() {
  print -r -- https://torii.invalid
  print -r -- 'header = "Authorization: Basic private_marker"'
}
public_env_for_config() { print -r -- testnet; }
export auth_line=outer_auth inspected=outer_inspection
setopt allexport xtrace
soraswap_curl_for_config unused -fsS https://torii.invalid/v1/status
[[ -o xtrace && -o allexport && "$auth_line" == outer_auth && "$inspected" == outer_inspection ]]
"""
        with tempfile.TemporaryDirectory() as tmp:
            curl = Path(tmp) / "capture"
            curl.write_text(r"""#!/bin/zsh -f
[[ -z "${auth_line+x}${inspected+x}" ]] || exit 71
[[ "$6" == --config ]] || exit 72
IFS= read -r captured < "$7"
[[ "$captured" == 'header = "Authorization: Basic private_marker"' ]] || exit 73
print -r -- received
""")
            curl.chmod(0o700)
            # Use a stand-in for the scanner to read the separate private pipe.
            release = """
soraswap_release_curl_output() {
  IFS= read -r received <&3
  [[ "$received" == 'header = "Authorization: Basic private_marker"' ]] || return 1
  command cat "$5"
}
"""
            shell = shell.replace("export auth_line=", release + "export auth_line=")
            result = subprocess.run(["zsh", "-fc", shell], cwd=ROOT, text=True,
                                    env={**os.environ, "SORASWAP_CURL_BIN": str(curl), "TMPDIR": tmp},
                                    capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout, "received\n")
            self.assertNotIn("private_marker", result.stderr)

    def test_protected_policy_and_emission(self):
        good = [
            [URL], ["--url=" + URL], ["--silent", "--show-error", "--url", URL],
            ["-fsS", "--max-time", "0.5", URL], ["-sS", "-X", "GET", URL],
            ["--request", "POST", "--data-binary", "@-", URL],
            ["-sS", "-H", "Content-Type: application/json", "--header=Accept: application/json",
             "-H", "MCP-Protocol-Version: 2026-07-28", "-H", "Mcp-Method: tools/list",
             "--data-binary", '{"method":"tools/list"}', "-w", r"\n%{http_code}", URL],
            ["-o", "/dev/null", "-w", "%{http_code}", URL],
            [URL, "--output=target", "--write-out", "\n%{http_code}"],
            ["--output", "an output", "--header", "Accept: application/json", URL],
            ["-o", "-", "-f", URL], ["-o", "a", "-o", "b", URL],
        ]
        bad = [
            [], [OTHER], [URL, URL], ["--url", URL, OTHER], ["--url", "--silent", URL],
            ["--data-binary", URL], ["--data-binary", "@other", URL],
            ["-w", "not a status", URL], [URL, "--output="], ["-o", "name#1", URL],
            ["--max-time", "unbounded", URL], ["--max-time", "2.", URL],
            ["-H", "Host: other.invalid", URL], ["--header", "unapproved", URL],
            ["-H", "Accept: application/json\nOther: x", URL], [URL, "-H"],
            ["--request", "unapproved", URL], ["--unknown", URL], ["unrelated.invalid", URL],
        ]
        cases = good + bad
        build_lean_modules("SoraSwap.CurlPlan")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=LEAN.replace("CASES", json.dumps(cases)),
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for args, plan in zip(cases, json.loads(result.stdout), strict=True):
            with self.subTest(args=args), tempfile.TemporaryDirectory() as tmp:
                self.assertEqual(plan is not None, args in good)
                command = subprocess.run(["zsh", "-fc", SHELL, "fixture", *args], cwd=ROOT,
                                         env={**os.environ, "FIXTURE": tmp}, capture_output=True)
                path = Path(tmp) / "request"
                if plan is None:
                    self.assertFalse(path.exists())
                    self.assertNotEqual(command.returncode, 0)
                else:
                    self.assertEqual(command.returncode, 0, command.stderr)
                    self.assertEqual(path.read_bytes().decode().split("\0")[:-1],
                                     [x.replace("CAPTURE.", tmp + "/curl-response.") for x in plan])
