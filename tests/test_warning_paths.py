# SPDX-License-Identifier: Apache-2.0
"""Offline synthetic paths with no signer loading, filesystem queries or network."""
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest
from unittest.mock import patch

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_warning_paths as proof
import serve_contract_console as console

REPO = Path("/Users/fixture/work/site")

PROGRAM = """
import Lean
import SoraSwap.WarningPaths
open SoraSwap SoraSwap.WarningPaths SoraSwap.WarningPaths.Projection

-- Both host callbacks deliberately ignore matches. WarningPaths supplies
-- the actual two scans and the basename used on the warning path.
def demo : DiagnosticText.Host :=
  ⟨"/Users/fixture/work/iroha", "/Users/fixture/work/site", "site", "/Users/fixture/work",
   fun _ => "unused", fun _ x => [.gap x]⟩

example : basename ("/Users/fixture/review" ++ "/" ++ "entry.toml") = "entry.toml" :=
  basename_after _ _ (by decide) (by decide) (by decide)
example : selected .runtime (some ':') "/tmp/dir/name".toList = false := by decide +kernel
example : selected .runtime (some '_') "/tmp/dir/name".toList = true := by decide +kernel
example : selected .localPath none "/Users/".toList = false := by decide +kernel
example : warning demo "/home/one" = "[local-path]/[user]" := by decide +kernel
example : warning demo "/Users/uno" = warning demo "/home/other/./" := by decide +kernel

theorem same : Related demo "/tmp/box/n" demo "/private/tmp/a/longer/n" := by
  apply Related.runtime
  change Paired .runtime none "/tmp/box/n".toList none "/private/tmp/a/longer/n".toList
  apply Paired.path
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact .endOf _ _

example : warning demo "/tmp/box/n" = warning demo "/private/tmp/a/longer/n" :=
  noninterference same
example (d : SignerDiagnostics.Display) (s t : Privacy.Secrets) :
    SignerDiagnostics.snapshot (display demo d) s (none, ["/tmp/box/n"]) =
      SignerDiagnostics.snapshot (display demo d) t (none, ["/private/tmp/a/longer/n"]) :=
  snapshot d s t none (.cons same .nil)
example : DiagnosticText.redact (instantiate demo) "/tmp/box/n" =
    DiagnosticText.redact (instantiate demo) "/private/tmp/a/longer/n" := diagnostic same rfl
example : DiagnosticText.replacePath "/a/a" "/a" ".." =
    DiagnosticText.replacePath "/long/long" "/long" ".." := by
  apply aliases
  exact .replace (xs := "/a".toList) (ys := "/long".toList) (by decide) (by decide)
    (.replace (xs := []) (ys := []) (by decide) (by decide) .done)

def exposed (s : String) := [basename s, warning demo s]
def comparePaths (text : String) : IO Unit := do
  let .ok j := Lean.Json.parse text | throw (IO.userError "bad sample table")
  let .ok xs := (Lean.fromJson? j : Except String (List String)) | throw (IO.userError "bad samples")
  IO.println (Lean.toJson (xs.map exposed)).compress
"""


def evaluate(samples):
    build_lean_modules("SoraSwap.WarningPaths")
    program = PROGRAM + "#eval comparePaths " + json.dumps(json.dumps(samples)) + "\n"
    run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                         cwd=ROOT / "formal", input=program, text=True, capture_output=True)
    if run.returncode:
        raise AssertionError((run.stdout + run.stderr)[:1800])
    return json.loads(run.stdout)


class WarningPaths(unittest.TestCase):
    def test_scans_and_posix_names(self):
        samples = [
            "", ".", "..", "/", "/./", "/tmp/", "tmp", "/tmp/.", "/tmp/..", "/tmp/a/./.",
            "/tmp/a/..//", "/tmp/a//b/./c/.//", "/tmp/foo\\user\\config", "/private/tmp//.//",
            "/private/var/folders/token/name", "/var/folders/dir/", "/Users/fixture/x",
            "several /tmp/a/name, /Users/fixture/a.log, /tmp/b/name",
            "prefix /Users/fixture/usr/.././abc/./", "/tmp/a/Users/b/title /Users/u/tmp/x/title",
            f"{REPO}/asset/name", f"{REPO.parent}/iroha/log", f"{REPO.parent}/other/log",
            f"{REPO}name {REPO} {REPO}/{REPO}/example", "file:///Users/fixture/foo/name",
            "Unicode /Users/試験/標本 🧪 /private/tmp/é/é", "a/tmp/x/f /home/guest/private/leaf",
        ]
        spaces = [chr(n) for n in range(0x110000) if chr(n).isspace()]
        starts = ["/tmp/", "/private/tmp/", "/var/folders/", "/private/var/folders/", "/Users/", "/home/"]
        for before in ["a", "Z", "0", "9", "/", ":", "_", "*", "é", " ", "-", "[", "#"]:
            samples.extend(before + start + "p/leaf" for start in starts)
        for end in spaces + ['"', ",", "}", "]", "|", "'", "?", ";", "/", "\\", "\x00"]:
            samples.extend(start + "dir/x" + end + "after/name" for start in starts)
        rng = random.Random(1725)
        pieces = starts + ["x", "a.", ".", "..", "/", "/a/b/", "  ", ",", ":", "/home/", str(REPO)]
        for _ in range(70):
            samples.append("".join(rng.choice(pieces) for _ in range(rng.randrange(1, 10))))
        rows = evaluate(samples)
        with patch.object(console, "REPO_ROOT", REPO):
            for x, pair in zip(samples, rows, strict=True):
                with self.subTest(sample=x):
                    self.assertEqual(pair, [Path(x).name, console.redact_local_warning_paths(x)])

    def test_warning_snapshot_catalog_and_diagnostic_consumers(self):
        def outputs(person, key):
            rows = [f"read /Users/{person}/data/review.log",
                    f"lookup /private/tmp/{person}/session/query.json",
                    f"at {REPO}/component/view", "public"]
            signer = console.SignerBinding("local", Path(f"/Users/{person}/local.toml"), None, None, None,
                                           key, None, None, rows)
            snapshot = console.signer_snapshot(signer)
            state = console.ContractConsoleState(REPO, {"local": signer})
            with patch.object(Path, "is_dir", return_value=True), patch.object(Path, "glob", return_value=[]), \
                    patch.object(console, "safe_read_json", return_value=None), \
                    patch.object(console, "required_contract_keys_from_repo", return_value=[]):
                self.assertEqual(state.load_environment("local")["signer"], snapshot)
            self.assertEqual(snapshot["config_path"], "local.toml")
            self.assertEqual(snapshot["warnings"], ["read [local-path]/review.log",
                                                     "lookup [runtime-path]/query.json",
                                                     "at site/component/view", "public"])
            diagnostic = console.redact_diagnostic_text(f"token={key} {rows[0]}")
            self.assertEqual(diagnostic, "token=[redacted] read [local-path]/review.log")
            return snapshot, diagnostic

        with patch.object(console, "REPO_ROOT", REPO):
            self.assertEqual(outputs("example", "sample-A"), outputs("a-longer-name", "sample-B"))

    def test_what_remains_public(self):
        examples = {
            "/Users/testing": "[local-path]/[user]",
            "/Users/testing/.": "[local-path]/[user]",
            "/home/guest": "[local-path]/[user]",
            "/home//guest/./": "[local-path]/[user]",
            "/home/user/private/name": "[local-path]/name",
            "/tmp/private/customer-id": "[runtime-path]/customer-id",
            "/Users/testing/folder/../": "[local-path]/..",
            "/tmp/shared room/name": "[runtime-path]/shared room/name",
            "/Users/user/file,visible/tail": "[local-path]/file,visible/tail",
            str(REPO.parent / "iroha/bin"): "../iroha/bin",
            str(REPO / "config/private.toml"): "site/config/private.toml",
            str(REPO.parent / "unrelated/deeper/path"): "../unrelated/deeper/path",
            str(REPO) + "Prefix": "sitePrefix",
        }
        for unchanged in ("file:///Users/sample/u/f", "file:/tmp/name/file",
                          "http://public.invalid/Users/path/x", "x/tmp/data/f", "/tmp/", "C:\\data\\file"):
            examples[unchanged] = unchanged
        with patch.object(console, "REPO_ROOT", REPO):
            for raw, expected in examples.items():
                with self.subTest(raw=raw):
                    self.assertEqual(console.redact_local_warning_paths(raw), expected)

    def test_console_drift(self):
        source, model = proof.CONSOLE.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for before, after in (
            ("from pathlib import Path", "from pathlib import PurePath as Path"),
            ("REPO_ROOT = Path(__file__).resolve().parent.parent", "REPO_ROOT = Path('/tmp')"),
            ("LOCAL_RUNTIME_PATH_RE = re.compile", "LOCAL_RUNTIME_PATH_RE = None\nLOCAL_RUNTIME_PATH_RE = re.compile"),
            ("(REPO_ROOT.parent, \"..\"),", "(REPO_ROOT.parent, str(REPO_ROOT.parent)),"),
            ("A-Za-z0-9:/", "A-Za-z0-9"),
            ("(?:Users|home)", "Users"),
            ("warning_path_name(match.group('path'))", "match.group('path')"),
            ('return "[user]"', "return path.name"),
            ("redacted = LOCAL_USER_PATH_RE.sub(", "redacted = LOCAL_RUNTIME_PATH_RE.sub("),
            ("redacted = redact_local_warning_paths(str(message))", "redacted = str(message)"),
            ('"warnings": [redact_local_warning_paths(warning) for warning in signer.warnings]',
             '"warnings": signer.warnings'),
            ('"warnings": warnings,', '"warnings": signer.warnings,'),
            ("config_label = resolved_path.name", "config_label = str(resolved_path)"),
        ):
            with self.subTest(change=before):
                self.assertIn(before, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(before, after, 1), model)

    def test_lean_drift(self):
        source, model = proof.CONSOLE.read_text(), proof.MODEL.read_text()
        for term in ('"/private/tmp/"', "8232,8233", "x.isAlphanum", "root.length", "lastPart xs",
                     "dropWhile body", "path.getLast?", "scan .localPath", "xs.map (warning h)",
                     "Paired .runtime", "h.parent.toList", "visibleName (String.ofList (matched a xs))",
                     'root == "home"', 'if home s then "[user]"'):
            with self.subTest(change=term):
                self.assertIn(term, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(term, "changed", 1))
        with self.assertRaises(ValueError):
            proof.check(source, model, diagnostic_text=proof.diagnostic.MODEL.read_text().replace(
                'replacePath first h.repo h.repoName', 'first'))
        with self.assertRaises(ValueError):
            proof.check(source, model, signer_model=proof.signer.MODEL.read_text().replace(
                "d.warnings report.2", "String.join report.2"))


if __name__ == "__main__":
    unittest.main()
