# SPDX-License-Identifier: Apache-2.0
"""Compare emitted write traces with CurlDelivery using synthetic descriptors."""
import argparse
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_curl_delivery as proof
import secure_client_config as client
from lean_test_support import build_lean_modules


def stamp(ino, *, dev=7, kind=0o100000, links=1, uid=9):
    return os.stat_result((kind | 0o600, ino, dev, links, uid, 0, 0, 0, 0, 0))


def lean_stamp(fd):
    return f"⟨{fd.st_dev},{fd.st_ino},{fd.st_uid},0,{fd.st_mode & 0o170000},384,{fd.st_nlink},0,0,0⟩"


PROGRAM = """import SoraSwap.CurlDispatch
open SoraSwap SoraSwap.CurlDelivery
def targetId : Target → Nat
  | .body p => if p = "first" then 10 else 11
  | .stdout => 1
  | .stderr => 2
def trial (ss : List Sample) (first : Privacy.Bytes) : List (List (List Nat)) :=
  let d : Delivery := ⟨9,⟨7,4,9,0,32768,384,1,0,0,0⟩,["first","second"],ss⟩
  let x : CurlRelease.Capture := ⟨(true,[1,2,3]),(true,[4,5]),(true,[6]),
    [(true,first),(true,[8,9,10])]⟩
  let k : ClientEcho.Credentials := ⟨some "ab",none,[]⟩
  let result := deliver d (CurlDispatch.dispatch d.paths ⟨id,id,id⟩ k (some [10]) x true true)
  [[if result.1 then 1 else 0]] :: result.2.map (fun e =>
    [targetId e.target] :: e.chunks.map (List.map UInt8.toNat))
"""


class CurlDelivery(unittest.TestCase):
    def test_writer_traces(self):
        build_lean_modules("SoraSwap.CurlDispatch")
        commands, observed = [], []
        targets = {"first": 10, "second": 11}
        opened = {10: stamp(1), 11: stamp(2)}
        config = stamp(4)
        original_writer = client.write_curl_bytes

        def trial(first=b"\xff\x00\x07", *, issue=None, who=10, cut=0, width=1, changed=None):
            files = [b"\x01\x02\x03", b"\x04\x05", b"\x06", first, b"\x08\x09\x0a"]
            args = argparse.Namespace(staged=list(range(len(files))), targets=list(targets), status=0)
            traces, counts = [], {fd: [] for fd in [10, 11, 1, 2]}
            stats = {**opened, **({who: changed} if changed else {})}

            def start(path, flags, mode):
                self.assertFalse(flags & os.O_TRUNC)
                self.assertTrue(flags & os.O_NOFOLLOW)
                self.assertEqual(mode, 0o600)
                if targets[path] == who and issue == "open":
                    raise OSError("fixture")
                return targets[path]

            def truncate(fd, offset):
                self.assertEqual(offset, 0)
                traces.append([[fd]])
                if fd == who and issue == "truncate":
                    raise OSError("fixture")

            def begin(fd, raw):
                if fd in (1, 2):
                    traces.append([[fd]])
                original_writer(fd, raw)

            def write(fd, view):
                self.assertEqual(traces[-1][0], [fd])
                if fd == who and len(counts[fd]) == cut:
                    if issue == "write":
                        raise OSError("fixture")
                    if issue == "zero":
                        counts[fd].append(0)
                        return 0
                chunk = list(view[:width])
                traces[-1].append(chunk)
                counts[fd].append(len(chunk))
                return len(chunk)

            def close(fd):
                if fd == who and issue == "close":
                    raise OSError("fixture")

            with (patch.object(client.os, "fdopen", return_value=io.BytesIO(b"\n")),
                  patch.object(client, "read_curl_file", side_effect=lambda i, *_: files[i]),
                  patch.object(client.os, "geteuid", return_value=9),
                  patch.object(client.os, "open", side_effect=start),
                  patch.object(client.os, "fstat", side_effect=stats.__getitem__),
                  patch.object(client.os, "ftruncate", side_effect=truncate),
                  patch.object(client, "write_curl_bytes", side_effect=begin),
                  patch.object(client.os, "write", side_effect=write),
                  patch.object(client.os, "close", side_effect=close)):
                code = client.release_curl_output(args, {"account": {"private_key": "ab"}}, config)
            self.assertEqual(code, 1 if first == b"ab" else 4 if issue else 0)
            observed.append([[[int(code == 0)]], *traces])
            samples = []
            for fd in (10, 11, 1, 2):
                failure = issue if fd == who else None
                stat = "none" if fd in (1, 2) or failure == "open" else "some " + lean_stamp(stats[fd])
                truncate_ok = str(failure != "truncate").lower()
                close_ok = str(failure != "close").lower()
                samples.append(f"⟨{stat},{truncate_ok},{counts[fd]},{close_ok}⟩")
            commands.append("trial [" + ",".join(samples) + f"] {list(first)}")

        for width in (1, 2, 5):
            trial(width=width)
        trial(first=b"")
        trial(first=b"ab")
        for who in (10, 11, 1, 2):
            for issue in ("zero", "write"):
                for cut in range(2 if who == 2 else 3):
                    trial(who=who, issue=issue, cut=cut)
        for who in (10, 11):
            for issue in ("open", "truncate", "close"):
                trial(who=who, issue=issue)
            for changed in (config, stamp(1, links=2), stamp(1, uid=4), stamp(1, kind=0o040000)):
                trial(who=who, issue="guard", changed=changed)
            trial(who=who, changed=stamp(config.st_ino, dev=8))

        program = PROGRAM + "#eval [" + ",\n".join(commands) + "]\n"
        lean = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                              cwd=ROOT / "formal", text=True, input=program, capture_output=True)
        self.assertEqual(lean.returncode, 0, lean.stdout + lean.stderr)
        self.assertEqual(json.loads(lean.stdout), observed)

    def test_capture_and_writer_bindings(self):
        source = proof.echo.CLIENT.read_text()
        shell, model = proof.echo.SHELL.read_text(), proof.MODEL.read_text()
        anchor = "def main() -> int:"
        self.assertEqual(source.count(anchor), 1)
        names = ("complete_fanout", "read_curl_file", "write_curl_bytes", "write_curl_body",
                 "release_curl_output", "identity", "_open_regular_nofollow", "_check_owned_output",
                 "_read_complete", "memoryview", "stat")
        # Leave the reviewed functions untouched while changing the names they use.
        for statement in (
            *(f"{name} = {name}" for name in names),
            "async def write_curl_body(): pass",
            "import os as stat",
            "from stat import S_ISREG as complete_fanout",
            "stat.S_ISREG = stat.S_ISREG",
            "os.path.samestat = os.path.samestat",
            "del write_curl_bytes",
        ):
            with self.subTest(statement=statement), self.assertRaisesRegex(ValueError, "curl"):
                proof.check(source.replace(anchor, statement + "\n\n" + anchor), shell, model)
        for replacement in ("", "import stat\nimport stat"):
            with self.subTest(replacement=replacement), self.assertRaisesRegex(ValueError, "curl"):
                proof.check(source.replace("import stat\n", replacement + "\n"), shell, model)

    def test_projection_and_claims(self):
        source, shell, model = proof.echo.CLIENT.read_text(), proof.echo.SHELL.read_text(), proof.MODEL.read_text()
        proof.check(source, shell, model)
        for old, new in (
            ("files[3:] + files[:2]", "files[:2] + files[3:]"),
            ("grouped.setdefault(target, []).append(body)", "grouped[target] = [body]"),
            ('b"".join(bodies)', 'b"-".join(bodies)'),
            ("view = view[written:]", "view = view[written + 1:]"),
            ("os.O_NOFOLLOW | os.O_NONBLOCK", "os.O_TRUNC"),
            ("os.path.samestat(opened, config)", "False"),
            ("os.ftruncate(fd, 0)", "pass"),
            ("write_curl_bytes(2, files[1])", "write_curl_bytes(2, files[2])"),
        ):
            with self.subTest(source=old), self.assertRaises(ValueError):
                self.assertIn(old, source)
                proof.check(source.replace(old, new), shell, model)
        for old, new in (
            ("fd.ino == config.ino", "false"),
            ("raw.drop n", "raw"),
            ("(false,[e])", "(true,[e])"),
            ("result.1 && sample.closeOK", "result.1"),
            ("List.IsPrefix e.chunks.flatten j.2", "True"),
            ("e.target = j.1", "True"),
            ("(fd.dev ≠ config.dev ∨ fd.ino ≠ config.ino)", "True"),
            ("∀ word, SignerSpelling.Spelling", "∃ word, SignerSpelling.Spelling"),
            ("¬ List.IsInfix (utf8 password) view", "True"),
            ("observe (deliver d ys)", "observe (deliver d xs)"),
        ):
            with self.subTest(model=old), self.assertRaises(ValueError):
                self.assertIn(old, model)
                proof.check(source, shell, model.replace(old, new))
