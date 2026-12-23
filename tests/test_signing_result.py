"""Offline comparison of the signing result gate with synthetic process observations."""
import base64
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import traceback
import unittest
from contextlib import redirect_stderr, redirect_stdout
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_signing_result as proof
import iroha_canonical_request_auth as auth
from lean_test_support import build_lean_modules

KEY = "802620" + "11" * 32
PUBLIC = "ed0120" + "22" * 32
CONTEXTS = ("detached transaction signing", "canonical account request signing")
MSG = bytes(range(32))
RAW = bytes(range(64))
TEXT = base64.b64encode(RAW).decode()
MARKER = "synthetic/private/diagnostic"
OUTPUTS = {"ok": RAW, "exit": RAW, "long": RAW + b"!", "short": RAW[:-1], "empty": b""}


def child(mode):
    if mode == "missing":
        return ".missing"
    if mode not in OUTPUTS:
        return '.failure "synthetic/private/diagnostic"'
    return f".exited {int(mode == 'exit')} {list(OUTPUTS[mode])} [33,44]"


def evaluate(cases):
    build_lean_modules("SoraSwap.SigningResult")
    program = f"""import SoraSwap.SigningResult
open SoraSwap.SigningResult.Projection SoraSwap.SigningBoundary SoraSwap.SigningFiles
def key : Seed := ⟨List.replicate 32 17, by decide⟩
def pub : Seed := ⟨List.replicate 32 34, by decide⟩
def message : Bytes := {list(MSG)}
def raw : Bytes := {list(RAW)}
def codec : Codec :=
  ⟨fun b => if b = raw then "{TEXT}" else "",
   fun s => if s = "{TEXT}" then some raw else none⟩
def runCase (ctx : String) (a b : Child) (privateOK publicOK : Bool) : String :=
  let runner : RunTool := fun args =>
    if args = [der key, message] then a
    else if args = [publicDer pub, message, raw] then b else .failure "wrong inputs"
  match sign codec runner ctx (if privateOK then some key else none)
      (if publicOK then some pub else none) message with
  | .ok s => "return " ++ s
  | .error s => "error " ++ s
"""
    rows = [f'runCase "{ctx}" ({child(a)}) ({child(b)}) {str(sk).lower()} {str(pk).lower()}'
            for ctx, a, b, sk, pk in cases]
    program += "#eval [" + ",\n".join(rows) + "]\n"
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", input=program, capture_output=True, text=True)
    if result.returncode:
        raise AssertionError(result.stdout[:1300] + result.stderr)
    return json.loads(result.stdout)


class SigningResult(unittest.TestCase):
    def observe(self, ctx, a, b, sk, pk):
        modes, phase = [a, b], -1
        actual_file = auth._anonymous_regular_file

        def lookup(tool):
            nonlocal phase
            phase += 1
            self.assertEqual(tool, "openssl")
            return None if modes[phase] == "missing" else "stub"

        def close_failure():
            raise OSError(5, "failure", MARKER)

        def stage(files, payload):
            if modes[phase] == "staging":
                raise OSError(5, "failure", MARKER)
            if modes[phase] == "cleanup":
                files.callback(close_failure)
            return actual_file(files, payload)

        def invoke(command, **options):
            self.assertEqual(options["env"], {})
            self.assertEqual(options["stdin"], subprocess.DEVNULL)
            self.assertEqual(options["stdout"], subprocess.PIPE)
            self.assertEqual(options["stderr"], subprocess.DEVNULL)
            self.assertTrue(options["close_fds"])
            self.assertFalse(options["check"])
            descriptors = options["pass_fds"]
            self.assertEqual([s for s in command if s.startswith("/dev/fd/")],
                             [f"/dev/fd/{fd}" for fd in descriptors])
            expected = [bytes.fromhex("302e020100300506032b657004220420" + KEY[6:]), MSG]
            if phase == 1:
                expected = [bytes.fromhex("302a300506032b6570032100" + PUBLIC[6:]), MSG, RAW]
            self.assertEqual([os.pread(fd, 1024, 0) for fd in descriptors], expected)
            mode = modes[phase]
            if mode == "timeout":
                raise subprocess.TimeoutExpired(MARKER, 10, output=MARKER.encode())
            if mode == "spawn":
                raise OSError(5, "failure", MARKER)
            if mode == "cleanup":
                mode = "ok"
            return subprocess.CompletedProcess(command, int(mode == "exit"), OUTPUTS[mode], MARKER.encode())

        stream = io.StringIO()
        with (patch.object(auth.shutil, "which", side_effect=lookup),
              patch.object(auth, "_anonymous_regular_file", side_effect=stage),
              patch.object(auth.subprocess, "run", side_effect=invoke),
              redirect_stdout(stream), redirect_stderr(stream)):
            try:
                result = "return " + auth.sign_ed25519_message(
                    KEY if sk else MARKER, PUBLIC if pk else MARKER, MSG, context=ctx)
            except ValueError as exc:
                self.assertNotIn(MARKER, traceback.format_exc())
                result = "error " + str(exc)
        self.assertEqual(stream.getvalue(), "")
        self.assertNotIn(MARKER, result)
        self.assertEqual(phase, -1 if not sk else int(pk and a == "ok"))
        return result

    def test_sign_and_verify_result_conformance(self):
        cases = []
        for ctx in CONTEXTS:
            for mode in [*OUTPUTS, "timeout", "spawn", "staging", "cleanup", "missing"]:
                cases.extend([(ctx, mode, "ok", True, True), (ctx, "ok", mode, True, True)])
            cases.extend([(ctx, "ok", "ok", False, True), (ctx, "ok", "ok", True, False)])
        expected = evaluate(cases)
        self.assertEqual(len(cases), len(expected))
        for args, value in zip(cases, expected):
            with self.subTest(args=args):
                self.assertEqual(self.observe(*args), value)

    def test_noncanonical_or_wrong_size_inputs_never_reach_verification(self):
        alias = TEXT[:-3] + "x=="
        self.assertNotEqual(alias, TEXT)
        self.assertEqual(base64.b64decode(alias, validate=True), RAW)
        with patch.object(auth, "_run_openssl_pkeyutl") as run:
            for text in [alias, TEXT + "\n", "!!!", "", base64.b64encode(RAW[1:]).decode()]:
                self.assertFalse(auth.verify_ed25519_signature_b64(PUBLIC, MSG, text))
            run.assert_not_called()

    def test_projection_drift(self):
        inputs = [p.read_text() for p in (proof.AUTH, proof.CONSOLE, proof.MODEL, proof.BOUNDARY)]
        proof.check(*inputs)
        for i, old, new in [
            (0, "signed.returncode != 0", "False"),
            (0, "len(signed.stdout) != 64", "False"),
            (0, "return verified.returncode == 0", "return True"),
            (0, "return signature_b64", "return signed.stderr"),
            (0, "signature_b64 = base64.b64encode(signed.stdout)", "signature_b64 = base64.b64encode(signed.stderr)"),
            (0, "validate=True", "validate=False"),
            (0, 'decode("ascii") != signature_b64', 'decode("ascii") != signature_b64.strip()'),
            (0, "[public_der, message, signature]", "[public_der, signature, message]"),
            (0, "/dev/fd/{fd2}", "/dev/fd/{fd1}"),
            (0, "except OSError:", "except KeyError:"),
            (0, "from None", "from RuntimeError()"),
            (0, 'raise ValueError(f"local {context} failed")', "raise ValueError(signed.stderr)"),
            (0, "302a300506032b6570032100", "302a300506032b6570032101"),
            (1, 'context="detached transaction signing"', "context=private_key"),
            (2, "code ≠ 0 ∨", "False ∨"),
            (2, "c.encode raw ≠ text", "False"),
            (2, "run [publicDer key, msg, raw]", "run [publicDer key, raw, msg]"),
            (2, ".error unmatched", ".ok text"),
            (3, "0x30, 0x2e", "0x30, 0x2f"),
        ]:
            with self.subTest(old=old):
                self.assertIn(old, inputs[i])
                altered = inputs.copy()
                altered[i] = altered[i].replace(old, new)
                with self.assertRaises(ValueError):
                    proof.check(*altered)


if __name__ == "__main__":
    unittest.main()
