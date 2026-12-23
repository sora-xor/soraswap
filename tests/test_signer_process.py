# SPDX-License-Identifier: Apache-2.0
"""Exercise signer launches with temporary files, published keys and offline children."""
import base64
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from check_ed25519_derivation import VECTORS
from check_identifier_frames import account
import check_signer_process as proof
import iroha_canonical_request_auth as auth
import serve_contract_console as console


class SignerProcesses(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.file = self.root / "keys" / "client[1].toml"
        self.file.parent.mkdir()
        self.file.touch(mode=0o600)
        self.file.write_text("fixture = true\n")

    def test_production_uses_own_index_and_literal_name(self):
        git = shutil.which("git")
        self.assertIsNotNone(git)

        def command(*args):
            subprocess.run([git, "-C", self.root, *args], env={}, stdin=subprocess.DEVNULL, check=True)

        command("init", "-q")
        (self.root / ".gitignore").write_text("keys/\n")
        other = self.file.with_name("client1.toml")
        other.write_text("fixture = true\n")
        command("add", "-f", "--", other)
        # The other tracked file matches the glob but not the literal path.
        self.assertEqual(console.read_signer_config_secure(self.file, "production", self.root),
                         {"fixture": True})
        command("--literal-pathspecs", "add", "-f", "--", self.file)
        with patch.dict(os.environ, GIT_INDEX_FILE=str(self.root / "unused-index")):
            with self.assertRaisesRegex(ValueError, "untracked"):
                console.read_signer_config_secure(self.file, "production", self.root)

    def test_git_denials_before_open(self):
        ok = [(0, b"true\n"), (0, b""), (0, b"")]
        for i, result in [(0, (1, b"true\n")), (0, (0, b"false\n")), (1, (128, b"")),
                          (1, (0, b"tracked\0")), (2, (1, b"")), (2, (-9, b""))]:
            replies = [subprocess.CompletedProcess([], code, out) for code, out in [*ok[:i], result]]
            with (self.subTest(i=i, result=result),
                  patch.object(console.subprocess, "run", side_effect=replies) as run,
                  patch.object(console.os, "open", side_effect=AssertionError("opened signer"))):
                with self.assertRaises(ValueError):
                    console.read_signer_config_secure(self.file, "production", self.root)
                self.assertEqual(run.call_count, i + 1)
                for call in run.call_args_list:
                    self.assertEqual(call.kwargs["env"], {})
                    self.assertEqual(call.kwargs["stdin"], subprocess.DEVNULL)
                    self.assertEqual(call.kwargs["stderr"], subprocess.DEVNULL)
                    self.assertTrue(call.kwargs["close_fds"])

    def test_explicit_inputs_only(self):
        # The parent's unrelated descriptor is deliberately inheritable. Each
        # child must see neither that handle nor the canaries in the environment.
        unrelated = self.enterContext(tempfile.TemporaryFile())
        fd = unrelated.fileno()
        os.set_inheritable(fd, True)
        seed, public = VECTORS[0]
        identity = account(369)[0]
        network = "hash:" + "AB" * 32 + "#B99E"
        tx = "ab" * 32
        program = f"""#!{sys.executable} -I
import json, os, stat, sys
for key in ['SORASWAP_TEST_MARKER', 'SORASWAP_CONTRACT_DEPLOY_BIN', 'OPENSSL_CONF', 'PATH']:
    assert key not in os.environ
try:
    os.fstat({fd})
except OSError:
    pass
else:
    raise RuntimeError('unexpected inherited fd')
if sys.argv[1] == 'verify-call':
    data = sys.stdin.buffer.read()
    end = 4 + int.from_bytes(data[:4], 'little')
    assert data[end:] == b'fixture transaction'
    assert json.loads(data[4:end])['authority'] == {identity!r}
    print(json.dumps(dict(network_id={network!r}, tx_hash_hex={tx!r})))
else:
    assert stat.S_ISCHR(os.fstat(0).st_mode)
    assert os.fstat(0).st_rdev == os.stat(os.devnull).st_rdev
    if sys.argv[1] == '--output-format':
        assert sys.argv[-1] == 'ed0120{public}'
        print({identity!r})
    else:
        assert sys.argv[1] == 'pkeyutl'
        fds = [int(s.split('/')[-1]) for s in sys.argv if s.startswith('/dev/fd/')]
        blobs = [os.read(n, 4096) for n in fds]
        if sys.argv[2] == '-sign':
            assert blobs == [bytes.fromhex('302e020100300506032b657004220420{seed}'), b'fixture']
            sys.stdout.buffer.write(b'r' * 64)
        else:
            assert sys.argv[2] == '-verify'
            assert blobs == [bytes.fromhex('302a300506032b6570032100{public}'), b'fixture', b'r'*64]
"""
        for name in ["openssl", "iroha", "check-intent"]:
            tool = self.root / name
            tool.write_text(program)
            tool.chmod(0o700)
        with patch.dict(os.environ, PATH=str(self.root), SORASWAP_TEST_MARKER="private",
                        OPENSSL_CONF="unused", SORASWAP_CONTRACT_DEPLOY_BIN="check-intent",
                        SORASWAP_IROHA_CLI_BIN=str(self.root / "iroha")):
            self.assertEqual(console.derive_authority_from_public_key("ed0120" + public, "testnet", 369),
                             (identity, None))
            signature = auth.sign_ed25519_message("802620" + seed, "ed0120" + public,
                                                  b"fixture", context="fixture")
            self.assertEqual(signature, base64.b64encode(b"r" * 64).decode())
            signer = SimpleNamespace(config_path=self.file, network_id=network)
            prepared = dict(stable=dict(fee_payment={}, code_hash_hex=tx, payload_digest_hex=tx),
                            transaction_payload_b64=base64.b64encode(b"fixture transaction").decode(),
                            signing_message=b"x" * 32, creation_time_ms=1)
            self.assertEqual(console.verify_local_call_intent(
                self.root, "testnet", signer, dict(authority=identity), prepared, self.root / "fixture.to"), tx)

    def test_process_projection_rejects_drift(self):
        sources = [p.read_text() for p in [proof.CONSOLE, proof.AUTH, proof.MODEL]]
        proof.check(*sources)
        for index, original, changed in [
            (0, "env={}, input=verifier_input", "env=os.environ, input=verifier_input"),
            (0, "git = shutil.which", "git = os.environ.get"),
            (0, "str(signer.config_path)", "str(signer.private_key)"),
            (0, "repository_check.returncode != 0", "False"),
            (0, 'tracked_check.stdout != b""', "False"),
            (0, "ignored_check.returncode != 0", "ignored_check.returncode == 1"),
            (0, '"--literal-pathspecs", ', ""),
            (0, '"--no-index", ', ""),
            (0, "close_fds=True", "close_fds=False"),
            (0, "stdin=subprocess.DEVNULL,", ""),
            (0, "stdin=subprocess.DEVNULL,", "stdin=subprocess.DEVNULL, pass_fds=(10,),"),
            (0, "repository_check = subprocess.run", "subprocess.run([])\n            repository_check = subprocess.run"),
            (1, "env={},", ""),
            (1, "pass_fds=tuple(descriptors),", ""),
            (1, "stderr=subprocess.DEVNULL", "stderr=subprocess.PIPE"),
            (1, "stdin=subprocess.DEVNULL,", ""),
            (1, "public_der, message, signature", "signature, message, public_der"),
            (2, "if options.keepEnv", "if true"),
            (2, "then [] else p.inheritable", "then p.inheritable else []"),
            (2, "child.files = []", "True"),
            (2, "files.map contents", "files.map (fun _ => [])"),
            (2, "Exposed q log checker [publicDer pk", "Exposed q log checker [der sk"),
            (2, "m.length = n.length", "True"),
        ]:
            with self.subTest(source=index, original=original):
                edited = sources.copy()
                self.assertIn(original, edited[index])
                edited[index] = edited[index].replace(original, changed, 1)
                with self.assertRaises(ValueError):
                    proof.check(*edited)
