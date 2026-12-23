"""Local-only CLI key export, UI signing inputs and guarded cleanup on synthetic keys."""
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import iroha_canonical_request_auth as auth
import secure_client_config as client
import serve_contract_console as console


NETWORK = "hash:82531CE8EAE8BFF6BEECA4698BFD13A3BC8BEC5F0EE0D23D428C97FC17AB0F3B#3E94"
SECRET = "802620" + "aB" * 32
PUBLIC = "ed0120" + "ef" * 32


class KeyContinuity(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.config = self.root / "client.toml"

    def configure(self, literal):
        self.config.write_text(f"""chain = "fixture"
network_id = "{NETWORK}"
torii_url = "https://fixture.invalid/"
[account]
chain_discriminant = 369
public_key = "{PUBLIC}"
private_key = {json.dumps(literal)}
""")
        self.config.chmod(0o600)

    def export(self):
        args = ["secure_client_config.py", "--repo-root", str(self.root), "--taira-chain-id",
                "fc56984b-2be7-431d-840e-21514d1883f0", "--taira-network-id", NETWORK,
                "--taira-discriminant", "369", "private-key-file", "--config", str(self.config),
                "--family", "trader-api-publisher-key"]
        stdout = io.StringIO()

        # The path goes to descriptor 1 directly, past redirect_stdout.
        write = os.write

        def report(fd, line):
            return stdout.write(os.fsdecode(line)) if fd == 1 else write(fd, line)

        with patch.object(sys, "argv", args), patch.dict(os.environ, TMPDIR=str(self.root)), \
                patch.object(client.os, "write", side_effect=report), redirect_stdout(stdout):
            self.assertEqual(client.main(), 0)
        path = Path(stdout.getvalue().rstrip("\n"))
        self.assertEqual(path.parent, self.root)
        info = path.stat()
        self.assertTrue(path.name.endswith(f".d{info.st_dev}.i{info.st_ino}"))
        self.assertEqual((stat.S_IMODE(info.st_mode), info.st_uid, info.st_nlink),
                         (0o600, os.geteuid(), 1))
        return path

    def signing_inputs(self):
        calls = []

        def tool(args, inputs):
            calls.append((args[0], inputs))
            return subprocess.CompletedProcess([], 0, bytes(range(64)) if args[0] == "-sign" else b"")

        with patch.object(console, "derive_authority_from_public_key", return_value=("fixture", None)), \
                patch.object(auth, "_run_openssl_pkeyutl", side_effect=tool):
            binding = console.load_signer_binding("local", str(self.config), None, source="explicit",
                                                  repo_root=self.root)
            body = b'{"payload":"synthetic"}'
            console.sign_transaction_message_ed25519(
                binding.private_key, binding.public_key, console.iroha_transaction_signing_message(body))
            console.canonical_account_request_headers(
                binding, method="POST", request_url="https://fixture.invalid/v1/contracts/call",
                body=body, timestamp_ms=1234, nonce="fixture")
        self.assertEqual([op for op, _ in calls], ["-sign", "-verify", "-sign", "-verify"])
        self.assertEqual(calls[0][1][0], calls[2][1][0])
        self.assertNotEqual(calls[0][1][1], calls[2][1][1])
        for i in (0, 2):
            self.assertEqual(calls[i+1][1][1:], [calls[i][1][1], bytes(range(64))])
        return binding.private_key, calls[0][1][0]

    def test_shared_configuration(self):
        build_lean_modules("SoraSwap.KeyContinuityExamples")
        examples = []
        for literal in [SECRET.upper(), SECRET.lower(), f"  {SECRET} "]:
            with self.subTest(literal=literal):
                self.configure(literal)
                path = self.export()
                staged = path.read_bytes()
                selected, der = self.signing_inputs()
                self.assertEqual(staged, (literal + "\n").encode())
                self.assertEqual(selected, literal.strip())
                config = tomllib.loads(self.config.read_text())
                client.assert_output_has_no_credentials(b"ok", config, secret_files=[])
                for output in [staged, der, b'{"value":"' + selected.encode() + b'"}']:
                    with self.assertRaises(client.ConfigError):
                        client.assert_output_has_no_credentials(output, config, secret_files=[])
                client.unlink_owned_file(str(path))
                self.assertFalse(path.exists())
                examples.append(f"""
example : content {json.dumps(literal)} = {list(staged)} ∧
    signerKey {json.dumps(literal)} = {json.dumps(selected)} ∧
    parse .secret {json.dumps(selected)} = some seed ∧
    SigningBoundary.der seed = {list(der)} := by decide +kernel
""")
        program = """import SoraSwap.KeyContinuity
open SoraSwap SoraSwap.KeyContinuity SoraSwap.ClientEcho.Projection SoraSwap.SigningKeys.Projection
def seed : SigningBoundary.Seed := ⟨List.replicate 32 171,by simp⟩
""" + "".join(examples)
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_reload_and_cleanup(self):
        self.configure(SECRET)
        path = self.export()
        _, first = self.signing_inputs()
        self.configure("802620" + "11" * 32)
        _, later = self.signing_inputs()
        self.assertNotEqual(first, later)
        self.assertEqual(path.read_bytes(), (SECRET + "\n").encode())
        path.chmod(0o400)
        with self.assertRaises(client.ConfigError):
            client.unlink_owned_file(str(path))
        self.assertTrue(path.exists())
        path.chmod(0o600)
        client.unlink_owned_file(str(path))
        self.assertFalse(path.exists())


if __name__ == "__main__":
    unittest.main()
