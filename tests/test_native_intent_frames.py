# SPDX-License-Identifier: Apache-2.0
"""Offline drift checks on private copies of compiler outputs and source files."""
import base64
from contextlib import ExitStack
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import asset_abi
import asset_paths
import check_asset_access
import check_native_intent_frames as proof
from contract_toolchain import compiler_outputs, load_project
import verify_contract_proofs


class NativeCommand(unittest.TestCase):
    def test_rejects_cli_drift(self):
        frame = b"\x02\x00\x00\x00{}abc"
        line = f"compiled example.counter.update - - - 616263 - 1234 {frame.hex()}"
        expected = json.dumps({"network_id": proof.network_id(), "tx_hash_hex": "1234"}).encode()
        marker = b"fixture-output-must-stay-private"
        for label, replies, reason in (
            ("wrong hash", [(0, expected.replace(b"1234", b"1235"))], "unexpected"),
            ("invalid encoding", [(0, marker)], "invalid verify-call JSON"),
            ("duplicate field", [(0, b'{"tx_hash_hex":"1234",' + expected[1:])], "invalid verify-call JSON"),
            ("valid rejected", [(1, marker)], "valid verify-call input failed"),
            ("invalid accepted", [(0, expected), (0, expected)], "empty stdout"),
            ("error echoes", [(0, expected), (1, marker)], "empty stdout"),
            ("partial set", [(0, expected)] + [(1, b"")] * 4, "incomplete"),
        ):
            with self.subTest(label=label), TemporaryDirectory() as tmp:
                work = Path(tmp)
                results = [proof.subprocess.CompletedProcess([], rc, data) for rc, data in replies]
                with patch.object(proof.subprocess, "run", side_effect=results) as run:
                    with self.assertRaisesRegex(ValueError, reason) as error:
                        proof.check_binary(work / "test-cli", work, line)
                self.assertNotIn(marker.decode(), str(error.exception))
                self.assertEqual((work / "fixture.toml").stat().st_mode & 0o777, 0o600)
                self.assertEqual(run.call_args_list[0].kwargs["input"], frame)
                for invocation in run.call_args_list:
                    cmd = invocation.args[0]
                    self.assertEqual(cmd[1:4], ["verify-call", "--config", work / "fixture.toml"])
                    self.assertEqual(invocation.kwargs["env"], {})
                    self.assertTrue(invocation.kwargs["close_fds"])
                    self.assertEqual(invocation.kwargs["stderr"], proof.subprocess.DEVNULL)


class IntentFields(unittest.TestCase):
    def test_order_and_nested_disclosure(self):
        raw = b"public test transaction"
        root = "example.counter.update"
        _, code, _ = proof.payload.calls.target(root)

        def capture(fields):
            frame = proof.capture(root, fields, (), code, raw, *proof.payload.hashes(raw))
            end = 4 + int.from_bytes(frame[:4], "little")
            self.assertEqual(frame[end:], raw)
            obj = json.loads(frame[4:end])
            self.assertEqual(list(obj), [
                "authority", "contract_address", "entrypoint", *(["payload"] if fields else []),
                "fee_payment", "creation_time_ms", "transaction_ttl_ms",
                "code_hash_hex", "payload_digest_hex", "signing_message_hex",
            ])
            return frame, obj

        capture([])
        fields = [("z", "2"), ("a", "1")]
        frame, one = capture(fields)
        other, two = capture(fields[::-1])
        self.assertEqual(one, two)
        self.assertEqual(list(one["payload"].items()), fields)
        self.assertEqual(list(two["payload"].items()), fields[::-1])
        self.assertNotEqual(frame, other)

        def before_http_signature(obj):
            # Capture the real HTTP writer before either signing or sending.
            # The local verifier's three extra values are outside the POST.
            posted = {k: v for k, v in obj.items()
                      if k not in {"code_hash_hex", "payload_digest_hex", "signing_message_hex"}}
            posted.update(transaction_payload_b64=base64.b64encode(raw).decode("ascii"),
                          signature_b64="fixture", public_key_hex="fixture")
            client = proof.browser
            with (patch.object(client, "require_bound_payload_signer"),
                  patch.object(client, "canonical_account_request_headers", side_effect=StopIteration) as auth,
                  patch.object(client.urllib.request, "build_opener") as opener):
                with self.assertRaises(StopIteration):
                    client.proxy_torii_request(
                        "https://example.invalid", "/v1/contracts/call", method="POST", payload=posted,
                        query=None, basic_auth=None, timeout=1,
                        canonical_signer=client.SignerBinding(
                            "fixture", None, None, None, None, "802620" + "a7" * 32, None, None, []),
                    )
                opener.assert_not_called()
                return auth.call_args.kwargs["body"]

        posted = before_http_signature(one)
        self.assertEqual(posted, before_http_signature(two))
        self.assertEqual(list(json.loads(posted)["payload"]), ["a", "z"])


@unittest.skipUnless((ROOT / "artifacts/compiled/n3x/n3x_hub.to").is_file(),
                     "requires local compiler outputs")
class NativeIntentFrames(unittest.TestCase):
    def test_writer_snapshot(self):
        with TemporaryDirectory() as directory, ExitStack() as patches:
            root = Path(directory).resolve()
            files = [ROOT / name for name in ("iroha.contracts.toml", "formal/contracts.toml",
                                               "formal/asset_roots.toml", "formal/SoraSwap/AssetSignatures.lean")]
            _, project = load_project(ROOT / "iroha.contracts.toml")
            for entry in project:
                files.extend([entry["source"], *compiler_outputs(entry["artifact"])])
            for path in files:
                target = root / path.relative_to(ROOT)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, target)

            for mod in (proof, asset_abi, asset_paths, check_asset_access, verify_contract_proofs):
                patches.enter_context(patch.object(mod, "ROOT", root))
            patches.enter_context(patch.object(asset_abi, "OUTPUT", root / "formal/SoraSwap/AssetSignatures.lean"))
            roots = proof.payload.signatures(asset_abi.OUTPUT.read_text(encoding="utf-8"))
            images = proof.writer_images(roots)
            self.assertEqual(set(images), {k.rsplit(".", 1)[0] for k in roots})
            image = root / "artifacts/compiled/n3x/n3x_hub.to"
            manifest = image.with_suffix(".manifest.json")
            record = image.parent / ".fingerprints" / (image.name + ".record")
            source = root / "contracts/n3x/n3x_hub.ko"
            budget = next(f for f in compiler_outputs(image) if f.name == "budget.json")
            schema = json.loads(manifest.read_bytes())
            next(e for e in schema["entrypoints"] if e["name"] == "claim_fees")["argument_schema"] = None
            renamed = {**json.loads(manifest.read_bytes()), "seiyaku_name": "UnknownContract"}
            for path, replacement, reason in (
                (image, None, "No such file"),
                (image, images["cover.policy_manager"], "code hash mismatch"),
                (image, b"", "invalid compiled artifact size"),
                (manifest, manifest.read_bytes() + b"\n", "manifest differs from the compiler record"),
                (manifest, json.dumps(schema).encode(), "argument_schema mismatch"),
                (manifest, json.dumps(renamed).encode(), "invalid contract or entrypoints"),
                (budget, budget.read_bytes() + b"\n", "stale compiler budget sidecar"),
                (record, record.read_bytes().replace(b"artifact=", b"bogus="), "invalid native build record"),
                (source, source.read_bytes().replace(b"seiyaku N3xHub", b"seiyaku Unknown"), "seiyaku"),
            ):
                with self.subTest(path=path.name, change=reason):
                    old = path.read_bytes()
                    self.assertNotEqual(old, replacement)
                    try:
                        if replacement is None:
                            path.unlink()
                        else:
                            path.write_bytes(replacement)
                        with self.assertRaisesRegex((ValueError, FileNotFoundError), reason):
                            proof.writer_images(roots)
                    finally:
                        path.write_bytes(old)
            self.assertEqual(proof.writer_images(roots), images)


if __name__ == "__main__":
    unittest.main()
