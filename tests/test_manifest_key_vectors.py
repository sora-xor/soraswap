# SPDX-License-Identifier: Apache-2.0
"""Conformance of the fixed publisher fields across three reader decisions."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_manifest_key_vectors as proof


class ManifestKeyVectors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.ManifestKey", "SoraSwap.SignedExample")
        cls.output = proof.lean()

    def test_reader_decisions(self):
        proof.compare(self.output)
        proof.check_python()
        self.assertEqual({s for _, _, s in proof.CASES}, {f"{i:03b}" for i in range(8)})

    def test_input_and_file_framing(self):
        labels, fields, _ = zip(*proof.CASES)
        self.assertEqual(len(labels), len(set(labels)))
        self.assertEqual(len(fields), len(set(fields)))
        self.assertEqual(len(fields), 56)
        lines = proof.inputs().splitlines()
        self.assertEqual([bytes.fromhex(row.decode()).decode() for row in lines], list(fields))
        self.assertIn(b"", lines)
        probe = proof.probe_source()
        for value in fields:
            expected = (value + "\n").encode("utf-8")
            self.assertIn(f"&{list(expected)}", probe)

    def test_changed_results(self):
        native = b"".join(row[:1] + b"\n" for row in self.output.splitlines())
        proof.compare(native, native=True)
        for output, rust in ((self.output, False), (native, True)):
            for bad in (output[:-1], output + b"0\n", output.split(b"\n", 1)[1], b""):
                with self.assertRaises(ValueError):
                    proof.compare(bad, native=rust)
            for i, c in enumerate(output):
                if c in b"01":
                    with self.assertRaises(ValueError):
                        proof.compare(output[:i] + bytes([c ^ 1]) + output[i+1:], native=rust)

    def test_scan_result_is_checked(self):
        with patch.object(proof, "read_secret_token_file", return_value="substituted"):
            with self.assertRaisesRegex(ValueError, "token contents"):
                proof.check_python()
        with patch.object(proof, "read_secret_token_file", side_effect=proof.ConfigError("refused")):
            with self.assertRaisesRegex(ValueError, "decision differs"):
                proof.check_python()

    def test_console_trim_is_checked(self):
        with patch.object(proof, "account_config_string", side_effect=lambda cfg, k: cfg["account"][k]):
            with self.assertRaisesRegex(ValueError, "terminal-cr"):
                proof.check_python()
