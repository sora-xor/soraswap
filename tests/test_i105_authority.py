# SPDX-License-Identifier: Apache-2.0
"""Cross-check Ed25519 authority conversion and rejected CLI output offline."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from lean_test_support import build_lean_modules
from test_i105_vectors import CHAINS, VECTORS

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from iroha_i105 import authority_matches, ed25519_authority
import serve_contract_console as console

PUBLIC = "ed0120d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
TAIRA = "test" + VECTORS["single"][1][4:]


class Authority(unittest.TestCase):
    def test_exact_vector_and_boundaries(self):
        for chain, prefix in CHAINS.items():
            expected = prefix + TAIRA[4:]
            for pub in (PUBLIC, PUBLIC.upper(), PUBLIC.swapcase()):
                self.assertEqual(ed25519_authority(pub, chain), expected)
                self.assertTrue(authority_matches(pub, str(chain), expected))
                self.assertFalse(authority_matches(pub, str(chain), expected[:-1] + "!"))
        for prefix in ("-1", "65536", "369.0", "36_9", "0x171", "sora", "٣٦٩", ""):
            self.assertFalse(authority_matches(PUBLIC, prefix, TAIRA))
        for invalid in (-1, 65536, True):
            with self.assertRaises(ValueError):
                ed25519_authority(PUBLIC, invalid)

    def test_lean_key_to_authority(self):
        build_lean_modules("SoraSwap.Authority")
        keys = [PUBLIC] + ["ed0120" + bytes((i + j) % 256 for j in range(32)).hex()
                           for i in range(256)]
        rows = [(pub.upper() if i % 2 else pub, list(CHAINS)[i % len(CHAINS)])
                for i, pub in enumerate(keys)]
        program = """
import SoraSwap.Authority
import Lean.Data.Json
open SoraSwap Lean Authority.Projection
def sample (pub : String) (d : UInt16) : Json :=
  match SigningKeys.Projection.parse .verification pub with
  | none => Json.null
  | some pk =>
    let s := authority d pk
    toJson [toJson s, toJson (accept pub d s), toJson (accept pub d (s ++ "!")), toJson (accept pub (d + 1) s)]
def cases105 : List (String × UInt16) := [""" + ",\n".join(
            f'("{pub}", {d})' for pub, d in rows) + """]
#eval IO.println (toJson (cases105.map (fun (pub, d) => sample pub d))).compress
"""
        proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                              cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        expected = [[ed25519_authority(pub, d), True, False, False] for pub, d in rows]
        self.assertEqual(json.loads(proc.stdout), expected)

    def test_binding_uses_only_exact_last_line(self):
        marker = "synthetic-unpublished-output"
        config = {
            "network_id": console.TAIRA_NETWORK_ID, "torii_url": "https://torii.unit",
            "account": {"public_key": PUBLIC, "private_key": "synthetic-key", "chain_discriminant": 369},
        }
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def load(line, requested):
                result = subprocess.CompletedProcess([], 0, f"{marker}\n{TAIRA}\n  {line}  \n\n", marker)
                with mock.patch.dict(os.environ, {"SORASWAP_IROHA_CLI_BIN": sys.executable}), \
                        mock.patch.object(console, "read_signer_config_secure", return_value=config), \
                        mock.patch.object(console.subprocess, "run", return_value=result):
                    return console.load_signer_binding("testnet", str(root / "synthetic.toml"), requested,
                                                       source="explicit", repo_root=root)

            for requested in (None, TAIRA):
                signer = load(TAIRA, requested)
                self.assertEqual(signer.authority, TAIRA)
                self.assertTrue(signer.can_call)
                self.assertNotIn(marker, json.dumps(console.signer_snapshot(signer)))
            other = ed25519_authority("ed0120" + "02" * 32, 369)
            for wrong in (marker, other, TAIRA[:-1] + "2", VECTORS["single"][1], TAIRA + marker):
                rejected = load(wrong, None)
                self.assertIsNone(rejected.authority)
                self.assertFalse(rejected.can_call)
                self.assertIn("failed to derive authority with sibling iroha CLI", rejected.warnings)
                self.assertNotIn(wrong, json.dumps(console.signer_snapshot(rejected)))
                for override in (wrong, TAIRA):
                    with self.assertRaisesRegex(ValueError, "authority override cannot be verified"):
                        load(wrong, override)
