# SPDX-License-Identifier: Apache-2.0
"""Public C10 deployment, dataspace and protocol account interoperability."""
from copy import deepcopy
import json
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_contract_address as proof


class ContractAddress(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        explicit = os.environ.get("SORASWAP_IROHA_ROOT")
        cls.root = Path(explicit) if explicit else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if cls.root is None:
            raise unittest.SkipTest("no adjacent Iroha workspace")
        model = cls.root / "crates/iroha_data_model"
        cls.lean = proof.DEFAULT.read_text(encoding="utf-8")
        cls.samples = (cls.root / "crates/iroha_test_samples/src/lib.rs").read_text(encoding="utf-8")
        cls.rust = (model / "src/smart_contract.rs").read_text(encoding="utf-8")
        cls.rows = json.loads((model / "tests/fixtures/manual_scalar_identity_frames.json")
                              .read_text(encoding="utf-8"))["rows"]

    def test_public_vectors(self):
        proof.check(self.root)
        for name in ("firstSubject", "secondSubject", "literalSubject"):
            identifier = proof.numbers(self.lean, name)
            self.assertEqual(len(identifier), 50)
            self.assertEqual(identifier[:2], [20, 0])

    def test_lean_changes(self):
        for before, after in (
            ("network,deployer,0,7", "network,deployer,0,8"),
            ("network,deployer,9,8", "network,deployer,0,8"),
            ("50,201,3,229", "50,201,3,230"),
            ("206,127,164", "207,127,164"),
            ("4,1,242,31", "4,1,242,32"),
            ("92,109,186,77", "92,109,186,78"),
            ("9,109,115,34", "8,109,115,34"),
            ("7h0p72", "7h0p73"),
            ("20,0,231,7", "4,1,231,7"),
            ("20,0,113,76", "20,0,113,77"),
            ("20,0,232,168", "20,0,231,168"),
        ):
            with self.subTest(before=before):
                self.assertIn(before, self.lean)
                with self.assertRaisesRegex(ValueError, "review contract address"):
                    proof.compare(self.lean.replace(before, after, 1), self.samples, self.rust, self.rows)

    def test_lifecycle_paths(self):
        hooks = proof.HOOKS.read_text(encoding="utf-8")
        proof.compare_paths(self.lean, hooks)
        for name in ("firstPath", "secondPath"):
            path = json.loads(proof.declaration(hooks, name)[1])
            for change in ("life/" + path[3:], path[:-1], path[:-1] + "0", path.upper()):
                with self.subTest(key=name, change=change):
                    with self.assertRaisesRegex(ValueError, "review contract lifecycle path"):
                        proof.compare_paths(self.lean, hooks.replace(path, change, 1))

    def test_manual_frames(self):
        for case in ("contract_address/root_first", "contract_address/root_second"):
            for edit in ("missing", "duplicate", "json", "bare_hex"):
                with self.subTest(case=case, edit=edit):
                    rows = deepcopy(self.rows)
                    row = next(r for r in rows if r["case"] == case)
                    if edit == "missing":
                        rows.remove(row)
                    elif edit == "duplicate":
                        rows.append(row)
                    elif edit == "json":
                        row[edit] = json.dumps("irohac1" + "q" * 53)
                    else:
                        row[edit] = "3b" + row[edit][2:]
                    with self.assertRaisesRegex(ValueError, case):
                        proof.compare(self.lean, self.samples, self.rust, rows)

    def test_rust_changes(self):
        for before, after in (("32C903E5B349", "33C903E5B349"), ("#A2F0", "#A2F1"), ("7h0p72", "7h0p73"),
                              ("37z96q", "37z96p")):
            with self.subTest(before=before):
                self.assertIn(before, self.rust)
                with self.assertRaises(ValueError):
                    proof.compare(self.lean, self.samples, self.rust.replace(before, after), self.rows)
        with self.assertRaisesRegex(ValueError, "bytes alice"):
            proof.compare(self.lean, self.samples.replace("ed0120CE7F", "ed0120CE7E"), self.rust, self.rows)


if __name__ == "__main__":
    unittest.main()
