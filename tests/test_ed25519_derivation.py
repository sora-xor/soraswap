# SPDX-License-Identifier: Apache-2.0
"""Reject drift in the pinned Ed25519 derivation and verification vectors."""
from copy import deepcopy
from hashlib import sha512
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_ed25519_derivation as proof


class Derivation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        iroha = Path(subprocess.check_output(
            ["zsh", "-f", "-c", 'source scripts/common.sh; print -r -- "$SORASWAP_IROHA_ROOT"'],
            cwd=ROOT, text=True,
        ).strip())
        cls.graph = [tomllib.loads((iroha / path).read_text()) for path in
                     ("crates/iroha_crypto/Cargo.toml", "Cargo.toml", "Cargo.lock")]
        cls.examples = (ROOT / "formal/SoraSwap/EdVectors.lean").read_text()
        cls.seed = (ROOT / "formal/SoraSwap/SeedHash.lean").read_text()
        proof.check_graph(*cls.graph)
        proof.check_vectors(cls.seed, cls.examples)

    def test_dependency_selection(self):
        for name in proof.PIN:
            with self.subTest(name=name):
                crypto, workspace, lock = deepcopy(self.graph)
                crypto["dependencies"][name]["default-features"] = True
                with self.assertRaisesRegex(ValueError, "review Iroha dependency"):
                    proof.check_graph(crypto, workspace, lock)
                workspace.setdefault("patch", {})["local"] = {"alias": {"package": name}}
                with self.assertRaisesRegex(ValueError, "patched"):
                    proof.check_graph(self.graph[0], workspace, lock)
        crypto, workspace, lock = deepcopy(self.graph)
        crypto["target"]["aarch64-apple-darwin"] = {"dependencies": {proof.ED: {"path": "other"}}}
        with self.assertRaisesRegex(ValueError, "target-specific"):
            proof.check_graph(crypto, workspace, lock)
        crypto["target"].pop("aarch64-apple-darwin")
        crypto["dependencies"]["alias"] = {"package": proof.ED}
        with self.assertRaisesRegex(ValueError, "renamed"):
            proof.check_graph(crypto, workspace, lock)

    def test_integrity_and_version(self):
        for name, (version, _) in proof.PIN.items():
            for field in ("version", "checksum", "source"):
                with self.subTest(name=name, field=field):
                    crypto, workspace, lock = deepcopy(self.graph)
                    row = next(p for p in lock["package"] if p["name"] == name and p["version"] == version)
                    row[field] += "-changed"
                    with self.assertRaisesRegex(ValueError, f"locked .*{name}"):
                        proof.check_graph(crypto, workspace, lock)

    def test_resolved_edges(self):
        for parent, children in (("iroha_crypto", proof.PIN), (proof.ED, (proof.HASH, proof.CURVE))):
            for child in children:
                with self.subTest(parent=parent, child=child):
                    crypto, workspace, lock = deepcopy(self.graph)
                    row = next(p for p in lock["package"] if p["name"] == parent)
                    row["dependencies"] = [child + " 0.10.9" if d.split()[0] == child else d
                                           for d in row["dependencies"]]
                    with self.assertRaisesRegex(ValueError, f"edge {parent} -> {child}"):
                        proof.check_graph(crypto, workspace, lock)

    def test_published_bytes(self):
        for i, pair in enumerate(proof.VECTORS, 1):
            for field, name in enumerate(("vector" if i == 1 else f"test{i}", f"public{i}")):
                with self.subTest(name=name):
                    seed, examples = self.seed, self.examples
                    source = seed if name == "vector" else examples
                    before, after = source.split(f"def {name} :", 1)
                    changed = before + f"def {name} :" + after.replace("0x" + pair[field][:2], "0x00", 1)
                    if name == "vector":
                        seed = changed
                    else:
                        examples = changed
                    with self.assertRaisesRegex(ValueError, f"vector {i}"):
                        proof.check_vectors(seed, examples)
        with self.assertRaisesRegex(ValueError, "digest"):
            proof.check_vectors(self.seed.replace("0x35, 0x7c,", "0x00, 0x7c,", 1), self.examples)

    def test_archive_integrity_before_read(self):
        with tempfile.TemporaryDirectory() as folder:
            for name, (version, _) in proof.PIN.items():
                with self.subTest(name=name):
                    (Path(folder) / f"{name}-{version}.crate").write_bytes(b"changed")
                    with self.assertRaisesRegex(ValueError, "archive checksum"):
                        proof.archive_sources(Path(folder), name)

    def test_signature_and_challenge_bytes(self):
        def literal(name, data):
            values = ", ".join(f"0x{b:02x}" for b in data)
            return f"def {name} : List UInt8 :=\n  [{values}]\n"

        entries = [literal(f"signature{i}", bytes.fromhex(s))
                   for i, (_, s) in enumerate(proof.SIGNATURES, 1)]
        signatures = "".join(entries)
        preimage = bytes.fromhex(proof.SIGNATURES[0][1])[:32] + bytes.fromhex(proof.VECTORS[0][1])
        challenge = literal("challenge1", preimage)
        digest = literal("hashed1", sha512(preimage).digest())
        proof.check_signatures(signatures, challenge + digest)
        for i, entry in enumerate(entries, 1):
            with self.subTest(vector=i):
                changed = signatures.replace(entry, literal(f"signature{i}", bytes(64)))
                with self.assertRaisesRegex(ValueError, f"signature {i}"):
                    proof.check_signatures(changed, challenge + digest)
        with self.assertRaisesRegex(ValueError, "challenge input"):
            proof.check_signatures(signatures, literal("challenge1", preimage[::-1]) + digest)
        with self.assertRaisesRegex(ValueError, "challenge digest"):
            proof.check_signatures(signatures, challenge + literal("hashed1", bytes(64)))
        with self.assertRaises(ValueError):
            proof.check_signatures(signatures + entries[0], challenge + digest)

    def test_native_verification_cases(self):
        code = proof.probe_source()
        self.assertEqual([m.hex() for m, _ in proof.SIGNATURES], ["", "72", "af82"])
        for (_, key), (message, signature) in zip(proof.VECTORS, proof.SIGNATURES, strict=True):
            self.assertEqual(len(bytes.fromhex(signature)), 64)
            self.assertIn(f'"{key}", &{list(message)}, "{signature}"', code)
        self.assertIn("signature.verify(&derived, message).unwrap();", code)
        self.assertIn("assert!(signature.verify(&derived, other_message).is_err());", code)
        self.assertIn("assert!(signature.verify(&other, message).is_err());", code)
        self.assertNotIn("Signature::new(", code)

    def test_explicit_only(self):
        argv = ["check_ed25519_derivation.py", "iroha", "--vectors", str(ROOT / "formal/SoraSwap")]
        with patch.object(sys, "argv", argv), patch.object(proof, "check_lock"), \
                patch.object(proof, "check_archives") as archives, patch.object(proof, "probe") as probe, \
                patch("builtins.print"):
            proof.main()
            archives.assert_not_called()
            probe.assert_not_called()


if __name__ == "__main__":
    unittest.main()
