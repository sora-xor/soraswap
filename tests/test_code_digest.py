# SPDX-License-Identifier: Apache-2.0
"""Kernel proofs for synthetic whole-file IVM artifact digests."""
from hashlib import blake2b
from pathlib import Path
import subprocess
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from code_digest import declarations


def _file(i, data):
    packed = data[::-1].hex() or "0"
    return f'def raw{i} : SoraSwap.CodeImage.File := ⟨"child",{len(data)},0x{packed},0⟩\n'


def _kernel(source):
    prelude = """import SoraSwap.CodeDigest
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
"""
    return subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=ROOT / "formal", input=prelude + source + "\n", capture_output=True, text=True,
    )


class CodeDigest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeDigest")

    def test_boundaries(self):
        # Include 31 domain bytes. Exercise final blocks of 127, 128 and
        # 1 byte, a checkpoint crossing, and high zero bytes in the file.
        source = []
        for i, n in enumerate((0, 1, 96, 97, 98, 225, 226, 2146)):
            data = bytes(k % 256 for k in reversed(range(n)))
            proof = declarations(i, data)
            raw_digest = blake2b(b"iroha:ivm:contract-artifact:v1\0" + data, digest_size=32).digest()
            expected = int.from_bytes(raw_digest, "little") | (1 << 248)
            self.assertIn(f"CodeDigest.hash raw{i} = 0x{expected:064x}", proof)
            source.extend((_file(i, data), proof))
        self.assertIn("digestStep7_16", proof)
        self.assertIn("digestStep7_17", proof)
        result = _kernel("\n".join(source))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_tampering(self):
        data = bytes(range(98))
        proof = declarations(1, data)
        target = proof.split("⟨0x", 1)[1].split(",", 1)[0]
        checkpoint = proof.replace(target, f"{int(target, 16) ^ 1:016x}", 1)
        for name, raw, candidate in (
            ("first block", b"X" + data[1:], proof),
            ("final block", data[:-1] + b"X", proof),
            ("trailing zero", data + bytes(1), proof),
            ("checkpoint", data, checkpoint),
        ):
            with self.subTest(name):
                result = _kernel(_file(1, raw) + candidate)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("decide", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
