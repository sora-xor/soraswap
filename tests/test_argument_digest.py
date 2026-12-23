# SPDX-License-Identifier: Apache-2.0
"""Offline controls for public BLAKE3/JSON test fixtures. No Cargo cache or Rust required."""
from contextlib import redirect_stderr
from io import StringIO
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_argument_digest as proof


class ArgumentDigest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.src = (proof.DEFAULT / "ArgumentVectors.lean").read_text(encoding="utf-8")
        cls.lines = proof.check_vectors(cls.src)

    def test_reference(self):
        self.assertEqual(len(self.lines), 15)
        self.assertEqual(proof.digest(b"abc"),
                         "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85")
        self.assertEqual(self.lines[-3].split(" ", 1)[1], '{"a":"Ω","m":"😺","z":"3"}')
        self.assertIn(r'\u001f', self.lines[-2])

    def test_all_digests(self):
        for line in self.lines:
            a, b = line.split(" ", 1)
            digest = b if a.isdigit() else a
            with self.subTest(line=line), self.assertRaisesRegex(ValueError, "vector"):
                proof.check_vectors(self.src.replace(digest, "0" * 64))

    def test_exact_assertions(self):
        for old, new in (
            ("i % 251", "i % 250"), ("pattern 1025", "pattern 1024"),
            ("theorem v63", "theorem v64"), ("by decide +kernel", "by decide"),
            ('("amount","1")', '("amount","2")'), ("😺", "😸"),
            (r"\x1f", r"\x1e"), ("xor#universal", "other"),
            (r"\\u001f", r"\\u001F"), ("bytes mixed", "bytes escaped"),
            ("render reserve", "render base"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, self.src)
                with self.assertRaises(ValueError):
                    proof.check_vectors(self.src.replace(old, new, 1))

    def test_lock(self):
        entry = f"""[[package]]
name = "blake3"
version = "{proof.BLAKE3_VERSION}"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "{proof.BLAKE3_SHA256}"
"""
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            lock = root / "Cargo.lock"
            lock.write_text(entry)
            proof.check_lock(root)
            for bad in ("", entry * 2, entry.replace("registry+", "git+"),
                        entry.replace(proof.BLAKE3_VERSION, "0.0.0"), entry.replace(proof.BLAKE3_SHA256, "0")):
                lock.write_text(bad)
                with self.assertRaisesRegex(ValueError, "locked BLAKE3"):
                    proof.check_lock(root)

    def test_rlib_pair(self):
        for opt in ("--blake3-rlib", "--norito-rlib"):
            with patch.object(sys, "argv", ["check", ".", opt, "lib.rlib"]), redirect_stderr(StringIO()):
                with self.assertRaises(SystemExit) as exc:
                    proof.main()
                self.assertEqual(exc.exception.code, 2)

    @patch.object(proof.subprocess, "run")
    @patch.object(proof.subprocess, "check_output")
    def test_rust_controls(self, output, run):
        with TemporaryDirectory() as tmp:
            deps = Path(tmp) / "deps"
            deps.mkdir()
            b3, norito = deps / "libblake3-a.rlib", Path(tmp) / "libnorito-b.rlib"
            b3.touch()
            norito.touch()
            with self.assertRaisesRegex(ValueError, "one Cargo deps"):
                proof.probe(b3, norito, "rustc", self.lines)
            run.assert_not_called()
            norito = norito.rename(deps / norito.name)
            expected = ("\n".join(self.lines) + "\n").encode()
            output.return_value = expected
            proof.probe(b3, norito, "rustc", self.lines)
            for bad in (expected[:-1], expected + b"!\n", expected.replace(b"amount", b"Amount")):
                output.return_value = bad
                with self.assertRaisesRegex(ValueError, "Rust BLAKE3"):
                    proof.probe(b3, norito, "rustc", self.lines)


if __name__ == "__main__":
    unittest.main()
