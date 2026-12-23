# SPDX-License-Identifier: Apache-2.0
"""C10 production header, ABI, checksum, entrypoint and literal directory checks."""
from hashlib import blake2b
import os
from pathlib import Path
from struct import pack
import sys
import unittest
from unittest.mock import patch

from lean_test_support import build_lean_modules
from test_code_header import _body as _compact_body, _fields, _row

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import c10_header as c10
from check_asset_access import check_bundle
from check_numeric_frame import crc64

MODEL = """
import SoraSwap.CodeC10Header
open SoraSwap.CodeC10Header
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
"""
FIRST = _row(b"a1", 4)
SECOND = _row(b"_b", 8)


def _body(rows=_fields(FIRST, SECOND), count=2, *, abi=c10.ABI, mode=0):
    return _compact_body(rows, count, abi, pack("<Q", mode))


def _header(body=_body(), *, kind=1, offset=24, literal=bytes(8), change_pad=0, mode=0, cycles=0):
    fixed = b"IVM\0\x01\x01" + pack("<BQB", mode, cycles, 1) + c10.ABI
    frame = c10.FRAME + pack("<QQB", len(body), crc64(body), 2) + body
    cntr = b"CNTR" + pack("<I", len(frame)) + frame
    pad = (-len(cntr) - len(literal) + change_pad) % 4
    directory = b"LTLB" + pack("<IIIQ", 1, pad, len(literal), (kind << 56) + offset)
    return fixed + cntr + directory + literal + bytes(pad)


def artifact(code: bytes, name: str = "main", pc: int = 0) -> bytes:
    return _header(_body(_fields(_row(name.encode("ascii"), pc)), count=1)) + code


def _flip(raw, index):
    return raw[:index] + bytes([raw[index] ^ 1]) + raw[index + 1:]


def _pointer():
    data = b"C10"
    digest = bytearray(blake2b(data, digest_size=32).digest())
    digest[-1] |= 1
    return pack(">HBI", 9, 1, len(data)) + data + digest


def _malformed():
    raw = _header()
    # Inserting the removed vector-length byte must not shift the C10 layout.
    yield raw[:7] + b"\0" + raw[7:]
    for i in (0, 4, 5, 6, 7, 14, 15, 16, 47, 48, 52, 56, 77, 79, 87, 94, 95, 97):
        yield _flip(raw, i)
    for i in (0, 4, 8, 12, 16, 23):
        yield _flip(raw, raw.index(b"LTLB") + i)
    yield _header(mode=2, cycles=1)
    yield _header(mode=1, cycles=10)
    yield _header(_body(mode=1))
    yield _header(_body(mode=1), mode=1)
    yield _header(_body(abi=bytes(32)))
    yield _header(_body(count=1))
    yield _header(_body(count=3))
    yield _header(_body() + b"\x01X")
    yield _header(b"\x81\x00" + _body()[1:])
    yield _header(_body(_fields(FIRST, SECOND[:-1])))
    yield _header(_body(_fields(FIRST, SECOND + b"\x01X")))
    for name, pc in ((b"a1", 8), (b"b", 4), (b"d", 6), (b"?", 8), (b"2f", 8), (b"", 8), (b"z\x80", 8)):
        yield _header(_body(_fields(FIRST, _row(name, pc))))
    yield _header(kind=2)
    yield _header(literal=bytes(9))
    yield _header(change_pad=1)
    yield _header(kind=0, literal=bytes(39))
    yield _header(kind=0, literal=_flip(_pointer(), 2))
    yield _header(kind=0, literal=_flip(_pointer(), 6))
    yield _flip(raw, len(raw) - 1)  # nonzero alignment padding


def _literal(data):
    return f"⟨{len(data)},0x{data[::-1].hex()}⟩"


class C10HeaderTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10Header")

    def check_image(self, raw):
        literal, start, methods = c10.parse(raw)
        self.assertEqual(literal, _literal(raw[:start]))
        self.assertEqual(start % 4, 0)
        rows = ",".join(f'("{name}",{pc})' for name, pc in methods)
        check_bundle(MODEL + f"""
def image : Header := {literal}
example : fits image {len(raw)} = true ∧ entries image = [{rows}] := by decide +kernel
""", ROOT / "formal")
        return start, methods

    def test_ordinary_and_zk(self):
        for mode, cycles in [(0, 0), (1, 1), (1, 2**64 - 1)]:
            with self.subTest(mode=mode, cycles=cycles):
                header = _header(_body(mode=mode), mode=mode, cycles=cycles)
                self.assertEqual(self.check_image(header + bytes(12)), (len(header), [("a1", 4), ("_b", 8)]))

    def test_malformed_images(self):
        lines = [MODEL]
        for i, data in enumerate(_malformed()):
            with self.subTest(index=i), self.assertRaises(ValueError):
                c10.parse(data + bytes(12))
            lines.append(f"example : check {_literal(data)} = false := by decide +kernel")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_pointer_digest(self):
        raw = _header(kind=0, literal=_pointer())
        self.check_image(raw + bytes(12))
        last = raw.index(b"LTLB") + 24 + len(_pointer()) - 1
        with self.assertRaisesRegex(ValueError, "pointer checksum"):
            c10.parse(_flip(raw, last) + bytes(12))

    def test_crc_and_code_extent(self):
        raw = artifact(bytes(8), "pay", 4)
        with self.assertRaisesRegex(ValueError, "CNTR checksum"):
            c10.parse(_flip(raw, 87))
        with self.assertRaisesRegex(ValueError, "CNTR checksum"):
            c10.parse(_flip(raw, 97))  # opaque seiyaku name
        valid, offset, methods = c10.parse(raw)
        self.assertEqual(methods, [("pay", 4)])
        lines = [MODEL, f"def image : Header := {valid}"]
        for size in (len(raw) - 1, offset + 4, offset, offset - 1, 48 + 2**20 + 4):
            candidate = raw[:size] + bytes(max(0, size-len(raw)))
            with self.subTest(size=size), self.assertRaises(ValueError):
                c10.parse(candidate)
            lines.append(f"example : fits image {size} = false := by decide +kernel")
        lines.append("example : checksum image = true := by decide +kernel")
        lines.append("example : check {image with raw := image.raw + (1 <<< (8 * image.size))} = false "
                     ":= by decide +kernel")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_source_review(self):
        explicit = os.environ.get("SORASWAP_IROHA_ROOT")
        root = Path(explicit) if explicit else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/crates/ivm_abi/src/metadata.rs").is_file()), None)
        if root is None:
            self.skipTest("no adjacent Iroha workspace")
        c10.review(root)
        original = c10.fragments(root)
        for key, data in original.items():
            with self.subTest(key=key), patch.object(c10, "fragments", return_value={**original, key: data + "!"}):
                with self.assertRaisesRegex(ValueError, key):
                    c10.review(root)
        with patch.object(c10, "ABI", bytes(32)), self.assertRaisesRegex(ValueError, "ABI"):
            c10.review(root)

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "no selected C10 artifacts")
    def test_compiled(self):
        root = Path(os.environ["SORASWAP_C10_ARTIFACTS"])
        files = sorted(root.rglob("*.to"))
        self.assertTrue(files, f"no C10 images under {root}")
        for path in files:
            with self.subTest(path=path.relative_to(root)):
                self.check_image(path.read_bytes())


if __name__ == "__main__":
    unittest.main()
