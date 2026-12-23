# SPDX-License-Identifier: Apache-2.0
"""Synthetic checks of the baseline header projection without compiled artifacts."""
from pathlib import Path
from struct import pack
import subprocess
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from code_header import ABI, FRAME, parse
from check_numeric_frame import crc64

BASE = bytes.fromhex("49564d000101000040420f000000000001") + ABI


def _compact(n):
    if n < 128:
        return bytes([n])
    return bytes([128 + n % 128]) + _compact(n // 128)


def _fields(*items):
    return b"".join(_compact(len(v)) + v for v in items)


def _row(name, pc):
    return _fields(_fields(name), *[b"*"] * 11, pack("<Q", pc))


FIRST = _row(b"a1", 4)
SECOND = _row(b"_b", 8)


def _body(rows=_fields(FIRST, SECOND), count=2, abi=ABI, features=bytes(8)):
    # Opaque fields have synthetic payloads. Exercise multibyte lengths too.
    vector = pack("<Q", count) + rows
    return _fields(b"A", b"B", abi, features, b"X" * 128, *[b"X"] * 3, vector, *[b"Y"] * 5)


def _header(body=_body(), *, kind=1, offset=24, literal=bytes(8), change_pad=0):
    # Recompute both lengths and the CRC after edits to the entry table.
    frame = FRAME + pack("<QQB", len(body), crc64(body), 2) + body
    cntr = b"CNTR" + pack("<I", len(frame)) + frame
    pad = (-len(cntr) - len(literal) - change_pad) % 4
    directory = b"LTLB" + pack("<IIIQ", 1, pad, len(literal), (kind << 56) + offset)
    return BASE + cntr + directory + literal + bytes(pad)


def artifact(code: bytes, name: str = "main", pc: int = 0) -> bytes:
    """Synthetic baseline envelope with a single named entry at a relative byte PC."""
    return _header(_body(_fields(_row(name.encode("ascii"), pc)), count=1)) + code


def _flip(data, i):
    return data[:i] + bytes([data[i] ^ 1]) + data[i + 1:]


def _malformed():
    raw = _header()
    for i in (0, 6, 16, 18, 49, 53, 57, 65, 80, 96, raw.index(b"LTLB")):
        yield _flip(raw, i)
    yield _header(kind=2)
    yield _header(offset=25)
    yield _header(literal=bytes(9))
    yield _header(change_pad=1)
    yield _header(kind=0)
    yield _header(kind=0, literal=bytes(39))
    yield _header(_body(count=1))
    yield _header(_body(count=3))
    yield _header(_body() + b"\x01A")
    yield _header(_body(abi=bytes(32)))
    yield _header(_body(features=b"\x01" * 8))
    for name, pc in ((b"a1", 8), (b"b", 4), (b"d", 6), (b"?", 8), (b"2f", 8), (b"", 8), (b"z\x80", 8)):
        yield _header(_body(_fields(FIRST, _row(name, pc))))
    yield _header(_body(_fields(FIRST, SECOND + b"\x01A")))
    yield _header(_body(_fields(FIRST, SECOND[:-1])))
    yield _header(b"\x81\x00" + _body()[1:])


class CodeHeaderTest(unittest.TestCase):
    def test_table_and_malformed_structure(self):
        build_lean_modules("SoraSwap.CodeHeader")
        code = bytes(12)
        raw = _header()
        literal, offset, methods = parse(raw + code)
        self.assertEqual((offset, methods), (len(raw), [("a1", 4), ("_b", 8)]))
        self.assertEqual(literal, f"⟨{len(raw)},0x{raw[::-1].hex()}⟩")
        program = [
            "import SoraSwap.CodeHeader",
            "open SoraSwap.CodeHeader",
            f"def sample : Header := {literal}",
            "example : check sample = true := by decide +kernel",
            'example : entries sample = [("a1",4),("_b",8)] := by decide +kernel',
        ]
        bad = list(_malformed())
        self.assertEqual(len(set(bad)), 32)
        for index, data in enumerate(bad):
            with self.subTest(index=index), self.assertRaises(ValueError):
                parse(data + code)
            header = f"⟨{len(data)},0x{data[::-1].hex()}⟩"
            program.append(f"example : check {header} = false := by decide +kernel")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input="\n".join(program) + "\n",
                                text=True, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_checksum_and_code_bounds(self):
        raw = artifact(bytes(8), "pay", 4)
        self.assertEqual(parse(raw)[2], [("pay", 4)])
        with self.assertRaisesRegex(ValueError, "CNTR checksum"):
            parse(_flip(raw, 88))
        for n in (1, 4):
            with self.assertRaisesRegex(ValueError, "instruction stream"):
                parse(raw[:-n])


if __name__ == "__main__":
    unittest.main()
