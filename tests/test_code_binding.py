# SPDX-License-Identifier: Apache-2.0
"""Independent, synthetic literal vectors for the nested call projection."""
from hashlib import blake2b
from pathlib import Path
from struct import pack
import subprocess
import unittest

from lean_test_support import build_lean_modules
from test_code_header import _flip, _header
from check_numeric_frame import crc64

ROOT = Path(__file__).resolve().parents[1]
BINDING = bytes.fromhex("fab7178818404d4874001c35ed2d99bf")
PATH = bytes.fromhex("fe6e03efc4490c1fa46d8100ceef899d")
SCHEMA = bytes.fromhex("fc53d3df38f3b4bbbab5515e64168313")
DIGEST = bytes(range(32))
ORDINAL = 0x89ABCDEF
BODY = b"\x20" + DIGEST + b"\x04" + pack("<I", ORDINAL)
BLOB = pack("<Q", 8) + b"KSV1\x01\x00\x05\x06"


def _frame(tag, body, flags=2):
    return b"NRT0\0\0" + tag + pack("<BQQB", 0, len(body), crc64(body), flags) + body


def _pointer(payload, tag=9):
    digest = bytearray(blake2b(payload, digest_size=32).digest())
    digest[-1] |= 1
    return pack(">HBI", tag, 1, len(payload)) + payload + digest


def _file(*literals):
    # Start with a synthetic CNTR and rebuild the directory with multiple slots.
    head = _header().split(b"LTLB")[0]
    start = 16 + 8 * len(literals)
    directory = body = b""
    for item in literals:
        if isinstance(item, int):
            directory += pack("<Q", (1 << 56) + start + len(body))
            body += pack("<Q", item)
        else:
            directory += pack("<Q", start + len(body))
            body += item
    pad = (49 - len(head) - start - len(body)) % 4
    header = head + b"LTLB" + pack("<III", len(literals), pad, len(body)) + directory + body + bytes(pad)
    raw = header + bytes(12)
    return f'⟨"sample",{len(raw)},0x{raw[::-1].hex()},{len(header)}⟩'


def _check(lines):
    build_lean_modules("SoraSwap.CodeBinding")
    prelude = [
        "import SoraSwap.CodeBinding",
        "open SoraSwap.CodeBinding SoraSwap.CodeImage",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 2000000",
    ]
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", input="\n".join(prelude + lines) + "\n",
                            text=True, capture_output=True, timeout=90)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)


class CodeBindingTest(unittest.TestCase):
    def test_indexed_literals(self):
        raw = _file(2**64 - 1, _pointer(_frame(BINDING, BODY)), _pointer(_frame(PATH, b"\x07PoolKey")),
                    _pointer(_frame(SCHEMA, BLOB, 0)), 5)
        _check([
            f"def image : File := {raw}",
            f"example : decode image 1 = some ⟨0x{DIGEST[::-1].hex()},{ORDINAL}⟩ := by decide +kernel",
            'example : stateKey image 2 = some "PoolKey" := by decide +kernel',
            "example : addressSchema image 3 = true := by decide +kernel",
            "example : scalar image 0 = some 0xffffffffffffffff := by decide +kernel",
            "example : scalar image 4 = some 5 := by decide +kernel",
            "example : decode image 5 = none ∧ scalar image 5 = none := by decide +kernel",
            "example : scalar image 1 = none ∧ decode image 0 = none := by decide +kernel",
            "example : decode image 2 = none ∧ stateKey image 1 = none := by decide +kernel",
        ])

    def test_framing_and_integrity(self):
        frame = _frame(BINDING, BODY)
        # Each inner edit has a fresh TLV hash. Body edits also get a fresh CRC.
        changed = [_flip(_pointer(frame), -2), _pointer(frame, tag=3)]
        changed += [_pointer(_flip(frame, i)) for i in (0, 6, 22, 23, 31, 39)]
        changed += [_pointer(_frame(BINDING, body)) for body in
                    (_flip(BODY, 0), _flip(BODY, 32), _flip(BODY, 33), BODY[:-1], BODY + b"\0")]
        lines = []
        for i, item in enumerate(changed):
            lines.extend([
                f"def edited{i} : File := {_file(item)}",
                f"example : layout edited{i} = true ∧ decode edited{i} 0 = none := by decide +kernel",
            ])
        _check(lines)

    def test_state_reader(self):
        literals = [_pointer(_frame(PATH, key)) for key in (b"\x02ABC", b"\x01@", b"\x013", b"\x02A!")]
        literals += [_pointer(_frame(SCHEMA, _flip(BLOB, 15), 0)), _pointer(_frame(SCHEMA, BLOB, 2))]
        _check([
            f"def image : File := {_file(*literals)}",
            "example : [0,1,2,3].all (fun i => (stateKey image i).isNone) = true := by decide +kernel",
            "example : addressSchema image 4 = false ∧ addressSchema image 5 = false := by decide +kernel",
        ])


if __name__ == "__main__":
    unittest.main()
