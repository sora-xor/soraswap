# SPDX-License-Identifier: Apache-2.0
"""Principal selection under arbitrary opening registers and read primitives."""
from pathlib import Path
from struct import pack
import unittest

from lean_test_support import build_lean_modules
from test_code_header import _header
from test_code_binding import _pointer
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]


def _file(words, header=b""):
    raw = header + pack(f"<{len(words)}I", *words)
    return f'⟨"sample",{len(raw)},0x{raw[::-1].hex()},{len(header)}⟩'


def _check(lines):
    prelude = ["import SoraSwap.CodeSelection", "open SoraSwap.CodeSelection SoraSwap.CodeImage",
               "set_option Elab.async false", "set_option maxRecDepth 8192"]
    check_bundle("\n".join(prelude + lines), ROOT / "formal")


class CodeSelectionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeSelection")

    def test_selected_words(self):
        # Ignore two out-of-span host calls. Pass schema in r10 and state in r11.
        words = (0x6000002C, 0x340A0000, 0x60000050, 0x200B0A00, 0x340A0000,
                 0x62010036, 0x30090A08, 0x600000A4, 0x20080A00, 0x62010027,
                 0x20070000, 0x30061F7F, 0x600000E0)
        header = _header(kind=0, literal=_pointer(b"opaque", tag=6))
        _check([
            f"def f : File := {_file(words, header)}",
            "def view (r : Nat → α) := [0,31,24,6,7,8,9,10].map r",
            "example : (prepare f symbolic 12 11).map view = some [.zero,.frame,.reg 24,",
            "  .load .frame 127,.zero,.authority,.load (.unpack (.literal 0) (.read (.literal 0))) 8,",
            "  .subject] := by decide +kernel",
            "def a : Algebra Nat := ⟨id,100,0,(·+5),Nat.add,(·+7),Nat.mul,3,4⟩",
            "example : (prepare f a 12 11).map view = some [0,100,24,227,0,3,68,4] := by decide +kernel",
            "example : (prepare f a 13 0).map view = some [0,100,24,6,7,8,9,10] := by decide +kernel",
            "example : (prepare f a 12 13).isNone = true := by decide +kernel",
            "example : (prepare f a 14 1).isNone = true := by decide +kernel",
        ])

    def test_rejected_actions(self):
        bad = (
            0x20000A00, 0x201F0A00, 0x20200A00, 0x200A2000, 0x200A0B01, 0x200A0001,
            0x300A1F80, 0x300A2000, 0x301F0100, 0x310A0800, 0x34000000, 0x340A0001,
            0x350A0000, 0x6000002C, 0x600000E0, 0x600000F0, 0x60000150, 0x62010028,
            0x62010035, 0x46010001, 0x49000000,
        )
        header = _header(kind=0, literal=_pointer(b"opaque", tag=6))
        _check([
            f"def f : File := {_file(bad, header)}",
            f"example : (List.range {len(bad)}).all (fun i => (prepare f symbolic (i+1) 1).isNone) "
            "= true := by decide +kernel",
            f"def scalar : File := {_file([0x340A0000], _header())}",
            "example : (prepare scalar symbolic 1 1).isNone = true := by decide +kernel",
        ])


if __name__ == "__main__":
    unittest.main()
