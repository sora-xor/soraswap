# SPDX-License-Identifier: Apache-2.0
"""Independent inlined bin_price image and control, arithmetic and ABI regressions."""
from pathlib import Path
from struct import pack
import sys
import unittest

from lean_test_support import build_lean_modules
from test_code_binding import _frame, _pointer
from test_code_header import ABI, _fields, _header, _row
from test_code_route_mirror import _errors, _jump, _table
from test_code_route_record import INTEGER, _image, _vector

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeBinPrice
open SoraSwap SoraSwap.CodeBinPrice
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
"""
DECIMAL = bytes.fromhex("ba2ffed52e4d8ee16f17efefe1828524")


def _metadata(bin_role=0):
    roles = [2, 2, 2, 0, bin_role, 0, 0, 2, 2, 2]
    args = b"CS1\0" + pack("<Q", 10) + b"".join(bytes([5, k]) for k in roles)
    result = b"CS1\0" + pack("<QBB", 1, 5, 2)
    quote = _fields(pack("<Q", 688 * 4), pack("<I", 240), args, result)
    body = _fields(_fields(b"DlmmRouter"), b"k", ABI, bytes(8), b"x", b"y", bytes(8), bytes(8),
                   _vector(_row(b"main", 0)), _vector(quote), b"z", _vector(_errors(), b"a", b"b"),
                   bytes(8), bytes(8))
    return _header(body).split(b"LTLB")[0]


def _numbers(cap=20000):
    items = _table() + [(1 << 64) - 240] + [0] * 13
    for index, n in ((8, 28), (36, 1), (37, 100000), (38, -200000), (39, 200000),
                     (40, 1000000), (41, 18), (42, 2), (43, cap)):
        decimal = index in (36, 40, 43)
        size = (n.bit_length() + 8) // 8
        value = pack("<I", size) + n.to_bytes(size, "little", signed=True) + bytes(int(decimal))
        items[index] = _pointer(_frame(DECIMAL if decimal else INTEGER, value, 0), 18 if decimal else 17)
    return items


def _words():
    code = [0] * 1080
    zeros = [0x200C0000, 0x200D0000, 0x200E0000]
    code[37:43] = [0x600000E0, *zeros, 0x200F0000, 0x60000004]
    code[688:690] = [0x351A001E, 0x011F1F1A]
    # Step and signed bin range, each bound with its own abort continuation.
    for pc, k, cmp, error in ((815, 6, 14, 6), (825, 37, 13, 6),
                              (835, 38, 15, 7), (845, 39, 13, 7)):
        code[pc:pc+10] = [
            0x200A0600 if error == 6 else 0x300A1F38, 0x340B0000 + k, 0x62010100 + cmp,
            0x20130A00, 0x20090000 + error, 0x23021301, 0x40020004,
            0x200B0900, 0x340A0002, _jump(pc+9, 37),
        ]
    # Add, exact division and signed absolute value.
    code[855:889] = [
        0x20130000, 0x200A0600, 0x600000E0, 0x200B0000, *zeros, 0x62010120, 0x200B0A00,
        0x340A0028, *zeros, 0x62010122, 0x340B0028, 0x62010125, 0x20090A00, 0x340B0006,
        0x300A1F38, 0x6201010C, 0x410A0002, _jump(876, 996), 0x340A0006, 0x300B1F38,
        *zeros, 0x62010106, 0x20120A00, 0x34050006, 0x20020900, 0x20041200, 0x341D0024, 0x311F1D70,
    ]
    # Counter, early break, odd-bit multiply and cap.
    code[889:929] = [
        0x200A0500, 0x340B0029, 0x6201010C, 0x410A0002, _jump(893, 1004), 0x200A0400,
        0x340B0006, 0x6201010A, 0x400A0002, _jump(898, 1004), 0x200A0400, 0x340B002A,
        *zeros, 0x62010109, 0x340B0009, 0x6201010A, 0x410A0002, _jump(908, 999),
        0x20180002, 0x200B0200, 0x200E1800, 0x340C0024, 0x340D0008, 0x300A1F70,
        0x200F0000, 0x62010130, 0x20170A00, 0x200A1700, 0x340B002B, 0x6201012A,
        0x20130A00, 0x20180007, 0x23031301, 0x40030004, 0x200B1800, 0x340A0002,
        _jump(927, 37), 0x20181700,
    ]
    # Halve exponent, conditionally square with floor and second cap, continue.
    code[929:975] = [
        0x200A0400, 0x340B002A, *zeros, 0x62010108, 0x201D0A00, 0x311F1D78,
        0x340B0006, 0x300A1F78, 0x6201010E, 0x410A0002, _jump(941, 1002),
        0x20080002, 0x200A0200, 0x200B0200, 0x200E0800, 0x340C0024, 0x340D0008,
        0x200F0000, 0x62010130, 0x20030A00, 0x200A0300, 0x340B002B, 0x6201012A,
        0x20130A00, 0x20080007, 0x23171301, 0x40170004, 0x200B0800, 0x340A0002,
        _jump(960, 37), 0x20170300, 0x200A0500, 0x340B0009, *zeros, 0x62010105,
        0x20050A00, 0x20021700, 0x301B1F78, 0x20041B00, 0x201D1800, 0x311F1D70, _jump(974, 889),
    ]
    code[996:1017] = [
        0x301B1F38, 0x20121B00, _jump(998, 884), 0x301B1F70, 0x20181B00, _jump(1001, 929),
        0x20170200, _jump(1003, 962), 0x340B0006, 0x300A1F38, 0x6201010C, 0x410A0002,
        _jump(1008, 1077), 0x20180002, 0x200D1800, 0x340A0024, 0x340C0008, 0x300B1F70,
        0x200E0000, 0x62010126, 0x20180A00,
    ]
    code[1077:1080] = [0x301B1F70, 0x20181B00, _jump(1079, 1017)]
    return code


class BinPriceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBinPrice")

    def test_price(self):
        sample = _image(_metadata(), _numbers(), _words(), pc=0)
        check_bundle(MODEL + f"def sample : CodeImage.File := {sample}\n" + """
theorem ok : check sample = true := by decide +kernel
example (id step : Int) : run sample id step = BinPrice.price id step := refines ok id step
example : run sample (-2) 100000 = some 8264462809917355371900826446 := by
  rw [run, (checked ok).2.2.2]
  decide +kernel
example : (run sample 200000 1).isSome = true ∧ (run sample (-200000) 1).isSome = true ∧
    (run sample 103 100000).isSome = true ∧ run sample 104 100000 = none ∧
    run sample 0 1 = some BinPrice.scale ∧ run sample 0 0 = none ∧
    run sample 1 100001 = none ∧ run sample (-200001) 1 = none ∧ run sample 200001 1 = none := by
  simp only [run, (checked ok).2.2.2]
  decide +kernel
""", ROOT / "formal")

    def test_invalid_data(self):
        wrong_cap = _image(_metadata(), _numbers(20001))
        wrong_role = _image(_metadata(2), _numbers(), _words(), pc=0)
        check_bundle(MODEL + f"""
def badCap : CodeImage.File := {wrong_cap}
def badRole : CodeImage.File := {wrong_role}
example : ¬CodeQuoteLiterals.numeric badCap 43 ⟨.decimal,20000,0⟩ := by decide +kernel
example : signature badRole = false := by decide +kernel
""", ROOT / "formal")

    def test_dataflow_mutations(self):
        words = _words()
        raw = sum(w << (32 * pc) for pc, w in enumerate(words))
        lines = [f'def good : CodeImage.File := ⟨"fixture",{4 * len(words)},{raw:#x},0⟩',
                 'example : extract good = some expected := by decide +kernel']
        for pc, word in (
            (42, 0x60000051),       # state write on an abort path
            (819, 0x20090007),     # wrong typed error
            (821, 0x41020004),     # reversed guard
            (835, 0x300A1F40),     # another frame cell
            (882, 0x62010105),     # abs uses the wrong operation
            (888, 0x311F1D38),     # overwrite the bin ID
            (890, 0x340B002A),     # loop count 2
            (905, 0x340B0006),     # reversed odd test
            (909, 0x20180001),     # changed rounding mode
            (913, 0x340D0009),     # wrong decimal scale
            (919, 0x340B0028),     # missing product cap
            (934, 0x62010109),     # remainder in place of quotient
            (952, 0x340B0028),     # missing square cap
            (974, _jump(974, 1004)),  # premature exit
            (1011, 0x340A002B),    # wrong numerator of the reciprocal
            (1078, 0x20171B00),    # result in the wrong register
        ):
            self.assertNotEqual(words[pc], word)
            lines.append(f"def bad{pc} := {{good with raw := good.raw ^^^ ({words[pc] ^ word} <<< {32*pc})}}")
            lines.append(f"example : extract bad{pc} ≠ some expected := by decide +kernel")
        # Valid, unused comparison on the nonnegative path, then rejoin unchanged.
        extra = words.copy()
        extra[876] = _jump(876, 975)
        extra[975:979] = [0x300A1F38, 0x340B0006, 0x6201010C, _jump(978, 996)]
        extra_raw = sum(w << (32 * pc) for pc, w in enumerate(extra))
        lines.append(f"def extra := {{good with raw := {extra_raw:#x}}}")
        lines.append("example : extract extra = none := by decide +kernel")
        check_bundle(MODEL + "\n".join(lines), ROOT / "formal")
