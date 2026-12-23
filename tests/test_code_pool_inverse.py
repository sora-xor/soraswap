# SPDX-License-Identifier: Apache-2.0
"""Synthetic pool fragments with both inverse directions and private numeric calls."""
from pathlib import Path
from struct import pack
import unittest

from lean_test_support import build_lean_modules
from test_code_bin_price import DECIMAL
from test_code_binding import _frame, _pointer
from test_c10_header import c10, _fields, _header, _row
from c10_pool_support import pool_image, block
from test_code_route_record import INTEGER, _vector
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodePoolInverse
open SoraSwap SoraSwap.CodePoolInverse
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
"""


def _signature(pc, frame, args, result, count=1):
    slots = b"CS1\0" + pack("<Q", len(args)) + b"".join(bytes([5, k]) for k in args)
    results = b"CS1\0" + pack("<Q", count) + result
    return _fields(pack("<Q", pc * 4), pack("<I", frame), slots, results)


def _metadata(capacity=64):
    fills = bytes([1, 3, 0, 0, 0, 5, 2, 5, 2, 4, capacity, 1, 4, 0, 0, 0, 5, 0, 5, 2, 5, 2, 5, 2])
    calls = _vector(_signature(2991, 64, [2, 0], b"\x05\x02"),
                    _signature(3025, 32, [0], b"\x05\x01"),
                    _signature(3731, 32, [2, 2], b"\x05\x02"),
                    _signature(7134, 368, [2, 2, 0, 0], fills, 9))
    body = _fields(_fields(b"DlmmPool"), b"k", c10.ABI, bytes(8), b"x", b"y", bytes(8), bytes(8),
                   _vector(_row(b"main", 0)), calls, *[b"z"] * 4)
    return _header(body).split(b"LTLB")[0]


def _table(digits=28):
    slots = [0] * 44
    slots[1], slots[13] = 1, 2
    for k, n in ((9, 1), (41, digits), (42, 1000000), (43, 1)):
        decimal = k in (42, 43)
        size = (n.bit_length() + 8) // 8
        body = pack("<I", size) + n.to_bytes(size, "little") + bytes(int(decimal))
        slots[k] = _pointer(_frame(DECIMAL if decimal else INTEGER, body, 0), 18 if decimal else 17)
    return slots


def _code():
    code = [0] * 7885
    for pc, module, name in (
        (2991, "FillPush", "adjustCode"), (3025, "FillPush", "multiplierCode"),
        (3731, "CodePlanBlocks", "smaller"), (7134, "FillExit", "frameCode"),
        (7634, "CodePlanBlocks", "pricing"), (7861, "CodePlanBlocks", "reversePrice"),
    ):
        segment = block(module, name)
        code[pc:pc + len(segment)] = segment
    return code


def _pool(code, digits=28, capacity=64):
    return pool_image(_metadata(capacity), _table(digits), code)


class PoolInverseTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodePoolInverse")

    def test_ceil_and_saturation(self):
        check_bundle(MODEL + f"def sample : CodeImage.File := {_pool(_code())}\n" + """
theorem ok : check sample = true := by decide +kernel
def sell : SwapArithmetic.Config := ⟨true,none,none,0,0,0,10000,by decide⟩
def buy : SwapArithmetic.Config := ⟨false,some 26,some 27,0,0,0,10000,by decide⟩
def prices : SwapArithmetic.Snapshot := ⟨11 * 10^27,by decide,300,12⟩
example : run sample sell prices 12 = some 11 ∧ run sample buy prices 12 = some 14 := by
  decide +kernel
example : runFill sample sell prices 40 12 = some (12,12) ∧
    runFill sample sell prices 10 12 = some (10,9) ∧
    runFill sample sell prices 10 0 = some (0,0) ∧
    runFill sample buy prices 550 300 = some (340,300) := by
  simp only [fill ok]
  decide +kernel
-- The forward quote exactly hits the cap. The inverse recovers the cheapest gross lot.
example : proposed sample buy prices 400 = some (340,300) ∧
    ∀ g, 10 ∣ g → g < 340 → SwapArithmetic.Projection.output buy prices g < 300 := by
  exact minimumDebit ok buy prices 400 (by decide) (by decide) (by decide)
""", ROOT / "formal")

    def test_mutated_stack_arithmetic_and_branches(self):
        code = _code()
        lines = [MODEL, f"def sample : CodeImage.File := {_pool(code)}"]
        # Each mutation targets one extractor that reads the affected path.
        for pc, word, routine, reference in (
            (3005, 0x460802d6, "helper @ adjustment", "adjusted"),
            (3007, 0x20480003, "helper @ adjustment", "adjusted"),
            (3034, 0x20680001, "helper @ multiplier", "keep"),
            (3043, 0x3458002b, "helper @ multiplier", "keep"),
            (3741, 0x41500006, "helper @ minimum", "smaller"),
            (3748, 0x31c74000, "helper @ minimum", "smaller"),
            (7634, 0x3127c158, "fragment @ true", "forward true"),
            (7638, 0x35580001, "fragment @ true", "forward true"),
            (7647, 0x20100003, "fragment @ true", "forward true"),
            (7658, 0x6001014d, "fragment @ false", "forward false"),
            (7659, 0x415000dd, "fragment @ true", "forward true"),
            (7661, 0x3057c038, "inverse @ true", "needed true"),
            (7664, 0x20400002, "inverse @ true", "needed true"),
            (7667, 0x3460000c, "inverse @ true", "needed true"),
            (7668, 0x3057c0a8, "inverse @ true", "needed true"),
            (7669, 0x20700001, "inverse @ true", "needed true"),
            (7678, 0x460fedd4, "fragment @ true", "forward true"),
            (7680, 0x20300002, "fragment @ false", "forward false"),
            (7684, 0x3067c040, "fragment @ false", "forward false"),
            (7688, 0x3127c158, "fragment @ true", "forward true"),
            (7699, 0x20eec008, "fragment @ true", "forward true"),
            (7870, 0x20b80002, "inverse @ false", "needed false"),
            (7873, 0x3460002a, "inverse @ false", "needed false"),
            (7876, 0x20780001, "inverse @ false", "needed false"),
            (7879, 0x4607ff32, "inverse @ false", "needed false"),
            (7882, 0x20e90000, "fragment @ false", "forward false"),
        ):
            self.assertNotEqual(word, code[pc])
            lines.append(f"def bad{pc} := {{sample with raw := sample.raw ^^^ "
                         f"({word ^ code[pc]} <<< (8 * sample.offset + {32 * pc}))}}")
            target = routine.replace("@", f"bad{pc}")
            lines.append(f"example : {target} ≠ some ({reference}) := by decide +kernel")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_typed_precision_and_plan_capacity(self):
        # Metadata checks need only the plan prologue.
        prologue = _code()[:7135]
        bad_capacity = _pool(prologue, capacity=63)
        bad_scale = _pool(prologue, digits=27)
        check_bundle(MODEL + f"""
def shortList : CodeImage.File := {bad_capacity}
def shortScale : CodeImage.File := {bad_scale}
example : signatures shortList = false := by decide +kernel
example : ¬CodeC10Literals.numeric shortScale 38 ⟨.integer,28,0⟩ := by decide +kernel
""", ROOT / "formal")
