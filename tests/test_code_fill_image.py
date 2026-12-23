# SPDX-License-Identifier: Apache-2.0
"""Synthetic DLMM fill-loop, getter image and fee-credit regressions."""
from pathlib import Path
from struct import pack
import unittest

from lean_test_support import build_lean_modules
from test_code_basket_fields import _path, _tag
from test_code_bin_price import DECIMAL
from test_code_binding import SCHEMA, _frame, _pointer
from test_c10_header import c10, _fields, _header, _row
from c10_pool_support import pool_image, block
from test_code_pool_inverse import _signature
from test_code_pool_machine import _fill_loop
from test_code_route_record import INTEGER, NAME, _vector
from check_asset_access import check_bundle
import check_fill_credit as credit

ROOT = Path(__file__).resolve().parents[1]
QUANTITY = bytes.fromhex("e4769984c81ce0e8b678f2eb06274ee3")
PAIR = bytes([1, 2, 0, 0, 0, 5, 2, 5, 1])
MODEL = """
import SoraSwap.CodeFillImage
import SoraSwap.CodeFillCredit
open SoraSwap
open CodeFillBlocks (frame gate)
open CodeFillImage (check)
set_option Elab.async false
set_option maxRecDepth 70000
set_option maxHeartbeats 36000000

def live : CodeQuoteIR.State :=
  ⟨[(31,.frame frame),(6,.value (.result 6790 2))],
   [(frame+40,.value (.arg 5)),(frame+48,.value (.result 6790 0)),
    (frame+56,.value (.result 6790 1))],[]⟩
"""


def _metadata(replace=None):
    calls = {
        1644: _signature(1644, 48, [0], b"\x05\x02"),
        2304: _signature(2304, 128, [0, 2, 0], b"\x06"),
        3052: _signature(3052, 48, [0], PAIR, 3),
        3114: _signature(3114, 48, [0], PAIR, 3),
    }
    calls.update(replace or {})
    body = _fields(_fields(b"DlmmPool"), b"k", c10.ABI, bytes(8), b"x", b"y", bytes(8), bytes(8),
                   _vector(_row(b"main", 0)), _vector(*calls.values()), *[b"z"] * 4)
    return _header(body).split(b"LTLB")[0]


def _pot_schema(pot=2, growth=1):
    body = pack("<Q", 13) + b"KSV1\x03\0\x01\x02\0" + bytes([5, pot, 5, growth])
    return _pointer(_frame(SCHEMA, body, 0))


def _table():
    slots = [0] * 64
    for index, value in (credit.WORDS | credit.posting.WORDS).items():
        slots[index] = value
    slots[6], slots[19], slots[34], slots[48] = _tag(0), _tag(2), _path("ActiveBin"), _pot_schema()
    for index, name in [(18, b"BinReserveBase"), (20, b"BinReserveQuote"), (21, b"BinShareSupply"),
                        (47, b"BinFeePotBase"), (49, b"BinFeePotQuote")]:
        slots[index] = _pointer(_frame(NAME, _fields(name)), 3)
    for index, value in [(9, 1), (41, 28)]:
        slots[index] = _pointer(_frame(INTEGER, pack("<IB", 1, value), 0), 17)
    slots[37] = _pointer(_frame(QUANTITY, bytes(5), 0), 16)
    slots[63] = _pointer(_frame(DECIMAL, bytes(5), 0), 18)
    return slots


def _words():
    words = [0] * 6796 + _fill_loop()
    for name, (pc, count) in credit.BLOCKS.items():
        codes = block("FillCredit", name)
        assert len(codes) == count
        words[pc:pc + count] = codes
    return words


def _pool(words, slots, calls=None):
    return pool_image(_metadata(calls), slots, words)


class FillImageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeFillImage", "SoraSwap.CodeFillCredit")

    def test_image_and_live_frame(self):
        check_bundle(MODEL + f"def pool : CodeImage.File := {_pool(_words(), _table())}\n" + """
theorem verified : CodeFillImage.Verified pool := CodeFillImage.verified (by decide +kernel)
example : (CodeFillImage.read pool).program = FillCredit.program :=
  CodeFillImage.feeProgram verified
example : CodeFillBlocks.slice pool 6796 85 = CodeFillBlocks.expected.words :=
  (CodeFillBlocks.checked (s := live) (by decide +kernel)).2.2.2
example : gate pool live = true ∧
    gate pool (live.set 6 (.value (.result 6790 1))) = false ∧
    gate pool (live.set 31 (.frame (frame+8))) = false ∧
    gate pool {live with stack := (frame+40,.value (.arg 4)) :: live.stack} = false ∧
    gate pool {live with stack := (frame+48,.value (.result 6790 1)) :: live.stack} = false ∧
    gate pool {live with stack := (frame+56,.unknown) :: live.stack} = false := by
  decide +kernel
example : gate {pool with size := pool.size - 4} live = false ∧
    check {pool with size := pool.size - 4} = false := by decide +kernel
""", ROOT / "formal")

    def test_loop_branch_and_fee_program_mutations(self):
        code = _words()
        lines = [MODEL, f"def pool : CodeImage.File := {_pool(code, _table())}"]
        # Change the getter path, missing-value default, scale, rounding,
        # credit destination, pair provenance, child calls and saved frame.
        helpers = [
            (1657, 0x34500012), (1697, 0x34a00007), (2333, 0x460ffd4e),
            (2335, 0x20380003), (2339, 0x3460000c), (2352, 0x46080282),
            (2372, 0x34500031), (2375, 0x3147c058), (2415, 0x3450002f),
            (2430, 0x303fc020), (3065, 0x34500031), (3112, 0x34b00029),
            (3127, 0x3450002f), (3135, 0x34500015), (3175, 0x4607ffed),
        ]
        # Cover all ten slices including the single signed guard and the backward jump.
        loop = [
            (6796, 0x34500013), (6802, 0x3029c000), (6807, 0x31efc048),
            (6808, 0x42194040), (6809, 0x20b00018), (6812, 0x20a80018),
            (6821, 0x20a80020), (6829, 0x205a8001), (6841, 0x313fc090),
            (6860, 0x30dfc020), (6866, 0x460fee2d), (6867, 0x01b0c600),
            (6870, 0x31efc048), (6871, 0x4607ffc0), (6880, 0x60000050),
        ]
        for pc, word in helpers + loop:
            self.assertNotEqual(word, code[pc])
            lines.append(f"def bad{pc} := {{pool with raw := pool.raw ^^^ "
                         f"({word ^ code[pc]} <<< (8 * pool.offset + {32 * pc}))}}")
            lines.append(f"example : check bad{pc} = false := by decide +kernel")
        # A helper change can leave the loop intact. The full check also covers the callees.
        lines.append("example : gate bad3065 live = true ∧ gate bad6808 live = false ∧ "
                     "gate bad6871 live = false := by decide +kernel")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_table_roles_and_storage_bindings(self):
        # Isolate the literal checks from instruction decoding. Reframe every
        # altered pointer with a fresh hash and the corresponding checksum.
        slots = _table()
        lines = [MODEL, "open CodeFillImage (paths numbers offsets pot schema)",
                 f"def good : CodeImage.File := {_pool([], slots)}",
                 "example : paths.all (fun a => decide (CodePoolABI.typed good a)) = true ∧ "
                 "schema good ∧ pot good 47 \"BinFeePotBase\" ∧ pot good 49 \"BinFeePotQuote\" := "
                 "by decide +kernel"]
        for index, replacement, test in [
            (6, _tag(2), "¬ CodePoolABI.typed bad6 paths[1]"),
            (18, slots[20], "¬ CodePoolABI.typed bad18 paths[1]"),
            (19, _tag(0), "¬ CodePoolABI.typed bad19 paths[2]"),
            (20, slots[18], "¬ CodePoolABI.typed bad20 paths[2]"),
            (21, slots[47], "¬ CodePoolABI.typed bad21 paths[3]"),
            (34, _path("VaultAccount"), "¬ CodePoolABI.typed bad34 paths[0]"),
            (47, slots[49], '¬ pot bad47 47 "BinFeePotBase"'),
            (48, _pot_schema(1, 2), "¬ schema bad48"),
            (49, slots[47], '¬ pot bad49 49 "BinFeePotQuote"'),
            (41, slots[9], "¬ CodeC10Literals.numeric bad41 41 numbers[1].2"),
            (37, slots[63], "¬ CodeC10Literals.numeric bad37 37 numbers[2].2"),
            (63, slots[37], "¬ CodeC10Literals.numeric bad63 63 numbers[3].2"),
            (13, 3, "offsets.all (fun a => CodeC10Literals.scalar bad13 a.1 == some a.2) = false"),
        ]:
            changed = list(slots)
            changed[index] = replacement
            lines.append(f"def bad{index} : CodeImage.File := {_pool([], changed)}")
            lines.append(f"example : {test} := by decide +kernel")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_callable_signatures(self):
        lines = [MODEL, f"def good : CodeImage.File := {_pool([], [0])}",
                 "example : CodeFillImage.signatures good = true := by decide +kernel"]
        reversed_pair = bytes([1, 2, 0, 0, 0, 5, 1, 5, 2])
        for pc, replacement in [
            (1644, _signature(1644, 48, [0], b"\x05\x01")),
            (2304, _signature(2304, 128, [0, 0, 2], b"\x06")),
            (2304, _signature(2304, 120, [0, 2, 0], b"\x06")),
            (3052, _signature(3052, 48, [0], reversed_pair, 3)),
            (3114, _signature(3114, 48, [0], PAIR, 2)),
            (3114, _signature(3052, 48, [0], PAIR, 3)),
        ]:
            bad = _pool([], [0], {pc: replacement})
            lines.append(f"example : CodeFillImage.signatures {bad} = false := by decide +kernel")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_fee_reserve_stores_and_faults(self):
        check_bundle(MODEL + """
open CodeFillCredit (step stepAt)
def inventory : SwapFees.Inventory := fun _ d =>
  if d then ⟨7,13,19,3,[⟨3,0,0⟩]⟩ else ⟨31,0,0,3,[⟨3,0,0⟩]⟩
def empty : SwapFees.Inventory := fun _ _ => BinLedger.empty
def fill : SwapExecution.Write := ⟨-1,15,23,2⟩
def readBin (s : SwapFees.Inventory) (k : Int) :=
  let b := s k true
  let q := s k false
  [b.reserve,q.reserve,b.pot,q.pot,b.growth,q.growth]

example : (step true fill inventory).map (fun s => (readBin s (-1),readBin s 0)) =
    some ([15,23,15,0,19 + 6666666666666666666666666666,0],[7,31,13,0,19,0]) := by
  decide +kernel

example : (stepAt false fill inventory true false).map (fun s => readBin s (-1)) =
    some [15,23,13,2,19,6666666666666666666666666666] := by
  rw [CodeFillCredit.admissible (Or.inr ⟨rfl,by decide,fun _ => ⟨rfl,rfl⟩⟩)]
  decide +kernel

-- Missing shares and zero supply both discard the staged reserve updates.
example : (stepAt true fill inventory false true).isNone ∧ (step true fill empty).isNone := by
  decide +kernel
example : (stepAt true {fill with fee := 0} empty false false).map (fun s => readBin s (-1)) =
    some [15,23,0,0,0,0] := by decide +kernel
""", ROOT / "formal")
