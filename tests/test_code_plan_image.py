# SPDX-License-Identifier: Apache-2.0
"""Compiled and synthetic C10 DLMM plans, signed constants and typed index bindings."""
import os
from pathlib import Path
import re
from struct import pack, unpack_from
import unittest

from c10_pool_support import block, pool_image
from lean_test_support import build_lean_modules
from test_code_basket_fields import _path, _tag
from test_code_bin_price import DECIMAL
from test_code_binding import _frame, _pointer
from test_c10_header import c10, _header, _fields, _row
from test_code_pool_inverse import _signature
from test_code_route_record import INTEGER, NAME, _vector
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodePlanImage
open SoraSwap
open CodePlanImage (check signatures typed paths numbers offsets)
set_option Elab.async false
set_option maxRecDepth 70000
set_option maxHeartbeats 20000000
"""


def _metadata(replace=None):
    integer, qty = b"\x05\x00", b"\x05\x02"
    fills = bytes([1, 3, 0, 0, 0, 5, 2, 5, 2, 4, 64, 1, 4, 0, 0, 0, 5, 0, 5, 2, 5, 2, 5, 2])
    calls = {
        1: _signature(1, 32, [0], integer),
        985: _signature(985, 64, [0, 0], integer),
        1255: _signature(1255, 48, [8], integer),
        1300: _signature(1300, 80, [2, 2, 0], qty),
        1534: _signature(1534, 48, [0], qty),
        1589: _signature(1589, 48, [0], qty),
        2991: _signature(2991, 64, [2, 0], qty),
        3025: _signature(3025, 32, [0], b"\x05\x01"),
        3176: _signature(3176, 48, [2, 0], qty),
        3731: _signature(3731, 32, [2, 2], qty),
        7134: _signature(7134, 368, [2, 2, 0, 0], fills, 9),
    }
    calls.update(replace or {})
    body = _fields(_fields(b"DlmmPool"), b"k", c10.ABI, bytes(8), b"x", b"y", bytes(8), bytes(8),
                   _vector(_row(b"main", 0)), _vector(*calls.values()), *[b"z"] * 4)
    return _header(body).split(b"LTLB")[0]


def _number(n, decimal=False):
    magnitude = ~n if n < 0 else n
    size = magnitude.bit_length() // 8 + 1 if n else 0
    body = pack("<I", size) + n.to_bytes(size, "little", signed=True) + bytes(int(decimal))
    return _pointer(_frame(DECIMAL if decimal else INTEGER, body, 0), 18 if decimal else 17)


def _table():
    slots = [0] * 81
    slots[1], slots[8], slots[13] = 1, 3, 2
    slots[6], slots[19], slots[28], slots[59] = _tag(0), _tag(2), _tag(1), _tag(8)
    for index, name in [(7, b"BinPrice"), (18, b"BinReserveBase"), (20, b"BinReserveQuote"),
                        (25, b"PreviousIndexedBin"), (26, b"NextIndexedBin")]:
        slots[index] = _pointer(_frame(NAME, _fields(name)), 3)
    for index, name in [(34, "ActiveBin"), (50, "FeePips"), (58, "BaseAsset"), (60, "QuoteAsset"),
                        (62, "BinLiquidityCap"), (64, "InitialPrice"), (69, "ImpactCapBps"),
                        (70, "MinReserveBase"), (71, "MinReserveQuote"), (72, "MaxBinsPerSwap")]:
        slots[index] = _path(name)
    for index, value in [(0, 0), (9, 1), (24, 64), (29, 200001), (30, -200001),
                         (33, 200000), (41, 28), (79, 12)]:
        slots[index] = _number(value)
    for index, value in [(42, 1000000), (43, 1), (63, 0), (80, 10000)]:
        slots[index] = _number(value, True)
    quantity = bytes.fromhex("e4769984c81ce0e8b678f2eb06274ee3")
    slots[37] = _pointer(_frame(quantity, bytes(5), 0), 16)
    return slots


def _words():
    # Compose only the constant lists in the three source modules, with
    # unrepresented PCs left blank. No compiled artifact is required.
    plan = (ROOT / "formal/SoraSwap/CodePlanBlocks.lean").read_text()
    code = [0] * 7988
    for pc, symbol in re.findall(r"^  \((\d+),([\w.]+)\)", plan, re.M):
        module, _, name = symbol.rpartition(".")
        words = block(module or "CodePlanBlocks", name)
        start = int(pc)
        assert not any(code[start:start + len(words)])
        code[start:start + len(words)] = words
    assert len(code) == 7988 and all(code[7134:]) and sum(map(bool, code[:7134])) == 467
    return code


def _pool(code, slots, calls=None):
    return pool_image(_metadata(calls), slots, code)


class PlanImageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodePlanExecution", "SoraSwap.CodeBinExample")

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires a selected C10 build")
    def test_compiled(self):
        raw = (Path(os.environ["SORASWAP_C10_ARTIFACTS"]) / "dlmm/dlmm_pool.to").read_bytes()
        _, offset, _ = c10.parse(raw)
        for pc, word in enumerate(_words()):
            if word:
                self.assertEqual(unpack_from("<I", raw, offset + 4 * pc)[0], word, pc)
        image = f'⟨"dlmm.dlmm_pool",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
        imports = "import SoraSwap.CodePlanExecution\nimport SoraSwap.CodeBinExample\n"
        check_bundle(imports + MODEL + f"def pool : CodeImage.File := {image}\n" + """
set_option maxRecDepth 140000
set_option maxHeartbeats 36000000
theorem complete : CodePlanImage.Verified pool :=
  CodePlanImage.verified (by decide +kernel)
theorem prices : CodePoolInverse.check pool = true := by decide +kernel

def edge := 2^64 - FillHeap.bytes
theorem region : FillHeap.Allocated edge := by unfold FillHeap.Allocated; decide +kernel

-- The file is concrete. The initial heap may contain arbitrary stale data.
theorem amounts (old : FillHeap.Heap) :
    (CodePlanExecution.plan pool CodeBinExample.pool edge 300 278 true old).map
      (fun (z,h) => (z,h edge,(FillReader.reads edge 1).map h)) =
      some ((300,278,edge),.raw 2,[.integer 1,.quantity 278,.quantity 221,.quantity 2]) := by
  rw [CodePlanExecution.exactFile complete prices region CodeBinExample.valid,CodeBinExample.full]
  rfl

theorem slippage (old : FillHeap.Heap) :
    CodePlanExecution.plan pool CodeBinExample.pool edge 300 279 true old = none := by
  rw [CodePlanExecution.exactFile complete prices region CodeBinExample.valid,
    CodeBinExample.balances.2.2.2.2]
  rfl
""", ROOT / "formal")

    def test_complete_plan_and_word_projection(self):
        check_bundle(MODEL + f"def pool : CodeImage.File := {_pool(_words(), _table())}\n" + """
open CodePlanBlocks (body callees follows word)
#guard check pool
theorem ok : CodePlanBlocks.Bound pool := CodePlanBlocks.bound (by decide +kernel)
example : follows 7134 body 7988 = true ∧ body.length = 27 ∧ callees.length = 10 ∧
    (body.flatMap Prod.snd).length = 854 ∧ (callees.flatMap Prod.snd).length = 467 :=
  by decide +kernel
example : 985 + 66 < (CodeImage.text pool).size ∧
    CodeFlow.fetch (CodeImage.text pool) (985 + 66) = 0x34b8001e := by
  exact word ok (pc := 985) (ws := CodePlanBlocks.adjacent) (i := 66)
    (by decide +kernel) (by decide)
example : 7753 + 26 < (CodeImage.text pool).size ∧
    CodeFlow.fetch (CodeImage.text pool) (7753 + 26) = 0x318ec000 := by
  exact word ok (pc := 7753) (ws := FillPush.appendCode) (i := 26)
    (by decide +kernel) (by decide)
example : 7982 + 5 < (CodeImage.text pool).size ∧
    CodeFlow.fetch (CodeImage.text pool) (7982 + 5) = 0x4607fda9 := by
  exact word ok (pc := 7982) (ws := CodePlanBlocks.complete) (i := 5)
    (by decide +kernel) (by decide)
example : check {pool with size := pool.size - 4} = false := by decide +kernel
""", ROOT / "formal")

    def test_changed_callees_and_body_words(self):
        # One independent probe per block, including both sentinel lookups,
        # directional price branches, list publication and loop back edges.
        callees = [
            (8, 0x6001010E), (1005, 0x3450001A), (1059, 0x34500019), (1298, 0x34B0000C),
            (1312, 0x6001014E), (1547, 0x34500014), (1602, 0x34500012), (3005, 0x46080015),
            (3043, 0x3458002b), (3190, 0x60010150), (3741, 0x41500006),
        ]
        body = [
            (7155, 0x31EFC028), (7160, 0x3450003C), (7252, 0x3450003E), (7290, 0x460FE760),
            (7318, 0x20A00041), (7331, 0x3458000A), (7421, 0x6001014E), (7458, 0x3450003C),
            (7473, 0x4607FF24), (7508, 0x34600027), (7574, 0x34500046), (7607, 0x34500048),
            (7670, 0x60010150), (7704, 0x405000B5), (7751, 0x60010143), (7756, 0x4294408E),
            (7779, 0x318EC008), (7797, 0x40A80007), (7815, 0x60010144), (7836, 0x4078005D),
            (7850, 0x34500047), (7877, 0x60010147), (7887, 0x6001014D), (7921, 0x34280007),
            (7928, 0x34500045), (7957, 0x3458001D), (7981, 0x4607FD77), (7987, 0x4607FDA8),
        ]
        code = _words()
        lines = [MODEL, f"def pool : CodeImage.File := {_pool(code, _table())}"]
        for pc, word in callees + body:
            self.assertNotEqual(code[pc], word)
            lines.append(f"def bad{pc} := {{pool with raw := pool.raw ^^^ "
                         f"({code[pc] ^ word} <<< (8 * pool.offset + {32 * pc}))}}")
            lines.append(f"#guard !check bad{pc}")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_signed_bounds_and_typed_fields(self):
        # Recompute the frames and digests even for wrong names, types and
        # numbers. Each test exercises its intended rule in isolation.
        slots = _table()
        lines = [MODEL, f"def pool : CodeImage.File := {_pool(_words(), slots)}",
                 "#guard paths.all fun a => decide (typed pool a)",
                 "#guard numbers.all fun a => decide (CodeC10Literals.numeric pool a.1 a.2)",
                 "#guard offsets.all fun a => CodeC10Literals.scalar pool a.1 == some a.2"]
        for index, replacement, field in [
            (6, _tag(2), 0), (7, _path("BinPrice"), 0), (28, _tag(2), 0),
            (18, slots[20], 1), (19, _tag(1), 2),
            (25, slots[26], 3), (26, slots[25], 4), (34, slots[50], 5),
            (58, slots[60], 7), (59, _tag(7), 8), (62, slots[70], 9),
            (64, slots[7], 10), (69, slots[72], 11), (70, slots[71], 12),
            (71, slots[70], 13), (72, slots[69], 14),
        ]:
            changed = list(slots)
            changed[index] = replacement
            lines.append(f"def bad{index} : CodeImage.File := {_pool([], changed)}")
            lines.append(f"#guard !decide (typed bad{index} paths[{field}])")
        for index, replacement, entry in [
            (24, _number(65), 2), (29, slots[30], 3), (30, _number(-200000), 4),
            (33, slots[29], 5), (37, slots[63], 7), (79, slots[41], 11),
            (80, _number(10000), 12),
        ]:
            changed = list(slots)
            changed[index] = replacement
            lines.append(f"def bad{index} : CodeImage.File := {_pool([], changed)}")
            lines.append(f"#guard !decide (CodeC10Literals.numeric bad{index} {index} numbers[{entry}].2)")
        for index, replacement in [(1, 2), (8, 4), (13, 3)]:
            changed = list(slots)
            changed[index] = replacement
            lines.append(f"def bad{index} : CodeImage.File := {_pool([], changed)}")
            lines.append(f"example : offsets.all (fun a => CodeC10Literals.scalar bad{index} a.1 == "
                         "some a.2) = false := by decide +kernel")
        # Attach exactly the original program after the rebuilt table so that
        # the top-level test must reject the metadata, even with valid code.
        lines.append("""
def withCode (f : CodeImage.File) : CodeImage.File :=
  {f with raw := f.raw + ((pool.raw >>> (8 * pool.offset)) <<< (8 * f.offset)),
          size := f.offset + (pool.size - pool.offset)}
#guard CodePlanBlocks.check (withCode bad25)
#guard !check (withCode bad25)
#guard !check (withCode bad30)
#guard !check (withCode bad8)
""")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_private_call_signatures(self):
        # The planner signature includes its initial stack allocation.
        slots = _table()
        lines = [MODEL, """
def entry (f : CodeImage.File) : CodeImage.File :=
  {f with raw := f.raw + (0x20fffe90 <<< (8 * f.offset + 32 * 7134)),
          size := f.offset + 4 * 7135}
""", f"#guard signatures (entry {_pool([], slots)})"]
        for pc, replacement in [
            (1, _signature(1, 32, [0], b"\x05\x02")),
            (985, _signature(985, 64, [0, 2], b"\x05\x00")),
            (1255, _signature(1255, 48, [7], b"\x05\x00")),
            (1300, _signature(1300, 80, [2, 0, 2], b"\x05\x02")),
            (1534, _signature(1534, 40, [0], b"\x05\x02")),
            (1589, _signature(1534, 48, [0], b"\x05\x02")),
            (3176, _signature(3176, 48, [0, 2], b"\x05\x02")),
        ]:
            bad = _pool([], slots, {pc: replacement})
            lines.append(f"#guard !signatures (entry {bad})")
        check_bundle("\n".join(lines), ROOT / "formal")
