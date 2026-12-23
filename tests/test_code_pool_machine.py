# SPDX-License-Identifier: Apache-2.0
"""Synthetic pool ABI, swap, quote, transfer and checked-debit fragments."""
from pathlib import Path
from struct import pack
import unittest

from lean_test_support import build_lean_modules
from test_code_basket_fields import _path, _tag
from test_code_binding import _frame, _pointer
from test_c10_header import c10, _fields, _header, _row
from c10_pool_support import pool_image, block
from test_code_pool_inverse import _signature
from test_code_route_record import INTEGER, _vector
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodePoolTable
open SoraSwap SoraSwap.CodePoolMachine
open CodePoolABI (direction view)
open CodeQuoteIR (State get top)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
"""


def _metadata(bool_role=3):
    qty = b"\x05\x02"
    plan_result = bytes([1, 3, 0, 0, 0, 5, 2, 5, 2, 4, 64, 1, 4, 0, 0, 0, 5, 0, 5, 2, 5, 2, 5, 2])
    calls = _vector(
        _signature(2981, 16, [], b"\x05\x07"), _signature(4257, 80, [7, 7, 8, 2], b"\x06"),
        _signature(4932, 144, [2, 0, 2, bool_role], qty),
        _signature(6758, 224, [7, 7, 2, 2, 0, 0], qty),
        _signature(6971, 160, [8, 2, 2], qty), _signature(7060, 112, [2, 2], qty),
        _signature(7097, 112, [2, 2], qty), _signature(7134, 368, [2, 2, 0, 0], plan_result, 9),
    )
    public = _vector(*(_row(key, pc * 4) for key, pc in (
        (b"execution_account", 2981), (b"quote_exact_in", 4932), (b"swap_exact_in", 6971),
        (b"swap_exact_in_base", 7060), (b"swap_exact_in_quote", 7097),
    )))
    body = _fields(_fields(b"DlmmPool"), b"k", c10.ABI, bytes(8), b"x", b"y", bytes(8), bytes(8),
                   public, calls, *[b"z"] * 4)
    return _header(body).split(b"LTLB")[0]


def _table():
    slots = [0] * 61
    for i, value in ((1, 1), (5, 6), (8, 3), (17, 4)):
        slots[i] = value
    # Marker for published errors. The complete ABI is checked against the compiler image.
    slots[4] = _path("DlmmPoolError")
    slots[0] = _pointer(_frame(INTEGER, bytes(4), 0), 17)
    slots[9] = _pointer(_frame(INTEGER, pack("<IB", 1, 1), 0), 17)
    slots[37] = _pointer(_frame(bytes.fromhex("e4769984c81ce0e8b678f2eb06274ee3"), bytes(5), 0), 16)
    slots[15], slots[16] = _path("VaultAccount"), _tag(7)
    slots[58], slots[59], slots[60] = _path("BaseAsset"), _tag(8), _path("QuoteAsset")
    return slots


def _fill_loop():
    direction = block("FillEntry", "directionCode")
    def reader(name):
        return block("FillReader", name)

    def posting(name):
        return block("FillPosting", name)

    return (direction[38:] + reader("setup") + posting("cursorInit") + reader("guardWords")
            + reader("loadWords") + posting("baseCode") + posting("quoteCode") + posting("callCode")
            + reader("advance") + posting("cursorSave") + reader("back")
            + block("FillPayments", "debitCode")[:9])


def _code():
    # Isolate the quote, account and swap programs in a synthetic C10 image.
    # Unmodelled callees cannot supply instructions to the interpreters.
    code = [0] * 7450
    code[2981:2991] = [
        0x20fffff0, 0x3167c008, 0x60010027, 0x20b28000, 0x30efc008, 0x31b74000,
        0x20574000, 0x35580001, 0x20ffc010, 0x48004000,
    ]
    code[4932:4994] = [
        0x20ffff70, 0x310fc000, 0x3167c010, 0x312fc018, 0x3137c020, 0x313fc028,
        0x3147c030, 0x314fc038, 0x31bfc040, 0x31c7c048, 0x20da8000, 0x30c6c000,
        0x30bec008, 0x304ec010, 0x3046c018, 0x2055c000, 0x34580000, 0x6001010a,
        0x40500025, 0x20b00001, 0x20ad8000, 0x2038001c, 0x232d4001, 0x40280004,
        0x2059c000, 0x34500004, 0x4607ed02, 0x40400021, 0x34b00009, 0x31c7c050,
        0x314fc058, 0x31b7c060, 0x31bfc068, 0x2057c050, 0x35580011, 0x2067c070,
        0x35680008, 0x46080875, 0x30a7c070, 0x309fc078, 0x3097c080, 0x30efc010,
        0x319f4000, 0x20574000, 0x35580001, 0x302fc018, 0x3037c020, 0x303fc028,
        0x3047c030, 0x304fc038, 0x30bfc040, 0x30c7c048, 0x300fc000, 0x20ffc090,
        0x48004000, 0x2055c000, 0x34580009, 0x6001010a, 0x20aa8000, 0x4607ffda,
        0x34b00000, 0x4607ffe0,
    ]
    for pc, module, name in (
        (96, "FillPayments", "abortCode"), (4257, "FillPayments", "moveCode"),
        (4316, "FillPayments", "moveReturn"), (6758, "FillEntry", "directionCode"),
        (6872, "FillPayments", "debitCode"), (6942, "FillPayments", "debitReturn"),
        (6955, "FillPayments", "alternatives"), (6971, "FillEntry", "genericCode"),
        (7060, "FillEntry", "directBase"), (7097, "FillEntry", "directQuote"),
        (7134, "FillExit", "frameCode"), (7383, "FillExit", "exitCode"),
    ):
        segment = block(module, name)
        code[pc:pc + len(segment)] = segment
    code[6796:6881] = _fill_loop()
    assert len(code) == 7450 and all(code[6758:7156])
    return code


def _pool(words, bool_role=3):
    return pool_image(_metadata(bool_role), _table(), words)


class PoolMachineTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodePoolTable")

    def test_all_entrypoints_and_debit(self):
        check_bundle(MODEL + f"def sample : CodeImage.File := {_pool(_code())}\n" + """
theorem ok : CodePoolTable.Verified sample := CodePoolTable.verified (by decide +kernel)
example : extract sample direction = some CodePoolTable.settle := ok.internal
example : extract sample move = some CodePoolTable.transfer := ok.helper
example : CodePoolFrame.extract sample = some CodePoolFrame.expected := ok.finalBlock
example : ∀ m, extract sample m.shape = some (CodePoolTable.program m) := ok.publicAt
""", ROOT / "formal")

    def test_program_mutations(self):
        code = _code()
        groups = [
            ("extract @ account", "program .execution", [
                (2983, 0x600000a4),
            ]),
            ("extract @ view", "program .quoteView", [
                (4953, 0x2038001b), (4959, 0x41400021), (4962, 0x31bfc058),
                (4966, 0x35580008), (4968, 0x35680001), (4974, 0x31a74000),
                (4992, 0x34b00009),
            ]),
            ("extract @ swap", "program .selected", [
                (6987, 0x60010027), (6994, 0x60000050), (7010, 0x3450003a),
                (7025, 0x41180004), (7033, 0x34d80009), (7040, 0x4608005e),
            ]),
            ("extract @ base", "program .base", [
                (7075, 0x31c7c048), (7077, 0x34d80000), (7082, 0x35580011),
            ]),
            ("extract @ CodePoolMachine.quote", "program .quoteSide", [
                (7116, 0x34d80009), (7120, 0x2067c070), (7130, 0x30c7c020),
            ]),
            ("extract @ move", "transfer", [
                (96, 0x60000004), (99, 0x20700001), (101, 0x60000051),
                (4274, 0x40500002), (4283, 0x2038001c), (4287, 0x34500000),
                (4291, 0x205e0000), (4292, 0x20620000), (4293, 0x206a4000),
                (4289, 0x20380001), (4310, 0x60000051), (4311, 0x20b00001),
            ]),
            ("extract @ direction", "settle", [
                (6781, 0x31afc0a0), (6789, 0x35680001), (6795, 0x3037c0c8),
                (6885, 0x3450003c), (6903, 0x34500039), (6913, 0x30dfc038),
                (6919, 0x460fff58), (6927, 0x30dfc018), (6930, 0x30dfc030),
                (6935, 0x35680008), (6938, 0x30dfc030), (6950, 0x30bfc080),
            ]),
            ("CodePoolFrame.extract @", "expected", [
                (7136, 0x3167c008), (7153, 0x31efc030), (7154, 0x30eec010),
                (7388, 0x205fc000), (7392, 0x20700001), (7399, 0x2028001e),
                (7406, 0x3057c030), (7413, 0x2038001d), (7415, 0x41280004),
                (7420, 0x305fc018), (7423, 0x2038001e), (7425, 0x41280004),
                (7432, 0x31174008), (7433, 0x30dfc030), (7436, 0x35580001),
                (7446, 0x30c7c138),
            ]),
        ]
        lines = [MODEL, f"def sample : CodeImage.File := {_pool(code)}"]
        for routine, reference, mutations in groups:
            namespace = "CodePoolFrame" if routine.startswith("CodePoolFrame") else "CodePoolTable"
            for pc, word in mutations:
                self.assertNotEqual(word, code[pc])
                lines.append(f"def bad{pc} := {{sample with raw := sample.raw ^^^ "
                             f"({word ^ code[pc]} <<< (8 * sample.offset + {32 * pc}))}}")
                target = routine.replace("@", f"bad{pc}")
                lines.append(f"example : {target} ≠ some ({namespace}.{reference}) := by decide +kernel")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_publications_and_bool_role(self):
        code = _code()
        lines = [MODEL, f"def wrong : CodeImage.File := {_pool(code, bool_role=0)}",
                 "example : CodePoolTable.signatures wrong = false := by decide +kernel",
                 "example : CodePoolTable.publication wrong = true := by decide +kernel"]
        # Publication is an independent requirement even when a register copy preserves dataflow.
        for pc in (4276, 4295, 4307, 6998, 7020):
            self.assertEqual(code[pc], 0x600000E0)
            lines.append(f"def skip{pc} := {{wrong with raw := wrong.raw ^^^ "
                         f"({code[pc] ^ 0x20528000} <<< (8 * wrong.offset + {32 * pc}))}}")
            lines.append(f"example : CodePoolTable.publication skip{pc} = false := by decide +kernel")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_fill_and_debit_frames(self):
        check_bundle(MODEL + """
def sp := top - direction.bytes
def before : State :=
  ⟨[(31,.frame sp),(6,.value (.result 6790 2)),(24,.literal 7)],
   [(sp+24,.value (.arg 0)),(sp+48,.value (.result 6790 0)),(sp+56,.value (.result 6790 1)),
    (sp+64,.literal 7),(sp+144,.saved 24),(sp+192,.literal 7)],[(0,.literal 7)]⟩
example : (resume before).map (fun s => [s.reg 31,s.reg 6,s.reg 24,get s.stack (sp+24),
    get s.stack (sp+48),get s.stack (sp+56),get s.stack (sp+64),get s.stack (sp+144),
    get s.stack (sp+192),get s.out 0]) =
      some [.frame sp,.unknown,.unknown,.value (.arg 0),.value (.result 6790 0),
        .value (.result 6790 1),.unknown,.saved 24,.unknown,.unknown] := by decide +kernel
example : (resume (before.set 31 (.frame (sp+8)))).isNone := by decide +kernel

def fp := CodePoolFrame.frame
def preserved : State :=
  ⟨[(31,.frame fp)],(fp+56,.literal 22)::CodePoolFrame.kept.map (fun (k,v) => (fp+k,v)),[]⟩
example : CodePoolFrame.ready preserved = true ∧
    CodePoolFrame.ready {preserved with out := [(0,.immediate 0)]} = false ∧
    CodePoolFrame.ready {preserved with stack := (fp+48,.unknown)::preserved.stack} = false := by
  decide +kernel
example :
    let s := CodePoolFrame.resume preserved
    [s.reg 20,get s.stack (fp+24),get s.stack (fp+56),get s.stack (fp+88),
     get s.stack (fp+136),get s.stack (fp+320)] =
      [.value (.arg 4),.value (.arg 0),.unknown,.value (.arg 6),.value (.arg 5),.saved 24] := by
  decide +kernel
""", ROOT / "formal")
