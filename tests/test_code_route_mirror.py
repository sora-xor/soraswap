# SPDX-License-Identifier: Apache-2.0
"""Independent reader paths with optional state, schema checks and serial readback."""
from pathlib import Path
from struct import pack
import sys
import unittest

from lean_test_support import build_lean_modules
from test_code_binding import PATH, _frame, _pointer
from test_code_header import ABI, _fields, _header, _row
from test_code_route_record import INTEGER, _body, _call, _event, _image, _literals, _vector

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeRouteMirrorHistory
open SoraSwap SoraSwap.CodeRouteMirror
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
"""


def _errors(missing=14):
    names = """IdenticalAssets InvalidFeePips InvalidAmount InvalidMinOut InvalidDirection
        InvalidBinStep InvalidBinId InvalidReserve RouterAccountIsOwner RouterOwnerMismatch
        RouterGuardianMismatch RouterPaused InvalidPaused SwapHistoryMissing UnexpectedDefaultFee
        InvalidTransferPermission AssetDefinitionMissing""".split()
    rows = [_fields(_fields(name.encode("ascii")), pack("<I", missing if k == 14 else k))
            for k, name in enumerate(names, 1)]
    return _fields(_fields(b"DlmmRouter::DlmmRouterError"), _vector(*rows))


def _metadata(error_table=_errors(), count=6):
    head_results = b"CS1\0" + pack("<Q", 1) + b"\x05\x00"
    head = _fields(pack("<Q", 2083 * 4), pack("<I", 32), b"CS1\0" + bytes(8), head_results)
    result = b"CS1\0" + pack("<QBI", 7, 1, count) + bytes([5, 7, 5, 0, 5, 2, 5, 2, 5, 2, 5, 0])
    mirror = _fields(pack("<Q", 385 * 4), pack("<I", 96), head_results, result)
    entries = _vector(_row(b"mirror_swap_history", 385 * 4), _row(b"swap_history_head", 2083 * 4))
    body = _fields(_fields(b"DlmmRouter"), b"k", ABI, bytes(8), b"x", b"y", _event(), bytes(8),
                   entries, _vector(mirror, _call(), head), b"z", _vector(error_table, b"a", b"b"),
                   bytes(8), bytes(8))
    return _header(body).split(b"LTLB")[0]


def _table(error_table=_errors()):
    items = _literals() + [6, 0]
    items[0] = _pointer(_frame(PATH, _fields(b"RouterOwner")))
    items[2] = _pointer(_frame(bytes.fromhex("5b180e67ce29ea5100af757f1a14a555"), error_table))
    items[6] = _pointer(_frame(INTEGER, bytes(4), 0), 17)
    items[29] = _pointer(_frame(bytes.fromhex("e4769984c81ce0e8b678f2eb06274ee3"), bytes(5), 0), 16)
    return items


def _lookup(name):
    return [0x311F1858, 0x340A0005, 0x200B1F58, 0x200C0001, 0x62010035, 0x200B0A00,
            0x340A0000 + name, 0x60000056, 0x60000050]


def _jump(pc, dest):
    return 0x46000000 | ((dest - pc) & 0xFFFF)


def _code():
    code = [0] * 2101
    saves = (3, 4, 5, 6, 7, 8, 9, 23, 24)
    code[37:43] = [0x600000E0, 0x200C0000, 0x200D0000, 0x200E0000, 0x200F0000, 0x60000004]
    code[385:416] = [
        0x201F1FA0, 0x311F0C08,
        *(0x311F0000 + (r << 8) + 8 * i for i, r in enumerate(saves, 2)),
        0x201B0A00, 0x30181B00, *_lookup(21), 0x20160A00, 0x20150000, 0x0F141615,
        0x2017000E, 0x23081401, 0x40080004, 0x200B1700, 0x340A0002, _jump(415, 37),
    ]
    code[416:453] = [
        *_lookup(21), 0x20170A00, 0x20160000, 0x0F151716, 0x41150002, _jump(429, 628),
        0x200B1700, 0x340A0001, 0x62010036, 0x30170A08, 0x20090010, 0x200A0900,
        0x600000F0, 0x20160A00, 0x20150001, 0x31161500, 0x31161708, 0x20171600,
        0x340A0000, 0x60000050, 0x200B0A00, 0x340A0001, 0x62010036, 0x30150A08,
        0x30161700, 0x41160002, _jump(450, 636), 0x30161708, 0x20091600,
    ]
    code[628:638] = [0x20040010, 0x200A0400, 0x600000F0, 0x20160A00, 0x200E0000,
                     0x31160E00, 0x20171600, _jump(635, 442), 0x20091500, _jump(637, 453)]
    for i, (name, schema, zero) in enumerate(((22, 5, 6), (23, 24, 29), (25, 24, 29),
                                               (26, 24, 29), (27, 5, 6))):
        pc, absent = 453 + 31 * i, 638 + 10 * i
        r, flag = 8 - i, 20 - i
        target = r if i < 4 else 15
        scratch = 23 if i < 4 else 24
        code[pc:pc + 31] = [
            *_lookup(name), 0x20000A00 + (r << 16), 0x20160000, 0x0F000016 + (flag << 16) + (r << 8),
            0x41000002 + (flag << 16), _jump(pc + 13, absent), 0x200B0000 + (r << 8), 0x340A0000 + schema,
            0x62010036, 0x30000A08 + (r << 16), 0x20000010 + ((r - 1) << 16), 0x200A0000 + ((r - 1) << 8),
            0x600000F0, 0x20160A00, 0x20000001 + (flag << 16), 0x31160000 + (flag << 8),
            0x31160008 + (r << 8), 0x20001600 + (flag << 16), 0x30160000 + (flag << 8), 0x41160002,
            _jump(pc + 28, absent + 8), 0x30160008 + (flag << 8), 0x20001600 + (target << 16),
        ]
        code[absent:absent + 10] = [
            0x20000010 + (scratch << 16), 0x200A0000 + (scratch << 8), 0x600000F0, 0x20160A00,
            0x20150000, 0x31161500, 0x20001600 + (flag << 16), _jump(absent + 7, pc + 26),
            0x34000000 + (target << 16) + zero, _jump(absent + 9, pc + 31),
        ]
    code[608:628] = [
        0x301D1F08, 0x311D0900, 0x311D0808, 0x311D0710, 0x311D0618, 0x311D0520, 0x311D0F28,
        0x200A1D00, 0x350B001C,
        *(0x30001F00 + (r << 16) + 8 * i for i, r in enumerate(saves, 2)),
        0x201F1F60, 0x48000100,
    ]
    code[1269:1444] = _body()
    code[2083:2101] = [
        0x201F1FE0, 0x311F0C08, 0x311F1710, 0x311F1818, 0x340A0013, 0x60000050,
        0x200B0A00, 0x340A0005, 0x62010036, 0x30150A08, 0x301D1F08, 0x311D1500,
        0x200A1D00, 0x350B0003, 0x30171F10, 0x30181F18, 0x201F1F20, 0x48000100,
    ]
    assert len(code) == 2101
    return code


class CodeRouteMirrorTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeRouteMirrorHistory")

    def test_verified_write_and_readback(self):
        image = _image(_metadata(), _table(), _code(), pc=0)
        check_bundle(MODEL + f"def sample : CodeImage.File := {image}\n" + """
theorem ok : Bound sample := checked (by decide +kernel)
theorem writer : CodeRouteRecord.Checked sample := CodeRouteRecord.checked (by decide +kernel)
def start : Snapshot :=
  ⟨fun c => if c = CodeRouteRecord.head then 8 else 505,
   fun c => decide (c = CodeRouteRecord.atID 21 8),
   fun n k => if n = 0 ∧ k = 21 then some 12 else none⟩
def a : CodeRouteRecord.Input := ⟨17,1,300,101,0,278⟩
def b : CodeRouteRecord.Input := ⟨13,0,700,204,201,279⟩
example : readRow sample start 5 = some (.abort 14) := by rw [ok.exact]; rfl
example : readRow sample start 8 = some (.returned [505,0,0,0,0,0]) := by rw [ok.exact]; rfl
example : readRow sample start (-1) = some (.returned [12,0,0,0,0,0]) := by rw [ok.exact]; rfl
example : readRow sample start (-2) = some (.abort 14) := by rw [ok.exact]; rfl
example : (written sample start [a,b]).bind (readHead sample) = some [10] :=
  ok.headAfter writer start [a,b]
example : (written sample start [a,b]).bind (fun t => readRow sample t 9) =
    some (.returned [17,1,300,101,0,278]) := ok.readBack writer start [] [b] a
example : (written sample start [a,b]).bind (fun t => readRow sample t 10) =
    some (.returned [13,0,700,204,201,279]) := ok.readBack writer start [a] [] b
""", ROOT / "formal")

    def test_control_flow_and_return_mutations(self):
        code = _code()
        code[616], code[2096] = 0x200B0006, 0x200B0001
        # No literal overhead needed for these isolated control-flow checks.
        code[1269:1444] = [0] * 175
        raw = sum(word << (32 * i) for i, word in enumerate(code))
        lines = [f'def good : CodeImage.File := ⟨"sample",{4 * len(code)},{raw:#x},0⟩',
                 "example : extract good = some expected := by decide +kernel",
                 "example : extractHead good = some [.scalar 19] := by decide +kernel"]
        for pc, word in (
            (42, 0x60000051), (399, 0x340A0001), (410, 0x2017000D), (412, 0x41080004),
            (414, 0x340A0001), (422, 0x340A0016), (442, 0x340A000B), (450, _jump(450, 646)),
            (465, 0x40140002), (469, 0x60000051), (473, 0x600000AA), (480, 0x40160002),
            (632, 0x200E0001), (641, 0x20090000), (2090, 0x340A0018), (2096, 0x200B0006),
        ):
            self.assertNotEqual(code[pc], word)
            lines.append(f"def bad{pc} := {{good with raw := good.raw ^^^ ({code[pc] ^ word} <<< {32 * pc})}}")
            op = "extract" if pc < 2083 else "extractHead"
            lines.append(f"example : {op} bad{pc} = none := by decide +kernel")
        for pc, word in ((646, 0x34080009), (611, 0x311D0610)):
            lines.append(f"def alt{pc} := {{good with raw := good.raw ^^^ ({code[pc] ^ word} <<< {32 * pc})}}")
            lines.append(f"example : extract alt{pc} ≠ some expected := by decide +kernel")
        check_bundle(MODEL + "\n".join(lines), ROOT / "formal")

    def test_error_declaration_and_tuple_count(self):
        wrong_error = _image(_metadata(_errors(18)), _table())
        wrong_count = _image(_metadata(count=5), _table())
        check_bundle(MODEL + f"""
def e : CodeImage.File := {wrong_error}
def t : CodeImage.File := {wrong_count}
example : declared e = false := by decide +kernel
example : signatures t = false := by decide +kernel
""", ROOT / "formal")
