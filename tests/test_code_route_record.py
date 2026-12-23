# SPDX-License-Identifier: Apache-2.0
"""Synthetic router record helper, callable roles, event schema and indexed state."""
from pathlib import Path
from struct import pack
import sys
import unittest

from lean_test_support import build_lean_modules
from test_code_binding import PATH, SCHEMA, _frame, _pointer
from test_code_header import ABI, _fields, _header, _row

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

PRELUDE = """
import SoraSwap.CodeRouteRecordHistory
open SoraSwap SoraSwap.CodeRouteRecord
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
"""
START = 1269
NAME = bytes.fromhex("b73a6bf4d29e5b67bc7360d7dc5ea5b9")
INTEGER = bytes.fromhex("07c039457363b9e1d36bbd31d93dec4a")


def _vector(*rows):
    return pack("<Q", len(rows)) + _fields(*rows)


def _event(tags=(0, 2, 2, 2, 0)):
    names = _vector(*(_fields(s) for s in (
        b"record_id", b"amount_in", b"amount_out", b"min_out", b"input_is_base")))
    root = pack("<I", 0) + _fields(_fields(_fields(b"DlmmRouter::swap_executed"), names))
    leaves = [pack("<I", 5) + _fields(pack("<I", k)) for k in tags]
    return _vector(_fields(_fields(b"swap_executed"), _fields(_vector(root, *leaves))))


def _call(pc=START, frame=96, args=(7, 0, 2, 2, 2)):
    slots = b"CS1\0" + pack("<Q", len(args)) + b"".join(bytes([5, k]) for k in args)
    unit = b"CS1\0" + pack("<Q", 1) + b"\x06"
    return _fields(pack("<Q", pc * 4), pack("<I", frame), slots, unit)


def _metadata(event=_event(), calls=_vector(_call())):
    body = _fields(_fields(b"DlmmRouter"), b"k", ABI, bytes(8), b"x", b"y", event,
                   bytes(8), _vector(_row(b"main", 0)), calls, *[b"z"] * 4)
    return _header(body).split(b"LTLB")[0]


def _literals():
    items = [0] * 28
    for j, code in ((1, 7), (5, 0), (24, 2)):
        body = pack("<Q", 8) + b"KSV1\x01\x00\x05" + bytes([code])
        items[j] = _pointer(_frame(SCHEMA, body, 0))
    items[3] = 1
    items[9] = _pointer(_frame(INTEGER, pack("<IB", 1, 1), 0), 17)
    items[19] = _pointer(_frame(PATH, _fields(b"SwapHistoryHead")))
    for j, suffix in zip((21, 22, 23, 25, 26, 27),
                         (b"Trader", b"InputIsBase", b"AmountIn", b"AmountOut", b"MinOut", b"Slot")):
        items[j] = _pointer(_frame(NAME, _fields(b"SwapHistory" + suffix)), 3)
    return items


def _image(header, items=(), words=(), *, pc=START):
    start = 16 + 8 * len(items)
    directory = payload = b""
    for item in items:
        is_scalar = isinstance(item, int)
        directory += pack("<Q", (is_scalar << 56) + start + len(payload))
        payload += pack("<Q", item) if is_scalar else item
    pad = (49 - len(header) - start - len(payload)) % 4
    raw = header + b"LTLB" + pack("<III", len(items), pad, len(payload)) + directory + payload + bytes(pad)
    code = b"".join(pack("<I", w) for w in words)
    offset = len(raw)
    if words:
        raw += bytes(4 * pc) + code
    return f'⟨"dlmm.dlmm_router",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'


def _pack_word(register, schema):
    return [0x311F0050 + (register << 8), 0x340A0000 + schema, 0x200B1F50,
            0x200C0001, 0x62010035, 0x200B0A00]


def _store(name, temp, src, schema):
    return [*_pack_word(6, 5), 0x340A0000 + name, 0x60000056, 0x20000A00 + (temp << 16),
            *_pack_word(src, schema), 0x200A0000 + (temp << 8), 0x60000051]


def _body():
    saves = (4, 5, 6, 7, 8, 9, 23, 24)
    return [
        0x201F1FA0, 0x311F0C08,
        *(0x311F0000 + (r << 8) + 8 * i for i, r in enumerate(saves, 2)),
        0x201B0A00, 0x30181B00, 0x30171B08, 0x30091B10, 0x30081B18, 0x30071B20,
        0x340A0013, 0x60000050, 0x200B0A00, 0x340A0005, 0x62010036, 0x30150A08,
        0x200A1500, 0x340B0009, 0x200C0000, 0x200D0000, 0x200E0000, 0x62010105,
        0x20060A00, *_pack_word(6, 5), 0x340A0013, 0x60000051,
        *_store(21, 4, 24, 1), *_store(22, 5, 23, 5), *_store(23, 5, 9, 24),
        *_store(25, 5, 8, 24), *_store(26, 5, 7, 24),
        0x62010021, 0x20180A00, 0x200A1800, 0x62010101, 0x20050A00,
        *_store(27, 4, 5, 5),
        0x20180000, 0x20050028, 0x200A0500, 0x600000F0, 0x20040A00,
        0x31040600, 0x31040908, 0x31040810, 0x31040718, 0x31041720,
        0x20170005, 0x200A1800, 0x200B0400, 0x200C1700, 0x600000AA, 0x20160A00,
        0x20160000, 0x301D1F08, 0x311D1600, 0x200A1D00, 0x350B0003,
        *(0x30001F00 + (r << 16) + 8 * i for i, r in enumerate(saves, 2)),
        0x201F1F60, 0x48000100,
    ]


class CodeRouteRecordTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeRouteRecordHistory")

    def test_certified_sequence(self):
        image = _image(_metadata(), _literals(), _body())
        check_bundle(PRELUDE + f"def sample : CodeImage.File := {image}\n" + """
theorem ok : Checked sample := checked (by decide +kernel)
def s : Store := fun c => if c = head then 41 else 999
def a : Input := ⟨3,1,100,95,90,1234⟩
def b : Input := ⟨4,0,17,23,0,1235⟩

example : observe sample s [a,b] = some [receipt s a,receipt (commit s a) b] := by
  rw [observe,ok.replay]; rfl
example : (observe sample s [a,b]).map (List.map events) =
    some [[(0,[42,100,95,90,1])],[(0,[43,17,23,0,0])]] := by
  rw [observe,ok.replay]; rfl
example : (replay sample s [a,b]).map (fun z => row z.1 42) = some a :=
  ok.retained s [] [b] a
example : (replay sample s [a,b]).map (fun z => row z.1 43) = some b :=
  ok.retained s [a] [] b
example : writes (receipt (commit s a) b) (atID 26 43) = some 0 := by decide +kernel
example : commit (commit s a) b (atID 27 41) = 999 := by decide +kernel
def alternate : Input := { a with trader := 8, height := 9000 }
example : observe sample s [a] ≠ observe sample s [alternate] := by
  rw [Ne,ok.disclosure ok]; decide +kernel
example : (observe sample s [a]).map (List.map events) =
    (observe sample s [alternate]).map (List.map events) := by
  rw [ok.payloads ok]; decide +kernel
""", ROOT / "formal")

    def test_bad_instructions_and_changed_receipts(self):
        # Keep this test independent of the literal parser by loading raw one via ADDI.
        original = _body()
        original[1433 - START] = 0x200B0001
        cases = [("baseline", {}, "= some expected")]
        malformed = {
            "frameSize": (1269, 0x201F1FA8), "pastArgs": (1284, 0x30071B28),
            "badUnpack": (1290, 0x30150A00), "notOne": (1292, 0x340B0006),
            "mode": (1295, 0x200E0001), "packCount": (1301, 0x200C0002),
            "uninitialized": (1317, 0x200B1F58), "writeOutside": (1315, 0x311F1860),
            "missingHeight": (1391, 0x200A0000), "shortBuffer": (1414, 0x20050020),
            "overwrite": (1422, 0x31041718), "pastEnd": (1422, 0x31041728),
            "eventCount": (1423, 0x20170004), "extraTransfer": (1428, 0x6000002C),
            "returnDisclosure": (1429, 0x20160700), "wrongSave": (1434, 0x30041F18),
            "stackDamage": (1442, 0x201F1F58), "noReturn": (1443, 0x49000000),
        }
        changed = {
            "wrongHead": (1285, 0x340A0015), "wrongKey": (1323, 0x311F1750),
            "wrongKeyType": (1307, 0x340A0018), "traderType": (1316, 0x340A0005),
            "wrongAmount": (1349, 0x311F0850), "duplicateMap": (1363, 0x340A0017),
            "wrongMinimum": (1383, 0x311F0950), "wrongSlot": (1405, 0x311F0650),
            "eventOrder": (1419, 0x31040808),
            "eventOrdinal": (1413, 0x20180001),
        }
        cases.append(("eventLeaksTrader", {1413: 0x30181B00, 1422: 0x31041820, 1424: 0x200A0000}, "changed"))
        cases += [(k, {pc: word}, "= none") for k, (pc, word) in malformed.items()]
        cases += [(k, {pc: word}, "changed") for k, (pc, word) in changed.items()]
        lines = []
        for name, changes, result in cases:
            stream = list(original)
            for pc, word in changes.items():
                self.assertNotEqual(stream[pc - START], word)
                stream[pc - START] = word
            raw = sum(w << (32 * j) for j, w in enumerate(stream))
            size = 4 * (START + len(stream))
            lines.append(f'def {name} : CodeImage.File := ⟨"sample",{size},{raw:#x} <<< {32 * START},0⟩')
            claim = (f"extract {name} ≠ none ∧ extract {name} ≠ some expected" if result == "changed"
                     else f"extract {name} {result}")
            lines.append(f"example : {claim} := by decide +kernel")
        check_bundle(PRELUDE + "\n".join(lines), ROOT / "formal")

    def test_descriptor_and_callable_boundaries(self):
        lines = []
        for i, event in enumerate((_event().replace(b"amount_in", b"record_id"),
                                   _event((0, 2, 2, 2, 2)), _event() + b"\0")):
            lines.append(f"def e{i} : CodeImage.File := {_image(_metadata(event))}")
            lines.append(f"example : declared e{i} = false := by decide +kernel")
        for i, calls in enumerate((_vector(_call(), _call()), _vector(_call(frame=88)),
                                   _vector(_call(pc=START + 1)), _vector(_call(args=(0, 7, 2, 2, 2))),
                                   _vector(_call())[:-1], _vector(_call()) + b"\0")):
            lines.append(f"def c{i} : CodeImage.File := {_image(_metadata(calls=calls))}")
            lines.append(f"example : recordABI c{i} = false := by decide +kernel")
        check_bundle(PRELUDE + "\n".join(lines), ROOT / "formal")

    def test_rebound_literals(self):
        # Well-framed replacement values with freshly generated CRCs and digests.
        items = _literals()
        items[5], items[24] = items[24], items[5]
        items[21] = _pointer(_frame(NAME, _fields(b"SwapHistoryAmountIn")), 3)
        items[9] = _pointer(_frame(INTEGER, pack("<IB", 1, 2), 0), 17)
        lines = [f"def wrong : CodeImage.File := {_image(_metadata(), items)}",
                 "example : CodeQuoteLiterals.numeric wrong 9 ⟨.integer,2,0⟩ := by decide +kernel",
                 "example : ¬CodeQuoteLiterals.numeric wrong 9 ⟨.integer,1,0⟩ := by decide +kernel",
                 'example : ¬typed wrong ⟨19,"SwapHistoryHead",none,5,.integer⟩ := by decide +kernel',
                 'example : ¬CodeData.mapName wrong 21 "SwapHistoryTrader" := by decide +kernel']
        check_bundle(PRELUDE + "\n".join(lines), ROOT / "formal")
