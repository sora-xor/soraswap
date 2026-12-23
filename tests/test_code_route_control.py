# SPDX-License-Identifier: Apache-2.0
"""Synthetic router administration and two-quote selection with both branch outcomes."""
from pathlib import Path
from struct import pack
import unittest

from lean_test_support import build_lean_modules
from test_code_binding import BINDING, BODY, _frame, _pointer
from test_code_basket_fields import _path, _tag
from test_code_header import ABI, _fields, _header, _row
from test_code_route_mirror import _errors, _jump, _table
from test_code_route_record import NAME, _call, _event, _image, _vector
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeRouteControlEval
open SoraSwap SoraSwap.CodeRouteControl
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
"""


def _header_and_slots():
    quantity = b"CS1\0" + pack("<Q", 1) + b"\x05\x02"
    pair = b"CS1\0" + pack("<Q", 2) + b"\x05\x02\x05\x02"
    select = _fields(pack("<Q", 4 * 1860), pack("<I", 32), pair, quantity)
    roles = _vector(_call(1, 48, ()), select, _call(1886, 96, (5, 3)), _call(1984, 80, (0,)))
    entries = _vector(_row(b"select_best_quote", 4 * 1860), _row(b"set_nested_transfer_permission", 4 * 1886),
                      _row(b"set_paused", 4 * 1984))
    body = _fields(_fields(b"DlmmRouter"), b"k", ABI, bytes(8), b"x", b"y", _event(), bytes(8),
                   entries, roles, b"z", _vector(_errors(), b"a", b"b"), bytes(8), bytes(8))
    slots = _table()
    slots.extend([0] * (59 - len(slots)))
    slots[11], slots[12] = _path("RouterGuardian"), _path("RouterPaused")
    slots[17], slots[18] = _tag(6), _path("PoolContract")
    for index, name in ((55, b"name"), (56, b"CanTransferAsset"), (58, b"invalid")):
        slots[index] = _pointer(_frame(NAME, _fields(name)), 3)
    slots[57] = _pointer(_frame(BINDING, BODY))
    return _header(body).split(b"LTLB")[0], slots


def _compare(account):
    # Unpack the account, read the authority and compare the two published TLVs.
    return [0x340A0000 + account, 0x60000050, 0x200B0A00, 0x340A0001, 0x62010036, 0x30170A08,
            0x600000A4, 0x20090A00, 0x200A1700, 0x600000E0, 0x200B0A00, 0x200A0900,
            0x600000E0, 0x6000005F, 0x20160A00]


def _owner_call(site, result):
    return [0x200A0000, 0x350B0036, 0x200C1F00 + result, 0x350D0003,
            0x46010000 + (1 - site) % 65536]


def _permission(op):
    # The pool's returned account and the original JSON argument are distinct.
    return [0x200A0500, 0x200B1800, 0x600000E0, 0x200C0A00, 0x200A0B00,
            0x600000E0, 0x200B0A00, 0x200A0C00, 0x60000000 + op]


def _code():
    code = [0] * 2083
    code[1:43] = [
        0x201F1FD0, 0x311F0C08, 0x311F0910, 0x311F1718, 0x311F1820,
        *_compare(0), 0x2018000A, 0x23091601, 0x40090004, 0x200B1800, 0x340A0002, _jump(26, 37),
        0x20160000, 0x301D1F08, 0x311D1600, 0x200A1D00, 0x350B0003,
        0x30091F10, 0x30171F18, 0x30181F20, 0x201F1F30, 0x48000100,
        0x600000E0, 0x200C0000, 0x200D0000, 0x200E0000, 0x200F0000, 0x60000004,
    ]
    code[1860:1886] = [
        0x201F1FE0, 0x311F0C08, 0x311F1710, 0x311F1818, 0x201B0A00, 0x30181B00, 0x30171B08,
        0x200A1800, 0x200B1700, 0x6201014F, 0x410A0002, _jump(1871, 1877),
        0x301D1F08, 0x311D1800, 0x200A1D00, 0x350B0003, _jump(1876, 1882),
        0x301D1F08, 0x311D1700, 0x200A1D00, 0x350B0003, _jump(1881, 1882),
        0x30171F10, 0x30181F18, 0x201F1F20, 0x48000100,
    ]
    code[1886:1984] = [
        0x201F1FA0, 0x311F0100, 0x311F0C10, 0x311F0518, 0x311F0620, 0x311F0728,
        0x311F0830, 0x311F0938, 0x311F1740, 0x311F1848, 0x201B0A00, 0x30181B00, 0x30171B08,
        *_owner_call(1903, 80),
        0x200A1800, 0x600000E0, 0x201C0A00, 0x340A0037, 0x600000E0, 0x200B0A00, 0x200A1C00,
        0x6000007A, 0x20160A00, 0x30141600, 0x41140002, _jump(1915, 1972),
        0x30141608, 0x20091400, 0x200A0900, 0x600000E0, 0x200B0A00, 0x340A0038,
        0x600000E0, 0x6000005F, 0x20160A00, 0x20080010, 0x23061601, 0x40060004,
        0x200B0800, 0x340A0002, _jump(1930, 37),
        0x340A0012, 0x60000050, 0x200B0A00, 0x340A0011, 0x62010036, 0x30080A08,
        0x20060000, 0x200A0800, 0x340B0039, 0x200C0600, 0x350D0036, 0x200E1F50,
        0x350F0003, 0x600000A9, 0x30051F50, 0x41170002, _jump(1947, 1974),
        *_permission(0x34), 0x20160000, 0x301D1F10, 0x311D1600, 0x200A1D00, 0x350B0003,
        0x30051F18, 0x30061F20, 0x30071F28, 0x30081F30, 0x30091F38, 0x30171F40, 0x30181F48,
        0x30011F00, 0x201F1F60, 0x48000100,
        0x3409003A, _jump(1973, 1918), *_permission(0x35), _jump(1983, 1957),
    ]
    code[1984:2083] = [
        0x201F1FB0, 0x311F0100, 0x311F0C10, 0x311F0818, 0x311F0920, 0x311F1728, 0x311F1830,
        0x201B0A00, 0x30181B00, 0x200A1800, 0x340B0006, 0x6201010A, 0x410A0002, _jump(1997, 2049),
        0x20160001, 0x20151600, 0x2017000D, 0x23081501, 0x40080004, 0x200B1700,
        0x340A0002, _jump(2005, 37), 0x200A1800, 0x340B0009, 0x6201010A, 0x410A0002, _jump(2010, 2077),
        *_compare(0), 0x41160002, _jump(2027, 2054), 0x20160000,
        0x311F1838, 0x340A0005, 0x200B1F38, 0x200C0001, 0x62010035, 0x200B0A00,
        0x340A000C, 0x60000051, 0x20160000, 0x301D1F10, 0x311D1600, 0x200A1D00, 0x350B0003,
        0x30081F18, 0x30091F20, 0x30171F28, 0x30181F30, 0x30011F00, 0x201F1F50, 0x48000100,
        0x200A1800, 0x340B0009, 0x6201010A, 0x20150A00, _jump(2053, 2000),
        *_compare(11), 0x2017000B, 0x23081601, 0x40080004, 0x200B1700, 0x340A0002,
        _jump(2074, 37), 0x20160000, _jump(2076, 2029), *_owner_call(2081, 64), _jump(2082, 2029),
    ]
    assert len(code) == 2083
    return code


def _mutations(shape, expected, changes):
    code = _code()
    # Standalone instruction checks use immediate ADDI for scalar zero and one.
    for pc, w in enumerate(code):
        if w >> 24 == 0x35:
            code[pc] = 0x20000000 + (w & 0xFF0000) + int(w & 0xFFFF == 3)
    raw = sum(w << (32 * pc) for pc, w in enumerate(code))
    lines = [f'def good : CodeImage.File := ⟨"sample",{4 * len(code)},{raw:#x},0⟩',
             f"example : extract good {shape} = some {expected} := by decide +kernel"]
    for pc, w in changes.items():
        if isinstance(w, int):
            w = [w]
        mask = sum((code[pc+j] ^ v) << (32 * j) for j, v in enumerate(w))
        assert mask
        lines.append(f"def alt{pc} := {{good with raw := good.raw ^^^ ({mask} <<< {32 * pc})}}")
        lines.append(f"example : extract alt{pc} {shape} ≠ some {expected} := by decide +kernel")
    check_bundle(MODEL + "\n".join(lines), ROOT / "formal")


class CodeRouteControlTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeRouteControlEval")

    def test_bound_instructions_and_literals(self):
        header, slots = _header_and_slots()
        sample = _image(header, slots, _code(), pc=0)
        check_bundle(MODEL + f"def sample : CodeImage.File := {sample}\n" + """
theorem ok : Verified sample := by
  have h : check sample = true := by decide +kernel
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨roles,fields,first,second,third,fourth⟩ := h
  exact ⟨roles,fields,first,second,third,fourth⟩

-- Keep the opaque permission payload, authority, pool and grantee distinguishable.
def admin : Inputs (Nat × String) :=
  ⟨2,2,3,true,1,(88,"CanTransferAsset"),fun p => if p.1 = 0 then none else some p.2,
    true,19,fun n => if n = 19 then some 42 else none,40,55⟩
def guardian := { admin with actor := 3 }
def denied := { admin with admin := false }
example : run sample admin nested =
    some (.done [.lookup 19,.change true 42 (88,"CanTransferAsset")]) := by rw [ok.authorize]; rfl
example : run sample {admin with enabled := false} nested =
    some (.done [.lookup 19,.change false 42 (88,"CanTransferAsset")]) := by rw [ok.authorize]; rfl
example : run sample guardian nested = some (.abort 10) := by rw [ok.authorize]; rfl
example : run sample denied nested = some .denied := by rw [ok.authorize]; rfl
example : run sample {admin with permission := (0,"CanTransferAsset")} nested =
    some (.abort 16) := by rw [ok.authorize]; rfl
example : run sample {admin with permission := (88,"other")} nested =
    some (.abort 16) := by rw [ok.authorize]; rfl
example : run sample {admin with pool := 99} nested =
    some (.unavailable 99) := by rw [ok.authorize]; rfl
example : run sample admin toggle = some (.done [.pause 1]) := by rw [ok.set]; rfl
example : run sample guardian toggle = some (.done [.pause 1]) := by rw [ok.set]; rfl
example : run sample {admin with pause := 0} toggle = some (.done [.pause 0]) := by rw [ok.set]; rfl
example : run sample {guardian with pause := 0} toggle = some (.abort 10) := by rw [ok.set]; rfl
example : run sample {admin with actor := 4} toggle = some (.abort 11) := by rw [ok.set]; rfl
example : run sample {admin with pause := -1} toggle = some (.abort 13) := by rw [ok.set]; rfl
example : run sample {admin with pause := 2} toggle = some (.abort 13) := by rw [ok.set]; rfl
example : run sample denied toggle = some .denied := by rw [ok.set]; rfl
example : run sample denied best = some (.quantity 55) := by rw [ok.bestQuote]; rfl
example : run sample {denied with direct := 55} best = some (.quantity 55) := by rw [ok.bestQuote]; rfl
example : run sample {denied with direct := 101} best = some (.quantity 101) := by rw [ok.bestQuote]; rfl
""", ROOT / "formal")

    def test_owner_and_quote_choices(self):
        _mutations("owner", "assertOwner", {
            6: 0x340A000B, 9: 0x340A0005, 12: 0x60000050, 21: 0x2018000B,
            23: 0x41090004, 26: _jump(26, 27), 42: 0x60000051,
        })
        _mutations("best", "select", {
            1867: [0x200A1700, 0x200B1800], 1869: 0x6201014E,
            1870: 0x400A0002, 1873: 0x311D1700, 1878: 0x311D1800,
        })

    def test_permission_arguments_on_both_branches(self):
        swapped = [0x200A1800, 0x200B0500]
        _mutations("nested", "permission", {
            1903: _jump(1903, 1904), 1907: 0x340A0038, 1914: 0x40140002,
            1921: 0x340A003A, 1927: 0x41060004, 1931: 0x340A0000,
            1939: 0x340B0034, 1941: 0x200D0001, 1945: 0x30051F48,
            1946: 0x40170002, 1948: swapped, 1949: 0x200B1700, 1956: 0x60000035,
            1972: 0x34090038, 1974: swapped, 1975: 0x200B1700, 1982: 0x60000034,
        })

    def test_pause_validation_and_write(self):
        _mutations("toggle", "pause", {
            1994: 0x340B0009, 2000: 0x2017000B, 2007: 0x340B0006,
            2009: 0x400A0002, 2011: 0x340A000B, 2027: _jump(2027, 2029),
            2029: 0x311F1738, 2030: 0x340A0001, 2031: 0x200B1F30,
            2032: 0x200C0002, 2035: 0x340A000B, 2036: 0x60000034,
            2054: 0x340A0000, 2071: 0x41080004, 2081: _jump(2081, 2082),
        })
