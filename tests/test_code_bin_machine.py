# SPDX-License-Identifier: Apache-2.0
"""Synthetic quote_bin instructions outside the separately checked price loop."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_binding import _file
from test_code_route_machine import _call
from test_code_route_mirror import _jump
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeBinTable
open SoraSwap SoraSwap.CodeBinMachine
open CodeQuoteIR (Word State get top initial)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
"""
SAVED = (2, 3, 4, 5, 6, 7, 8, 9, 23, 24)
ZEROS = [0x200C0000, 0x200D0000, 0x200E0000]


def _fee():
    return [
        0x201F1FD0, 0x311F0C08, 0x311F0810, 0x311F0918, 0x311F1720, 0x311F1828,
        0x201B0A00, 0x30181B00, 0x200A1800, 0x340B0006, 0x6201010F, 0x20160A00,
        0x20170002, 0x23081601, 0x40080004, 0x200B1700, 0x340A0002, _jump(94, 37),
        0x200A1800, 0x340B0007, 0x6201010C, 0x20160A00, 0x20180002, 0x23091601,
        0x40090004, 0x200B1800, 0x340A0002, _jump(104, 37), 0x20160000, 0x301D1F08,
        0x311D1600, 0x200A1D00, 0x350B0003, 0x30081F10, 0x30091F18, 0x30171F20,
        0x30181F28, 0x201F1F30, 0x48000100,
    ]


def _asset(index, temp, dest):
    return [0x340A0000 + index, 0x60000050, 0x200B0A00, 0x340A000D, 0x62010036,
            0x30000A08 + (temp << 16), 0x20000000 + (dest << 16) + (temp << 8)]


def _invoke(pc, target, src):
    return [0x351A0020, 0x011D1F1A, 0x311D0080 + (src << 8), 0x351A0021, 0x010A1F1A,
            0x350B0003, 0x351A0022, 0x010C1F1A, 0x350D0003, _call(pc, target)]


def _zero(pc):
    return [0x301D1F10, 0x341B001D, 0x311D1B00, 0x200A1D00, 0x350B0003, _jump(pc + 5, 1193)]


def _choose(pc, alternate, offset, reg):
    return [0x340B0009, 0x300A1F40, 0x6201010A, 0x410A0002, _jump(pc + 4, alternate),
            0x301B1F00 + offset, 0x20001B00 + (reg << 16)]


def _code():
    code = [0] * 1209
    code[37:43] = [0x600000E0, *ZEROS, 0x200F0000, 0x60000004]
    code[77:116] = _fee()
    # Frame and arguments. The step stays in r6, while the ID is spilled to slot 56.
    args = []
    for i in range(10):
        if i == 5:
            args.append(0x30061B28)
        else:
            args.extend([0x301D1B00 + 8 * i, 0x311F1D18 + 8 * (i if i < 5 else i - 1)])
    code[688:747] = [
        0x351A001E, 0x011F1F1A, 0x311F0100, 0x311F0C10, 0x351A001F, 0x011B1F1A,
        *(0x311B0080 + (r << 8) + 8 * i for i, r in enumerate(SAVED)), 0x201B0A00, *args,
        0x340B001D, 0x300A1F28, 0x6201014E, 0x20160A00, 0x20050003, 0x23021601,
        0x40020004, 0x200B0500, 0x340A0002, _jump(733, 37),
        0x340B0006, 0x300A1F40, 0x6201010A, 0x410A0002, _jump(738, 975),
        0x20160001, 0x20151600, 0x20090005, 0x23021501, 0x40020004,
        0x200B0900, 0x340A0002, _jump(746, 37),
    ]
    for pc, alternate, key, scale, temp, dest in (
        (747, 980, 14, 96, 20, 22), (773, 988, 15, 104, 19, 20)
    ):
        code[pc:pc+26] = [
            0x340B0009, 0x300A1F40, 0x6201010A, 0x410A0002, _jump(pc + 4, alternate),
            *_asset(key, temp, dest), *_invoke(pc + 21, 116, dest),
            0x351A0023, 0x011B1F1A, 0x301D1B80, 0x311F1D00 + scale,
        ]
        code[alternate:alternate+8] = [*_asset(29 - key, temp, dest), _jump(alternate + 7, pc + 12)]
    code[799:815] = [
        0x20020002, 0x200D0200, 0x340B0024, 0x300A1F28, 0x300C1F60, 0x200E0000,
        0x62010147, 0x300B1F28, 0x6201014A, 0x20120A00, 0x20020003, 0x23091201,
        0x40090004, 0x200B0200, 0x340A0002, _jump(814, 37),
    ]
    code[975:980] = [0x340B0009, 0x300A1F40, 0x6201010A, 0x20150A00, _jump(979, 741)]
    # Resume after the price loop, validate fee, compute the multiplier and orient reserves.
    code[1017:1077] = [
        0x301B1F30, *_invoke(1027, 77, 27), 0x301B1F30, 0x200A1B00, 0x600000E0,
        0x200B0000, *ZEROS, 0x62010120, 0x200B0A00, 0x340A0028, *ZEROS, 0x62010123,
        0x340B0028, 0x62010125, 0x20170A00, *_choose(1045, 1080, 24, 9),
        *_choose(1052, 1083, 32, 8), *_choose(1059, 1086, 80, 7), 0x200A0800,
        0x200B0700, 0x6201014D, 0x410A0002, _jump(1070, 1089), *_zero(1071),
    ]
    code[1080:1120] = [
        0x301B1F20, 0x20091B00, _jump(1082, 1052), 0x301B1F18, 0x20081B00, _jump(1085, 1059),
        0x301B1F48, 0x20071B00, _jump(1088, 1066), 0x200A0800, 0x200B0700, *ZEROS,
        0x62010144, 0x20060A00, 0x20080002, 0x200A0600, 0x200D0800, 0x340B0024, 0x300C1F68,
        0x200E0000, 0x62010147, 0x20070A00, 0x340B001D, 0x300A1F58, 0x6201014E,
        0x410A0002, _jump(1108, 1179), 0x200B0900, 0x300A1F58, 0x6201014D,
        0x410A0002, _jump(1113, 1120), *_zero(1114),
    ]
    # Input room, minimum with requested gross, net, multiply or divide, payout cap.
    code[1120:1176] = [
        0x200B0900, 0x300A1F58, *ZEROS, 0x62010144, 0x20080A00, 0x20090002, 0x200A0800,
        0x200D0900, 0x340B0024, 0x300C1F60, 0x200E0000, 0x62010147, 0x20060A00,
        0x200A0600, 0x300B1F28, 0x6201014C, 0x410A0002, _jump(1139, 1176), 0x20160600,
        0x20091600, 0x20080002, 0x200A0900, 0x200B1700, 0x200E0800, 0x340C0024,
        0x340D0008, 0x200F0000, 0x62010150, 0x20060A00, 0x340B0009, 0x300A1F40,
        0x6201010A, 0x410A0002, _jump(1155, 1182), 0x20080002, 0x200A0600, 0x200B1800,
        0x200E0800, 0x340C0024, 0x300D1F68, 0x200F0000, 0x62010150, 0x20080A00,
        0x200A0800, 0x200B0700, 0x6201014C, 0x410A0002, _jump(1169, 1191), 0x20150800,
        0x301D1F10, 0x311D1500, 0x200A1D00, 0x350B0003, _jump(1175, 1193),
    ]
    code[1176:1209] = [
        0x301B1F28, 0x20161B00, _jump(1178, 1141), 0x301B1F28, 0x20091B00, _jump(1181, 1142),
        0x20170002, 0x200A0600, 0x200B1800, 0x200D1700, 0x300C1F68, 0x200E0000, 0x62010147,
        0x20080A00, _jump(1190, 1165), 0x20150700, _jump(1192, 1171), 0x351A001F,
        0x011B1F1A, *(0x30001B80 + (r << 16) + 8 * i for i, r in enumerate(SAVED)),
        0x30011F00, 0x351A002C, 0x011F1F1A, 0x48000100,
    ]
    return code


def _image(code):
    slots = [0] * 45
    slots[3] = 1
    slots[30:36] = [(1 << 64) - 240, 264, 344, 216, 224, 352]
    slots[44] = 240
    raw = sum(w << (32 * pc) for pc, w in enumerate(code))
    return f"""
def table : CodeImage.File := {_file(*slots)}
def sample : CodeImage.File :=
  ⟨table.owner,table.offset + {4 * len(code)},table.raw ||| ({raw:#x} <<< (8 * table.offset)),table.offset⟩
"""


class BinMachineTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBinTable")

    def test_quote_body(self):
        check_bundle(MODEL + _image(_code()) + """
example : CodeBinTable.body sample = true := by decide +kernel
""", ROOT / "formal")

    def test_resume_and_call_guards(self):
        check_bundle(MODEL + """
def frame := top - entry.bytes
def beforePrice : State :=
  ⟨[(31,.frame frame),(6,.value (.arg 5)),(24,.value (.arg 3)),(9,.literal 6)],
   [(frame+56,.value (.arg 4)),(frame+112,.literal 8),(frame+120,.literal 9)],
   [(0,.immediate 7)]⟩
def observed (s : State) := [s.reg 31,s.reg 24,s.reg 6,s.reg 9,get s.stack (frame+56),
  get s.stack (frame+112),get s.stack (frame+120),get s.out 0]
example : (resume beforePrice).map observed = some
    [.frame frame,.value (.result 815 0),.unknown,.unknown,.value (.arg 4),.unknown,.unknown,
     .immediate 7] := by decide +kernel
example : (resume (beforePrice.set 31 (.frame (frame+8)))).isNone := by decide +kernel
example : (resume (beforePrice.set 6 (.value (.arg 4)))).isNone := by decide +kernel
example : (resume {beforePrice with stack := [(frame+56,.value (.arg 5))]}).isNone := by
  decide +kernel
def params : State :=
  ⟨[(31,.frame frame),(10,.frame (frame+216)),(11,.immediate 1),
    (12,.frame (frame+224)),(13,.immediate 1)],[(frame+216,.value (.arg 3))],[]⟩
example : (invoke params 1027 77).map (fun (a,s) => (a,get s.stack (frame+224),s.reg 10)) =
    some (.arg 3,.value (.result 1027 0),.unknown) := by decide +kernel
example : (invoke params 1027 116).isSome := by decide +kernel
example : (invoke params 1027 1209).isNone := by decide +kernel
example : (invoke (params.set 12 (.frame top)) 1027 77).isNone := by decide +kernel
example : (invoke (params.set 11 (.immediate 2)) 1027 77).isNone := by decide +kernel
example : (invoke (params.set 13 (.immediate 2)) 1027 77).isNone := by decide +kernel
""", ROOT / "formal")

    def test_services(self):
        check_bundle(MODEL + """
def result (s : State) (op : Nat) := (service entry .base s op).map (fun t => t.reg 10)
def conversion : State :=
  ⟨[(10,.value (.arg 2)),(11,.value (.result 815 0)),(12,.literal 36),(13,.literal 8),
    (14,.immediate 2),(15,.immediate 0)],[],[]⟩
example : result conversion 0x10150 =
    some (.value (.rounded (.arg 2) (.result 815 0) (.num unit) (.num 28))) := by decide +kernel
example : result (conversion.set 14 (.immediate 1)) 0x10150 = none := by decide +kernel
example : result (conversion.set 15 (.immediate 1)) 0x10150 = none := by decide +kernel
example : result (conversion.set 12 (.literal 40)) 0x10150 = none := by decide +kernel
def division := ((conversion.set 12 (.literal 8)).set 13 (.immediate 2)).set 14 (.immediate 0)
example : result division 0x10147 =
    some (.value (.rounded (.arg 2) (.num unit) (.result 815 0) (.num 28))) := by decide +kernel
example : result (division.set 11 (.literal 36)) 0x10147 =
    some (.value (.floor (.arg 2) (.num 28))) := by decide +kernel
example : result (division.set 13 (.immediate 1)) 0x10147 = none := by decide +kernel
example : result (division.set 14 (.immediate 2)) 0x10147 = none := by decide +kernel
example : result division 0x10120 = none ∧ result division 4 = none ∧
    result division 0x51 = none := by decide +kernel
def direction := (initial.set 10 (.value (.arg 6))).set 11 (.literal 9)
example : result direction 0x1010a = some (.immediate 1) := by decide +kernel
example : result (direction.set 10 (.value (.arg 5))) 0x1010a = none := by decide +kernel
example : result (direction.set 11 (.literal 8)) 0x1010a = none := by decide +kernel
example : (service fee .base direction 0x1010a).isNone := by decide +kernel
example : classify (-1) = .invalid ∧ classify 0 = .quoteSide ∧ classify 1 = .base ∧
    classify 2 = .invalid := by decide +kernel
""", ROOT / "formal")

    def test_mutations(self):
        code = _code()
        lines = [MODEL, _image(code)]
        for pc, word, side in (
            (38, 0x200C0001, "fee"),        # abort reserved word
            (42, 0x60000051, "fee"),        # abort replaced by a write
            (86, 0x340B0007, "fee"),        # signed lower bound
            (96, 0x340B0006, "fee"),        # signed upper bound
            (101, 0x41090004, "fee"),       # inverted comparison
            (105, 0x20160001, "fee"),       # invalid unit result
            (715, 0x30061B20, "base"),      # ID in the step register
            (741, 0x20090003, "invalid"),   # invalid direction error code
            (752, 0x340A000F, "base"),      # wrong input asset
            (980, 0x340A000E, "quoteSide"),
            (1027, _call(1027, 116), "base"),  # skipped fee validation
            (1031, 0x200B0001, "base"),     # conversion reserved word
            (1035, 0x62010122, "quoteSide"),
            (1040, 0x200E0001, "base"),     # fee arithmetic mode
            (1042, 0x340B0024, "base"),     # wrong multiplier denominator
            (1064, 0x301B1F48, "base"),     # wrong reserve floor
            (1086, 0x301B1F50, "quoteSide"),
            (1100, 0x300C1F60, "base"),     # output rounded at input scale
            (1112, 0x400A0002, "base"),     # inverted liquidity cap
            (1131, 0x300C1F68, "base"),     # room rounded at output scale
            (1158, 0x200B1700, "base"),     # fee multiplier in place of price
            (1168, 0x400A0002, "base"),     # inverted payout minimum
            (1186, 0x300C1F60, "quoteSide"),  # wrong scale on division
            (1204, 0x30181BC0, "base"),     # broken callee-save restoration
        ):
            self.assertNotEqual(code[pc], word)
            lines.append(f"def bad{pc} := {{sample with raw := sample.raw ^^^ "
                         f"({word ^ code[pc]} <<< (8 * sample.offset + {32 * pc}))}}")
            clause = ("fee .invalid ≠ some CodeBinTable.guardFee" if side == "fee" else
                      f"entry .{side} ≠ some (CodeBinTable.program .{side})")
            lines.append(f"example : extract bad{pc} {clause} := by decide +kernel")
        check_bundle("\n".join(lines), ROOT / "formal")
