# SPDX-License-Identifier: Apache-2.0
"""Synthetic DLMM router images and executions, independent of deployment files."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_binding import _file
from test_code_basket_fields import _path, _tag
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeRouteLedger
open SoraSwap SoraSwap.CodeRouteMachine
open CodeQuoteIR (initial Word top)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
"""


def _check(lines):
    check_bundle(MODEL + "\n".join(lines), ROOT / "formal")


def _program(pc, words):
    raw = sum(w << (32 * j) for j, w in enumerate(words))
    return f'⟨"test",{4 * (pc + len(words))},{raw:#x} <<< {32 * pc},0⟩'


def _call(pc, dst):
    return 0x46010000 + (dst - pc) % 65536


class RouteMachineTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeRouteLedger")

    def test_wrappers(self):
        lines = []
        for pc, direction in ((1444, 9), (1467, 6)):
            # Save the original result pointer and link, then marshal three words.
            body = [0x201F1FC0, 0x311F0100, 0x311F0C08, 0x30140A00, 0x30150A08,
                    0x34160000 + direction, 0x311F1410, 0x311F1618, 0x311F1520,
                    0x200A1F10, 0x200B0003, 0x200C1F28, 0x200D0001, 0x201E1E00,
                    _call(pc + 14, 1513), 0x30141F28, 0x300A1F08, 0x310A1400,
                    0x200B0001, 0x30011F00, 0x201F1F40, 0x48000100]
            for edit in [None, (5, 0x34160000 + 15 - direction), (5, 0x3416000D),
                         (8, 0x311F1420), (4, 0x30150A10), (10, 0x200B0002),
                         (11, 0x200C1F40), (12, 0x200D0002), (14, _call(pc + 14, 1269)),
                         (15, 0x30141F10), (17, 0x310A1408), (20, 0x201F1F38)]:
                image = list(body)
                if edit:
                    image[edit[0]] = edit[1]
                op = "≠" if edit else "="
                lines.append(f"example : extract {_program(pc, image)} {pc} {op} "
                             f"some (CodeRouteTable.program {pc}) := by decide +kernel")
        _check(lines)

    def test_child_blocks(self):
        slots = [0] * 50
        slots[3], slots[45], slots[47], slots[49] = 1, 2, 4, 128
        lines = [f"def table : CodeImage.File := {_file(*slots)}", """
def image (w n : Nat) : CodeImage.File :=
  ⟨table.owner,table.offset + 4*n,table.raw ||| (w <<< (8 * table.offset)),table.offset⟩
def reg (n : Nat) : Word := .value (.arg n)
def state (sp size full : Nat) :=
  [(31,Word.frame (top-sp)),(10,.immediate size),(6,.immediate full),
   (24,reg 0),(23,reg 1),(9,reg 2),(8,reg 3),(7,reg 4)] |>.foldl
    (fun s p => s.set p.1 p.2) initial
def read (f : CodeImage.File) (sp size full : Nat) :=
  (external f ⟨0,sp,3,1⟩ 0 (state sp size full)).map fun c =>
    (c.pc,c.descriptor,c.receiver,c.args)
"""]
        for size, sp, descriptor in ((16, 144, 50), (16, 144, 52), (32, 112, 46)):
            # Starting at the allocator. Every following word belongs to this block.
            if size == 16:
                words = [0x600000F0, 0x20040A00, 0x31041800, 0x31040908, 0x200A0700,
                         0x340B0000 + descriptor, 0x200C0400, 0x350D002D, 0x351A0031,
                         0x010E1F1A, 0x350F0003, 0x600000A9]
                receiver, args = 4, "[.arg 0,.arg 2]"
            else:
                words = [0x600000F0, 0x20040A00, 0x31041800, 0x31041708, 0x31040910,
                         0x31040618, 0x200A0800, 0x340B002E, 0x200C0400, 0x350D002F,
                         0x200E1F68, 0x350F0003, 0x600000A9]
                receiver, args = 3, "[.arg 0,.arg 1,.arg 2,.num 1]"
            expected = f"some ({len(words)-1},{descriptor},.arg {receiver},{args})"
            for j in range(len(words)):
                raw = sum(w << (32 * k) for k, w in enumerate(words))
                if j:
                    raw ^= 1 << (32 * j)
                source = f"(image {raw:#x} {len(words)})"
                op = "≠" if j else "="
                lines.append(f"example : read {source} {sp} {size} 1 {op} {expected} := by decide +kernel")
                if j == 0:
                    lines.append(f"example : read {source} {sp} 8 1 = none := by decide +kernel")
                    if size == 32:
                        lines.append(f"example : read {source} {sp} 32 0 = none := by decide +kernel")
        _check(lines)

    def test_typed_paths(self):
        slots = [0] * 19
        for name, tag in [(1, 7), (5, 0), (13, 8), (17, 6)]:
            slots[name] = _tag(tag)
        for index, name in [(12, "RouterPaused"), (14, "BaseAsset"), (15, "QuoteAsset"),
                            (16, "RouterContractAccount"), (18, "PoolContract")]:
            slots[index] = _path(name)
        lines = ["open CodeRouteTable", f"def router : CodeImage.File := {_file(*slots)}",
                 "example : fields.all (fun f => decide (typed router f)) = true := by decide +kernel"]
        for slot, value in [(12, _path("RouterOwner")), (14, slots[15]), (16, slots[18]),
                            (1, _tag(8)), (13, _tag(7)), (17, _tag(0))]:
            edited = list(slots)
            edited[slot] = value
            lines.append(f"example : fields.all (fun f => decide (typed {_file(*edited)} f)) "
                         "= false := by decide +kernel")
        _check(lines)

    def test_validation_and_transfer_order(self):
        _check(["""
open CodeRouteEval
def env (pause : Nat) : CodeQuoteEval.Inputs :=
  ⟨fun k => if k = 12 then pause else k+1,fun _ => true,
    fun k => if k = 15 then some 27 else none,fun _ _ => 777⟩
def helper : Call := fun pc dst args =>
  match dst,args with
  | 116,[asset] => some ⟨CodeQuoteEval.scaleOf (env 0) asset,[]⟩
  | 2101,[_,_] => some ⟨0,[]⟩
  | 1269,[_,_,_,_,_] => some ⟨0,[.record pc args]⟩
  | _,_ => none
def answer : Answer := fun pc d receiver args =>
  if (pc,d,receiver,args) = (1597,50,19,[20,8]) then some 11
  else if (pc,d,receiver,args) = (1704,52,19,[20,8]) then some 9 else none
def test (pause q dir : Nat) :=
  execute (env pause) answer helper [q,dir] CodeRouteTable.validate (env pause).scratch
example : test 0 20 1 = some ⟨0,[]⟩ ∧ test 0 19 0 = some ⟨0,[]⟩ ∧
    test 0 19 1 = none ∧ test 0 19 2 = none ∧ test 0 0 0 = none ∧
    test 1 20 1 = none := by decide +kernel
def swap (dir minOut : Nat) :=
  execute (env 0) answer helper [20,dir,minOut] CodeRouteTable.route (env 0).scratch
example : swap 1 8 = some ⟨11,[.move 1577 1 17 15 20,.child 1597 50 19 [20,8] 11,
    .move 1634 17 1 16 11,.record 1645 [1,1,20,11,8]]⟩ := by decide +kernel
example : swap 0 8 = some ⟨9,[.move 1684 1 17 16 20,.child 1704 52 19 [20,8] 9,
    .move 1741 17 1 15 9,.record 1752 [1,0,20,9,8]]⟩ := by decide +kernel
example : swap 1 12 = none ∧ swap 0 12 = none := by decide +kernel
"""])
