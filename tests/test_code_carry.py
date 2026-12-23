# SPDX-License-Identifier: Apache-2.0
"""Entry, saved return, alternate path and register checks for transfer helpers."""
from pathlib import Path
from struct import pack
import unittest

from lean_test_support import build_lean_modules
from test_code_header import artifact
from check_asset_access import check_bundle
from check_code_flow import image

ROOT = Path(__file__).resolve().parents[1]
LOADS = (0x201B0A00, 0x30181B00, 0x30171B08, 0x30091B10, 0x30081B18)
ALL = [(24, 0), (23, 1), (9, 2), (8, 3)]
RET = 0x48000100
WORK = 0x20060001
# PC 5 branches to 8 or continues at 6. The side path rejoins at PC 6.
SIDE = (*LOADS, 0x410A0003, WORK, RET, 0x600000E0, 0x4600FFFD)


class CodeCarryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeCarry")

    def setUp(self):
        self.lines = ["import SoraSwap.CodeCarry", "open SoraSwap SoraSwap.CodeImage SoraSwap.CodeCarry",
                      "set_option Elab.async false", "set_option maxRecDepth 8192"]
        self.index = 0

    def add(self, words, stop, *, slots=4, keep=ALL, cold=(), entry=0, expected=True):
        i = self.index
        self.index += 1
        raw = artifact(pack(f"<{len(words)}I", *words), pc=entry * 4)
        self.lines += [image(i, "test.helper", raw).source,
                       f"def x{i} : CodePolicy.Loaded := ⟨raw{i},roots{i},certified{i}⟩"]
        args = f"x{i} 0 {stop} {slots} {keep}"
        self.lines.append(f"theorem test{i} : check {args} {list(cold)} = {str(expected).lower()} "
                          ":= by decide +kernel")
        if expected:
            self.lines.append(f"example : Verified {args} := verified test{i}")

    def test_capture_and_rejoin(self):
        self.add(SIDE, 7, cold=[(8, 9)])
        self.add((*LOADS[:4], WORK, RET), 5, slots=3, keep=ALL[:3])
        # Arbitrary new values at destinations, including r10 at publication.
        self.lines += [
            "def alg : CodeSelection.Algebra Nat := ⟨id,0,0,id,Nat.add,id,Nat.add,0,0⟩",
            "def capturedBank := CodeSelection.run raw0 alg (CodeSelection.initial alg) (front 0 4)",
            "example : capturedBank.map (fun b => [24,23,9,8,10,6].map",
            "  (replay (text raw0) (fun k _ _ _ => 500+k) b [6,9,8,5])) =",
            "    some [10,18,26,34,501,503] := by decide +kernel",
        ]
        check_bundle("\n".join(self.lines), ROOT / "formal")

    def test_entry_and_saved_returns(self):
        self.add(SIDE, 7, expected=False)  # missing the out-of-line predecessor
        self.add((*LOADS, WORK, RET), 6, entry=2, expected=False)
        self.add((*LOADS, WORK, RET, 0x4600FFFC), 6, expected=False)  # jump to load 3
        self.add((*LOADS, 0x46010002, RET, RET), 6, expected=False)  # saves PC 6
        self.add((*LOADS, WORK, RET, 0x4601FFFE, RET), 6, expected=False)  # call to 5
        self.add((*LOADS[:3], 0x30091B18, *LOADS[4:], RET), 5, expected=False)
        self.add((*LOADS, RET), 5, keep=[(24, 1)], expected=False)
        check_bundle("\n".join(self.lines), ROOT / "formal")

    def test_selective_preservation(self):
        # A colder branch can clobber a slot left out of the carry claim.
        for word, keep in [(0x20080001, ALL[:3]), (0x20180001, ALL[1:])]:
            changed = (*SIDE[:8], word, SIDE[9])
            self.add(changed, 7, cold=[(8, 9)], keep=keep)
            self.add(changed, 7, cold=[(8, 9)], expected=False)
        self.add((*LOADS, 0x60000002, RET), 6, expected=False)  # unmodeled host
        check_bundle("\n".join(self.lines), ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
