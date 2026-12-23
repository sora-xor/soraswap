# SPDX-License-Identifier: Apache-2.0
"""Check sale argument provenance, private calls and registration before mint."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeSaleIssue
open SoraSwap SoraSwap.CodeSaleWords SoraSwap.CodeSaleFlow
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def one (pc w : Nat) : CodeFlow.Text := ⟨6633,w <<< (pc * 32)⟩
def passes (pc w : Nat) := row (one pc w) pc
"""


def jump(pc, dest, link=False):
    return (0x46010000 if link else 0x46000000) + ((dest - pc) & 0xffff)


class CodeSaleTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeSaleIssue")

    def test_table_and_control(self):
        rows = [
            (4462, 0x201B0A00, True), (4462, 0x201B0B00, False),
            (4464, 0x30171B08, True), (4464, 0x30171B10, False),
            (4465, 0x30091B10, True), (4465, 0x30091B08, False),
            (4468, 0x30061B28, True), (4468, 0x30061B20, False),
            (4487, jump(4487, 1241, True), True), (4487, jump(4487, 1246, True), False),
            (4531, jump(4531, 5934, True), True), (4531, jump(4531, 5934), False),
            (4541, 0x6201014F, True), (4541, 0x20060001, False),
            (4562, 0x60000020, True), (4557, jump(4557, 4563), False),
            (4727, jump(4727, 4495), True), (4727, 0x20090001, False),
            (4690, jump(4690, 4549), False), (4690, jump(4690, 4563, True), False),
        ]
        self.check_rows(rows)

    def test_leaf_saves_and_returns(self):
        # The first private call preserves supply without a spill. All
        # three registers are saved and reloaded by the second call.
        rows = [
            (1243, 0x311F0910, True), (1243, 0x311F1710, False),
            (1244, 0x311F1718, True), (1244, 0x311F1710, False),
            (1253, 0x20170A00, True), (1253, 0x20060A00, False),
            (1272, 0x30091F10, True), (1272, 0x30091F18, False),
            (1273, 0x30171F18, True), (1276, 0x48000100, True),
            (5940, 0x311F0640, True), (5943, 0x311F0958, True), (5944, 0x311F1760, True),
            (6107, 0x311F0470, True), (6107, 0x311F0440, False),
            (6107, 0x311F0459, False), (6107, 0x201F1F08, False),
            (6107, 0x48000100, False), (6107, jump(6107, 1241, True), False),
            (6603, 0x30061F40, True), (6606, 0x30091F58, True),
            (6607, 0x30171F60, True), (6607, 0x30171B60, False),
            (6611, 0x48000100, True), (6632, jump(6632, 6075), True),
        ]
        self.check_rows(rows)

    def check_rows(self, rows):
        lines = [MODEL]
        for pc, word, expected in rows:
            lines.append(f"example : passes {pc} {word:#x} = {str(expected).lower()} := by decide +kernel")
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_selected_receipt_fields(self):
        check_bundle(MODEL + """
open SoraSwap.CodeSaleIssue
def sample (secret supply factory : Nat) : Run Nat Nat :=
  let a : CodeSelection.Algebra Nat :=
    ⟨fun _ => secret,secret,0,id,fun _ off => if off = 8 then 78 else
        if off = 16 then 102 else if off = 40 then supply else secret,
      id,Nat.add,secret,secret⟩
  ⟨a,{a with load := fun _ _ => factory},fun _ => secret,fun _ _ _ _ => secret,
   ⟨id,id,fun _ x => x⟩,⟨id,id,fun _ x => x⟩,id⟩
example : projected (sample 50 800 73) = ([102,99,29,1,78],[73,102,800]) := by decide +kernel
example : projected (sample 50 800 73) = projected (sample 51 800 73) := by decide +kernel
example : projected (sample 50 800 73) ≠ projected (sample 50 801 73) := by decide +kernel
example : projected (sample 50 800 73) ≠ projected (sample 50 800 72) := by decide +kernel
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
