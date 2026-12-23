# SPDX-License-Identifier: Apache-2.0
"""Exercise the success-branch guards and computed helper arguments."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeHelperPrivacy
import SoraSwap.CodeHelperScope
open SoraSwap.CodeComputed
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def host (missing : Bool) (status : Nat) : Host :=
  ⟨id,fun schema v n => schema + v + n, Nat.add, if missing then fun _ => 0 else id,
    Nat.add, (· + 7), fun x y z a b => (x + 100 + y + z + a + b, status), (· + 1000)⟩

def run (h : Host) (ws : List Nat) := ws.foldl (step h) (initial id id)
def passed (s : State) := s.valid && !s.tests.contains 0
def asset (s : State) := s.mem (s.reg 20 + 8)
"""


class CodeComputedTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeHelperPrivacy", "SoraSwap.CodeHelperScope")

    def test_margin_present_and_absent(self):
        # r24 holds the market key. The read must succeed and the box
        # must contain the value decoded with literal 34, at offset 8.
        check_bundle(MODEL + """
def path := words .margin
example : passed (run (host false 0) path) = true := by decide +kernel
example : passed (run (host true 0) path) = false := by decide +kernel
example : asset (run (host false 0) path) = 100 := by decide +kernel
example : asset (run (host false 0) (path.set 0 0x311f1748)) = 99 := by decide +kernel
example : asset (run (host false 0) (path.set 14 0x340a0021)) = 99 := by decide +kernel
""", ROOT / "formal")

    def test_scoped_reads(self):
        # Change every unused word and move the table itself. Only the
        # successful margin lookup needs the decoded collateral field.
        check_bundle(MODEL + """
open SoraSwap SoraSwap.CodeHelperPrivacy
def input (other : Nat) : CodeSelection.Algebra Nat :=
  ⟨fun _ => other,other,0,id,fun _ i =>
    if i = 0 then 24 else if i = 8 then 23 else if i = 16 then 9 else if i = 24 then 8 else other,
    id,Nat.add,other,other⟩
def trial (other asset : Nat) : Trial :=
  ⟨input other,id,fun i => if i = 100 then asset else other,⟨id,id,fun _ w => w⟩⟩
def observables (k : Kind) (missing : Bool) (other asset : Nat) :=
  projection k (host missing 0) (trial other asset)
example : observables .margin false 7 501 = observables .margin false 8 501 := by decide +kernel
example : observables .margin false 7 501 ≠ observables .margin false 7 502 := by decide +kernel
example : observables .margin true 7 501 = observables .margin true 8 502 := by decide +kernel
example : observables .perps false 7 501 = observables .perps false 8 502 := by decide +kernel
example : predict (host false 0) (table (input 77)) (some 501) .margin =
    some [23,9,501,8,0] := by decide +kernel
example : predict (host false 0) (table (input 77)) none .perps =
    some [24,23,9,116,0] := by decide +kernel
example : predict (host false 1) (table (input 77)) none .perps = none := by decide +kernel
-- The saved key would overwrite the collateral read in this aliasing model.
example : market (host false 0) (trial 7 501).mem 28 24 = 24 := by decide +kernel
example : ¬ separate .margin (host false 0) (input 7) (fun _ => 28) := by
  intro hit
  exact hit rfl (by decide +kernel) rfl
def cover : CodeCatalog.Card :=
  ⟨"cover.policy_manager","move_asset",0,2055,.transfer,12,
    [("source",.reg 24),("destination",.reg 23),("CoverSettlementAsset",.state 46 47),("amount",.reg 9)]⟩
def closing (other asset : Nat) : CodeSelection.Algebra Nat :=
  { input other with load := fun p i => if p = 93 ∧ i = 8 then asset else other }
example : CodeHelperScope.plain cover = true := by decide +kernel
example : CodeHelperScope.plain (card .margin) = false := by decide +kernel
example : CodeHelperScope.fields cover (input 7) (closing 999 501) =
    [24,23,501,9,0] := by decide +kernel
example : CodeHelperScope.fields cover (input 8) (closing 0 502) =
    [24,23,502,9,0] := by decide +kernel
""", ROOT / "formal")

    def test_quantity_status_and_box(self):
        # With r8 = 8 the published word is 15 and the converter sees
        # (15,0,0,0,1). Changing the mode or box contents affects r7.
        check_bundle(MODEL + """
def path := words .perps
example : passed (run (host false 0) path) = true := by decide +kernel
example : passed (run (host false 1) path) = false := by decide +kernel
example : (run (host false 0) path).reg 7 = 116 := by decide +kernel
example : (run (host false 0) (path.set 5 0x200e0000)).reg 7 = 115 := by decide +kernel
example : (run (host false 0) (path.set 18 0x31160808)).reg 7 = 0 := by decide +kernel
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
