# SPDX-License-Identifier: Apache-2.0
"""Cross-market RWA custody, stored terms and finality on synthetic ledgers."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeRwaHistory
open SoraSwap CodeRwaDirectory CodeRwaHistory
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

abbrev D := Directory 4 5 3
def scale := 10 ^ 28
def price := 3 * scale / 2
def grant : Ledger.Admit 4 := fun _ _ => true
def till : Ledger.State 4 :=
  ⟨fun _ => .closed, fun a => if a = 10 then 20 else if a = 20 then 40 else 0,
    fun a i => if a = 10 ∧ i = 0 then 20 else if a = 20 ∧ i = 2 then 40 else 0⟩
def start : D := empty till 1
def first := (issue start 0 2 10 20 2 price 20).getD start
def markets := (issue first 1 3 10 20 2 price 12).getD first
def live := commit grant markets 0 2 6 (.window 4)
def escrow := commit grant live 0 0 7 (.request 2 5 0)
def both := commit grant escrow 1 0 8 (.request 3 3 0)
def reported := commit grant both 0 2 9 (.report (9 * scale) 7 3)
def changed := commit grant reported 0 2 10 (.window 1)
def paid := commit grant changed 1 2 11 (.settle 2)
def returned := commit grant paid 0 0 8000 (.cancel 3)

theorem advance {d f : D} (h : History true d f) (k : Fin 3) (a : Fin 4)
    (slot : Nat) (op : Redemption.Action 5) (away : a ≠ f.custody) :
    History true d (commit grant f k a slot op) := by
  apply h.call
  intro _ w _
  constructor
  · cases op <;> simp [Redemption.Separate,config,away]
  · exact fun _ _ _ => away

theorem started : History true start live := by
  have one : issue start 0 2 10 20 2 price 20 = some first := rfl
  have two : issue first 1 3 10 20 2 price 12 = some markets := rfl
  exact advance (((History.start start).register one).register two) 0 2 6 (.window 4) (by decide +kernel)
theorem during : History true escrow changed := by
  apply advance
  · apply advance
    · apply advance (.start _)
      decide +kernel
    · decide +kernel
  · decide +kernel
"""


class RwaDirectoryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeRwaHistory")

    def test_issuance_reporting_and_global_ids(self):
        check_bundle(MODEL + """
example : issue start 0 2 10 20 2 0 20 = none := rfl
example : issue start 0 2 10 20 2 price 0 = none := rfl
example : issue markets 1 0 12 19 3 price 4 = none := rfl
example : markets.ledger = till := rfl
example : execute grant markets 2 0 7 (.request 1 2 0) = none := rfl
example : execute grant markets 0 3 7 (.window 1) = none := rfl
example : execute grant markets 0 2 7 (.window 1000001) = none := rfl
example : execute grant live 0 0 7 (.request 1 1 0) = none := rfl
example : commit grant escrow 1 0 8 (.request 2 3 0) = escrow := rfl
example : execute grant both 0 2 9 (.report price 4 1) = none := rfl
example : execute grant both 0 2 9 (.report price 6 4) = none := rfl
example : execute grant changed 0 0 10 (.request 4 2 0) = none := rfl
example : changed.rows 2 = some (0,⟨0,5,price,6,11,1⟩) := rfl
example : changed.rows 3 = some (1,⟨0,3,price,4,7208,1⟩) := rfl
example : changed.markets 0 = some ⟨2,10,20,2,9*scale,7,5,3,1⟩ := rfl
example : changed.markets 1 = some ⟨3,10,20,2,price,12,3,1,7200⟩ := rfl
""", ROOT / "formal")

    def test_shared_reserves_and_conditions_on_custody(self):
        check_bundle(MODEL + """
theorem initial_ok : Valid start := by
  apply initial
  intro a
  by_cases share : a = 10
  · simp [till,share]; decide +kernel
  · by_cases nav : a = 20 <;> simp [till,share,nav] <;> decide +kernel
theorem escrow_ok : Valid escrow :=
  (advance started 0 0 7 (.request 2 5 0) (by decide +kernel)).valid initial_ok
example : Valid changed := during.valid escrow_ok
example : Valid returned := by
  have paid_run : History true changed paid :=
    advance (.start _) 1 2 11 (.settle 2) (by decide +kernel)
  exact (advance paid_run 0 0 8000 (.cancel 3) (by decide +kernel)).valid (during.valid escrow_ok)
example : reserved changed 10 = 8 ∧ changed.ledger.balance 10 1 = 8 ∧
    reserved paid 10 = 3 ∧ paid.ledger.balance 10 1 = 3 ∧
    reserved returned 10 = 0 ∧ returned.ledger.balance 10 1 = 0 := by decide +kernel
-- A third market pays NAV in the same asset already reserved by the first two.
def third := (issue both 2 1 20 10 1 scale 40).getD both
def mixed := commit grant third 2 2 9 (.request 4 3 0)
example : ¬Protected mixed 0 1 (.settle 4) := by
  intro safe
  have h := safe ⟨1,20,10,1,scale,40,3,1,7200⟩ rfl
  exact h.2 4 rfl (by decide +kernel) rfl
""", ROOT / "formal")

    def test_recorded_route_deadline_and_atomic_failure(self):
        check_bundle(MODEL + """
example : target changed 1 (.settle 2) = 0 ∧ target paid 0 (.cancel 3) = 1 := by decide +kernel
example : execute grant changed 1 3 11 (.settle 2) = none := rfl
example : execute grant changed 0 2 12 (.settle 2) = none := rfl
example : execute grant changed 1 2 11 (.settle 2) = some paid := rfl
example : paid.ledger.balance 20 0 = 6 ∧ paid.ledger.balance 20 2 = 34 ∧
    paid.ledger.balance 10 2 = 5 ∧ paid.ledger.balance 10 0 = 12 := by decide +kernel
example : paid.markets 0 = some ⟨2,10,20,2,9*scale,2,0,3,1⟩ := rfl
example : execute grant paid 0 2 8000 (.cancel 3) = none := rfl
example : returned.rows 3 = some (1,⟨0,3,price,4,7208,3⟩) := rfl
example : returned.ledger.balance 10 0 = 15 := rfl
def navOnly : Ledger.Admit 4 := fun _ op => op.asset == 20
def mid := Ledger.commit navOnly changed.ledger [⟨20,.transfer 2 0 6⟩]
example : commit navOnly changed 1 2 11 (.settle 2) = changed :=
  (rollback (d := changed) (j := 0) (i := 2) (r := ⟨0,5,price,6,11,1⟩)
    (w := ⟨2,10,20,2,9*scale,7,5,3,1⟩) (mid := mid) (actor := 2) (auth := navOnly)
    rfl rfl rfl rfl 1 11).2
""", ROOT / "formal")

    def test_original_terms_and_finality_for_every_market(self):
        check_bundle(MODEL + """
theorem opened : execute grant live 0 0 7 (.request 2 5 0) = some escrow := rfl
theorem sent : execute grant changed 1 2 11 (.settle 2) = some paid := rfl
theorem cancelled : execute grant paid 0 0 8000 (.cancel 3) = some returned := rfl
example : Ledger.run grant changed.ledger [⟨20,.transfer 2 0 6⟩,⟨10,.transfer 1 2 5⟩] =
    some paid.ledger := by
  obtain ⟨w,hit,_,_,_,_,_,batch⟩ := original opened during sent
  have issued : live.markets 0 = some ⟨2,10,20,2,price,20,0,1,4⟩ := rfl
  cases hit.symm.trans issued
  exact batch
example (a : Fin 4) (k : Fin 3) (auth : Ledger.Admit 4) (slot q : Nat) :
    execute auth returned k a slot (.request 2 q 0) = none ∧
    execute auth returned k a slot (.settle 2) = none ∧
    execute auth returned k a slot (.cancel 2) = none :=
  finality (.inl sent) (advance (.start _) 0 0 8000 (.cancel 3) (by decide +kernel)) auth k a slot q
example (a : Fin 4) (k : Fin 3) (auth : Ledger.Admit 4) :
    execute auth returned k a 9 (.settle 3) = none :=
  (finality (.inr cancelled) (History.start (protect := false) _) auth k a 9 1).2.1
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
