# SPDX-License-Identifier: Apache-2.0
"""Synthetic C10 earlier-order scans and isolation of unused answers."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle, theorem_audit


class EpochScanIsolationTest(unittest.TestCase):
    def test_first_hit_charges_and_rejection(self):
        build_lean_modules("SoraSwap.CodeEpochScanIsolation")
        proofs = """
import Lean
import SoraSwap.CodeEpochScanIsolation
open SoraSwap CodeEpochScanIsolation
open CodeEpochPrefix (Search Answers Located which scan)
open CodeEpochScan (host spec)
open CodeEpochBlocks (known load)
open CodeEpochCrossing (answers)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

-- At tick 2 the fifth row contributes zero even though capacity
-- was requested. Status 3 still contributes. A second hit follows
-- the target, outside the prefix.
def book : Search :=
  ⟨90,1,8,true,⟨2,2000000,1,20,30,none,none⟩,fun k => match k with
    | 8 => some ⟨1,1,⟨true,50,2000000,2⟩⟩
    | 9 => some ⟨2,1,⟨false,50,2000000,1⟩⟩
    | 10 => some ⟨3,1,⟨true,50,1999999,1⟩⟩
    | 11 => some ⟨4,1,⟨true,30,2000000,3⟩⟩
    | 12 => some ⟨5,1,⟨true,1,2000000,1⟩⟩
    | 13 | 14 => some ⟨90,1,⟨true,10,2000000,1⟩⟩
    | _ => none⟩
def pre : List AuctionSettlement.Slot :=
  [⟨true,50,2000000,2⟩,⟨false,50,2000000,1⟩,⟨true,50,1999999,1⟩,
   ⟨true,30,2000000,3⟩,⟨true,1,2000000,1⟩]
def source (i : Nat) := host (which book i)
def trimmed (i : Nat) : CodeEpochMachine.Host := fun event =>
  if i ≤ 5 ∧ event ∈ (spec (which book i)).log then source i event else none
-- This second amount provider keeps only the two charged deposits.
-- Its comparison answers are supplied separately by trimmed.
def sparse : Search := {book with index := fun k => match k with
  | 11 => some ⟨40,7,⟨true,30,0,2⟩⟩
  | 12 => some ⟨50,7,⟨true,1,0,2⟩⟩
  | _ => none}

theorem firstTarget : Located book 0 pre :=
  CodeEpochPrefix.sound (fuel := 65) rfl

theorem retained {x} (ok : CodeEpochImage.Checked x) :
    let r := report (load x.file) (answers x sparse trimmed)
    report (load x.file) (answers x book source) = r ∧
      offsets r = [0,1,2,3,4,5] ∧ found r = [5] ∧ charges r = [(3,15),(4,0)] ∧
      scan (load x.file) (answers x sparse trimmed) = some 15 := by
  have positive : 0 < book.market.tick := by decide
  have reads : CodeEpochCrossing.Reads book source := fun _ _ _ _ _ => rfl
  have both := alternate (t := sparse) (k := trimmed) ok positive reads rfl (by
    intro i seen event mem _
    have bound : i ≤ 5 := (reached_iff firstTarget).mp seen
    simp [trimmed,mem,bound]) (by
    intro i seen call
    have same : ∀ j : Fin 6, CodeEpochScan.capacity ∈ (spec (which book j.val)).log →
        principal book j.val = principal sparse j.val := by decide +kernel
    exact same ⟨i,Nat.lt_succ_of_le ((reached_iff firstTarget).mp seen)⟩ call)
  obtain ⟨path,hit,asked,value⟩ :=
    firstHit ok (CodeEpochCrossing.faithful ok positive reads) firstTarget
  have paid : (report (load x.file) (answers x book source)).result = some 15 := by
    rw [value]
    decide +kernel
  dsimp only
  rw [← both.1,← both.2,← recorded]
  exact ⟨rfl,path,hit,asked.trans (by decide +kernel),paid⟩

def refuse : Answers :=
  ⟨fun i => host (if i = 0 then .crosses true true else .wrongEpoch),
    fun _ => some 15⟩
theorem lateFailure :
    let r := report known refuse
    offsets r = [0,1] ∧ found r = [] ∧ charges r = [(0,15)] ∧ r.result = none := by
  decide +kernel
"""
        check_bundle(proofs + theorem_audit(("firstTarget", "retained", "lateFailure")),
                     ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
