# SPDX-License-Identifier: Apache-2.0
"""Mixed successful and rejected attempts for referral binds, accruals and claims."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeReferralScale
open SoraSwap CodeReferralHistory
open ReferralExecution (Config Call Registry valid Sound initial Ranked)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

def cfg : Config 4 := ⟨10,1,300,6500,3500,100⟩
theorem config : valid cfg := by unfold valid; decide +kernel

def till : Ledger.State 4 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 1600 else 0,
   fun a i => if a ≠ 10 then 0 else if i = 0 then 1500 else if i = 1 then 100 else 0⟩
def start := initial till 3
theorem backed : Ledger.Backed till := by
  intro a
  by_cases h : a = 10
  · subst a; decide +kernel
  · simp [till,h]; rfl
theorem safe : Sound cfg 100 start := ReferralExecution.started 3 backed

def bind (who : Fin 4) (id : Fin 3) (parent : Option (Fin 3)) : Attempt 4 3 :=
  ⟨who,id,.bind parent,true,false,fun _ _ => false⟩
def child := bind 3 0 (some 1)
def parent := bind 2 1 none
def pay (who : Fin 4) (id : Fin 3) (i : Call 3) : Attempt 4 3 :=
  ⟨who,id,i,false,true,fun _ _ => true⟩
def fund (amount : Nat) := pay 0 0 (.accrue amount true)
def claim := pay 3 0 .claim
def collect := pay 2 1 .claim
def bad : List (Attempt 4 3) :=
  [child,bind 0 2 (some 2),{parent with entry := false,assetOps := true},fund 500,claim]
def rejected : List (Attempt 4 3) :=
  [bind 0 0 none,bind 3 1 (some 0),fund 0,fund 350,fund 1600,pay 0 0 (.accrue 500 false),
   pay 1 0 (.accrue 100 true),{fund 500 with assetOps := false,entry := true},
   {fund 500 with auth := fun _ _ => false}]
def first := bad ++ [parent,child] ++ rejected ++ [fund 500]
def blocked := [pay 2 0 .claim,collect,{claim with assetOps := false,entry := true},
  {claim with auth := fun _ _ => false}]
def rest := [claim,bind 0 0 none,bind 2 2 none,pay 0 2 (.accrue 300 true),claim,
  pay 2 2 .claim,fund 600,collect]
def attempts := first ++ blocked ++ [claim] ++ rest ++ [claim,claim]
def finish := (run cfg start attempts).1
def bits := (run cfg start attempts).2
def kept := accepted attempts bits
def lines := journal cfg start attempts
"""


class ReferralHistoryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeReferralScale")

    def test_roles_rejections_and_rollback(self):
        check_bundle(MODEL + """
example : run cfg start bad = (start,List.replicate 5 false) := rfl
example : run cfg (run cfg start first).1 blocked =
    ((run cfg start first).1,List.replicate 4 false) := rfl
example : bits.length = attempts.length := CodeReferralHistory.length cfg start attempts
example : bits = List.replicate 5 false ++ [true,true] ++ List.replicate 9 false ++
    [true,false,false,false,false,true,false,false,true,true,false,true,true,true,true,false] := rfl
example : lines.map Line.attempt = kept := traced cfg start attempts
example : run cfg start kept = (finish,List.replicate kept.length true) ∧
    journal cfg start kept = lines := omitRejected cfg start attempts
example : Ranked finish.book := (deployed config backed attempts).2.1
""", ROOT / "formal")

    def test_gross_charges_residual_and_original_custody(self):
        check_bundle(MODEL + """
example : packets cfg lines =
    [⟨10,.transfer 0 1 500⟩,⟨10,.transfer 1 3 300⟩,⟨10,.transfer 0 1 300⟩,
     ⟨10,.transfer 1 2 300⟩,⟨10,.transfer 0 1 600⟩,⟨10,.transfer 1 2 500⟩,
     ⟨10,.transfer 1 3 300⟩] := rfl
example : finish.book 0 = ⟨some 3,some 1,0,600,600,2⟩ := rfl
example : finish.book 1 = ⟨some 2,none,0,500,500,1⟩ := rfl
example : finish.book 2 = ⟨some 2,none,0,300,300,1⟩ := rfl
example : finish.ledger.balance 10 1 = 100 := rfl
example : finish.ledger.balance 10 0 = 100 := rfl
example : finish.ledger.balance 10 2 = 800 := rfl
example : finish.ledger.balance 10 3 = 600 := rfl
example (who : Fin 4) (away : who ≠ 1) :
    finish.ledger.balance 10 who + (lines.map (contribution who)).sum =
      till.balance 10 who + (lines.map (received who)).sum :=
  userBalance cfg start attempts who away
example (xs : List (Attempt 4 3)) (i : Fin 3) :
    let row := (run cfg start xs).1.book i
    let journal := journal cfg start xs
    row.pending + (journal.map (payout i)).sum = (journal.map (reward cfg i)).sum := by
  simpa [start,initial,ReferralExecution.blank] using (memberTotals config safe xs i).2.2.2
""", ROOT / "formal")

    def test_second_claim_requires_new_rewards_and_same_owner(self):
        check_bundle(MODEL + """
def before := (run cfg start first).1
def paid := (execute cfg before claim).getD before
example : (run cfg paid rest).2 = [false,false,true,true,false,true,true,true] := rfl
example : (run cfg paid rest).1.book 0 = ⟨some 3,some 1,300,600,300,1⟩ := rfl
example (xs : List (Attempt 4 3)) (b : Attempt 4 3) (u : Registry 4 3)
    (ok : execute cfg (run cfg paid xs).1 b = some u) (kind : b.call = .claim)
    (who : b.member = 0) :
    b.actor = 3 ∧ 0 < ((journal cfg paid xs).map (reward cfg 0)).sum := by
  obtain ⟨same,pos,eq⟩ := again (a := claim) (t := paid) config (accounting config safe first).1
    rfl rfl xs ok kind who.symm
  refine ⟨same.symm,?_⟩
  rw [← show claim.member = 0 from rfl,← eq]
  exact Nat.add_pos_left pos _
example (xs : List (Attempt 4 3)) :
    (∃ v, execute cfg (run cfg start xs).1 claim = some v) ↔
    ((run cfg start xs).1.book 0).owner = some 3 ∧
    300 ≤ ((run cfg start xs).1.book 0).pending := by
  have cash : Funded cfg start := by intro i h; cases h
  rw [available (accounting config safe xs).1 (funded cash xs) rfl]
  simp [claim,pay,cfg]
  omega
""", ROOT / "formal")

    def test_scale_ticks_and_precision_checks_preserve_history(self):
        check_bundle(MODEL + """
open CodeReferralScale
def scales (_ : Ledger.Asset) := 26
example : unitSize none = 1 := fallback.2
example : unitSize (some 26) = 100 := rfl
example : ReferralExecution.split cfg 600 = (600 / 100 * 6500 / 10000) * 100 :=
  wholeTicks config (by decide)
example : ReferralExecution.split {cfg with direct := 1,parent := 9999} 500 = 0 := rfl
example : ReferralExecution.split {cfg with direct := 10000,parent := 0} 500 = 500 := rfl
example : let q := 600 - ReferralExecution.split cfg 600
    600 * cfg.parent ≤ q * 10000 ∧ q * 10000 < 600 * cfg.parent + 100 * 10000 :=
  (CodeReferralScale.split (q := 600) config (by decide)).2.2.2.2.2.2
theorem scaleSafe : LedgerScale.Safe scales till := by
  refine ⟨backed,fun _ => show 26 ≤ 28 from by decide,?_,?_,?_⟩
  · intro a; simp only [till,LedgerScale.tick,scales]; split <;> decide +kernel
  · intro a i; simp only [till,LedgerScale.tick,scales]
    repeat' split
    all_goals decide +kernel
  · intro a; simp only [till,LedgerScale.tick,scales,LedgerScale.limit]; split <;> decide +kernel
example (xs : List (Attempt 4 3)) :
    run cfg start (xs.map (enforce scales)) = run cfg start xs ∧
    LedgerScale.Safe scales (run cfg start xs).1.ledger ∧
    Fits scales (packets cfg (journal cfg start xs)) :=
  safeRun config rfl scaleSafe safe xs
example (xs : List (Attempt 4 3)) (i : Fin 3) :
    LedgerScale.AtScale 26 ((run cfg start xs).1.book i).pending :=
  (reserves rfl (safeRun config rfl scaleSafe safe xs).2.1 (accounting config safe xs).1).2 i
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
