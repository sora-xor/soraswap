# SPDX-License-Identifier: Apache-2.0
"""Mixed successful and rejected attempts at one intent router."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeIntentScale
open SoraSwap CodeIntentHistory
open EscrowExecution (Call Context Covered Separate reserved)
open EscrowExecution.Projection (initial execute)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def cfg : Escrow.Config 4 := ⟨1,3,fun _ => 2,by simp⟩
def till : Ledger.State 4 :=
  ⟨fun _ => .unlimited,
   fun a => if a = 10 then 105 else if a = 11 then 30 else 0,
   fun a i => if a = 10 then (if i = 0 then 100 else if i = 1 then 5 else 0)
     else if a = 11 ∧ i = 2 then 30 else 0⟩
def start := initial till
theorem localBook : Local start := by simp [Local,start,initial]
theorem safe : Escrow.Sound cfg start := by
  refine ⟨?_,by simp [start,initial]⟩
  intro a
  by_cases x : a = 10 <;> by_cases y : a = 11 <;>
    simp [start,initial,till,x,y] <;> decide +kernel
def actor (who : Fin 4) (slot : Nat := 9) : Context 4 :=
  ⟨who,slot,true,none,none,fun _ _ => true⟩
def first : Call 4 := .openIntent 10 11 26 6 3333 9 77
def refused : List (Attempt 4) :=
  [⟨{actor 0 with auth := fun _ _ => false},0,first⟩,
   ⟨{actor 0 with assetOps := false},0,first⟩,⟨actor 0 10,0,first⟩,
   ⟨actor 1,0,.openIntent 10 11 2 1 0 9 0⟩,⟨actor 0,0,.openIntent 10 11 102 1 0 9 0⟩,
   ⟨actor 0,0,.openIntent 10 11 3 1 0 9 0⟩,⟨actor 0,0,.openIntent 10 11 2 1 0 9 (-1)⟩,
   ⟨actor 0,0,.openIntent 10 10 2 1 0 9 0⟩,⟨actor 0,0,.openIntent 10 11 2 1 10001 9 0⟩,
   ⟨actor 0,0,.openIntent 10 11 2 1 (-1) 9 0⟩,⟨actor 0,0,.openEscrow 2 10 2 9 40⟩]
def opens : List (Attempt 4) :=
  [⟨actor 0,0,first⟩,⟨actor 0,1,.openIntent 10 11 16 8 1250 9 78⟩,
   ⟨actor 2,2,.openIntent 11 10 10 2 0 9 0⟩,⟨actor 0,3,.openIntent 10 11 10 2 10000 9 0⟩,
   ⟨actor 2,4,.openIntent 11 10 4 2 0 9 0⟩,⟨actor 0,5,.openIntent 10 11 10 2 0 9 0⟩]
-- The second and third legs see earlier legs' intermediate balances.
def noNet : Attempt 4 := ⟨{actor 2 with auth := fun l _ => l.balance 11 0 == 0},0,.fill 6⟩
def noFee : Attempt 4 := ⟨{actor 2 with auth := fun l _ => l.balance 10 1 == 67},0,.fill 6⟩
def release : Attempt 4 := ⟨actor 2,0,.fill 6⟩
def exits : List (Attempt 4) :=
  [noNet,noFee,⟨actor 2,0,.fill 4⟩,⟨actor 2,0,.fill 7⟩,⟨actor 2 10,0,.fill 6⟩,
   ⟨actor 1,0,.fill 6⟩,⟨actor 2,0,.cancel⟩,release,release,⟨actor 0,0,.cancel⟩,⟨actor 0,0,first⟩,
   ⟨actor 0,1,.fill 8⟩,⟨actor 2 10,2,.cancel⟩,⟨actor 0,2,.fill 2⟩,
   ⟨actor 2,3,.fill 2⟩,⟨actor 2 10,4,.refund⟩,⟨actor 0,5,.fill 2⟩]
def attempts := refused ++ opens ++ exits
def finish := (run cfg start attempts).1
def bits := (run cfg start attempts).2
def kept := accepted attempts bits
def ops := packets cfg finish kept
"""


class IntentHistoryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeIntentScale")

    def test_every_attempt_has_a_bit_and_failures_roll_back(self):
        check_bundle(MODEL + """
example : run cfg start refused = (start,List.replicate 11 false) := rfl
example : run cfg (run cfg start opens).1 [noNet,noFee] =
    ((run cfg start opens).1,[false,false]) := rfl
example : bits.length = attempts.length := CodeIntentHistory.length cfg start attempts
example : run cfg start kept = (finish,List.replicate kept.length true) :=
  omitRejected cfg start attempts
example : bits = List.replicate 11 false ++ List.replicate 6 true ++
    [false,false,false,false,false,false,false,true,false,false,false,
      true,true,false,true,false,true] := rfl
example : run cfg start (refused ++ attempts) = (finish,(run cfg start refused).2 ++ bits) := by
  rw [cut]
  rfl
""", ROOT / "formal")

    def test_fill_and_cancel_compete_for_one_id(self):
        check_bundle(MODEL + """
example : (kept.map key).Nodup := unique cfg start attempts
example : kept.map key = [(0,false),(1,false),(2,false),(3,false),(4,false),(5,false),
    (0,true),(1,true),(2,true),(3,true),(5,true)] := rfl
example (ctx : Context 4) (call : Call 4) : execute .router cfg ctx finish 0 call = none := by
  have hit : release ∈ accepted attempts (run cfg start attempts).2 := by
    change release ∈ opens ++ [release,⟨actor 0,1,.fill 8⟩,
      ⟨actor 2 10,2,.cancel⟩,⟨actor 2,3,.fill 2⟩,⟨actor 0,5,.fill 2⟩]
    apply List.mem_append_right
    simp
  exact CodeIntentHistory.final hit trivial ctx call
example : (finish.book 0).map Escrow.Row.result =
    some (some ⟨2,9,.filled 6 8⟩) := rfl
example : (finish.book 1).map Escrow.Row.result =
    some (some ⟨0,9,.filled 8 2⟩) := rfl
example : (finish.book 2).map Escrow.Row.result =
    some (some ⟨2,10,.cancelled⟩) := rfl
""", ROOT / "formal")

    def test_custody_and_surplus_across_assets(self):
        check_bundle(MODEL + """
example : Local finish := localRun localBook cfg attempts
example : Escrow.Sound cfg finish ∧ finish.ledger.supply = start.ledger.supply ∧
    Covered cfg finish ∧ Separate cfg finish := by
  have covered : Covered cfg start := by
    intro coin ids _
    induction ids <;> simp_all [reserved,start,initial,EscrowExecution.due]
  exact protectedRun safe covered (by simp [Separate,start,initial]) attempts
def ids := [4,0,1,2,3,5,120]
example (coin : Nat) : finish.ledger.balance coin 1 + reserved start coin ids =
    start.ledger.balance coin 1 + reserved finish coin ids := by
  apply surplus safe (by simp [Separate,start,initial]) attempts coin ids (by decide +kernel)
  simp [attempts,refused,opens,exits,release,noNet,noFee,ids]
example : reserved finish 11 ids = 4 ∧ reserved finish 10 ids = 0 ∧
    finish.ledger.balance 10 1 = 5 ∧ finish.ledger.balance 11 1 = 4 := by decide +kernel
""", ROOT / "formal")

    def test_accepted_terms_and_final_book_reproduce_gross_wallet_effects(self):
        check_bundle(MODEL + """
open Accounting (sumFor)
example : replay cfg finish till kept = some finish.ledger := replayExact cfg start attempts
example : ops.length = 15 ∧ funded finish 10 0 kept = 62 ∧ funded finish 11 2 kept = 22 ∧
    funded finish 11 0 kept = 0 ∧ sumFor 10 (Ledger.credit 0) ops = 24 ∧
    sumFor 10 (Ledger.credit 2) ops = 18 ∧ sumFor 10 (Ledger.credit 3) ops = 20 ∧
    sumFor 11 (Ledger.credit 2) ops = 10 ∧ finish.ledger.balance 10 0 = 62 ∧
    finish.ledger.balance 11 2 = 18 := by decide +kernel
example (who : Fin 4) (away : who ≠ cfg.custody) (coin : Nat) :
    finish.ledger.balance coin who + funded finish coin who kept =
      till.balance coin who + sumFor coin (Ledger.credit who) ops :=
  userBalance cfg start attempts coin who away
""", ROOT / "formal")

    def test_ledger_scale_checks_and_floored_bps(self):
        check_bundle(MODEL + """
open CodeIntentScale
def scales (_ : Ledger.Asset) := 28
def market : CodeIntentSelect.Registry := fun _ => some none
def unitCfg := {cfg with tick := LedgerScale.tick scales,positive := fun _ => Nat.pow_pos (by decide)}
example : CodeIntentSelect.Consistent market unitCfg := by intro; exact ⟨rfl,rfl⟩
example : Pricing.down (26 * 3333) 10000 2 = 8 := by decide +kernel
example : Pricing.down (26 * 3333) 10000 2 = (26 / 2 * 3333 / 10000) * 2 :=
  wholeTicks _ _ _ (by decide) (by decide)
example : Pricing.down (26 * 10000) 10000 2 = 26 :=
  ((endpoints 26 10000 2 (by decide) (by decide) (by decide)).2).mpr (.inr rfl)
example : Pricing.down (26 * 1) 10000 2 = 0 :=
  ((endpoints 26 1 2 (by decide) (by decide) (by decide)).1).mpr (by decide)
set_option exponentiation.threshold 512
theorem ledgerSafe : LedgerScale.Safe scales start.ledger := by
  refine ⟨safe.1,fun _ => Nat.le_refl _,?_,?_,?_⟩
  · intro a; exact Nat.one_dvd _
  · intro a i; exact Nat.one_dvd _
  intro a
  simp only [start,initial,till,LedgerScale.limit,LedgerScale.tick,scales]
  split <;> first | decide +kernel | split <;> decide +kernel
example :
    let result := run unitCfg start attempts
    run unitCfg start (attempts.map (enforce scales)) = result ∧
    LedgerScale.Safe scales result.1.ledger ∧
    Fits scales (packets unitCfg result.1 (accepted attempts result.2)) :=
  safeRun rfl ledgerSafe ⟨safe.1,by simp [start,initial]⟩ localBook attempts
""", ROOT / "formal")

    def test_aliases_rounding_and_deadlines(self):
        check_bundle(MODEL + """
def feeSolver := {cfg with fees := 2}
def single : List (Attempt 4) := [⟨actor 0,0,first⟩,release]
def same := run feeSolver start single
example : same.2 = [true,true] := rfl
example : same.1.ledger.balance 10 2 = 26 := rfl
example : packets feeSolver same.1 single =
    [⟨10,.transfer 0 1 26⟩,⟨11,.transfer 2 0 6⟩,⟨10,.transfer 1 2 18⟩,
      ⟨10,.transfer 1 2 8⟩] := rfl
example : (run {cfg with fees := 1} start single).2 = [false,false] := rfl
example : payment cfg finish 1 0 (.fill 8) = [⟨10,.transfer 1 0 14⟩,⟨10,.transfer 1 3 2⟩] := by
  have saved : (finish.book 1).map Escrow.Row.terms = some ⟨0,10,16,9,.intent 11 8 1250 78⟩ := rfl
  simp [payment,saved,EscrowCash.plan,EscrowJournal.leg,Escrow.fee,Pricing.down,cfg]
example : payment cfg finish 3 2 (.fill 2) = [⟨11,.transfer 2 0 2⟩,⟨10,.transfer 1 3 10⟩] := by
  have saved : (finish.book 3).map Escrow.Row.terms = some ⟨0,10,10,9,.intent 11 2 10000 0⟩ := rfl
  simp [payment,saved,EscrowCash.plan,EscrowJournal.leg,Escrow.fee,Pricing.down,cfg]
example : payment cfg finish 5 0 (.fill 2) = [⟨10,.transfer 1 0 10⟩] := by
  have saved : (finish.book 5).map Escrow.Row.terms = some ⟨0,10,10,9,.intent 11 2 0 0⟩ := rfl
  simp [payment,saved,EscrowCash.plan,EscrowJournal.leg,Escrow.fee,Pricing.down,cfg]
def zero : List (Attempt 4) :=
  [⟨actor 0 0,0,.openIntent 10 11 4 2 1 0 0⟩,⟨actor 2 1,0,.fill 2⟩,⟨actor 0 1,0,.cancel⟩]
example : (run cfg start zero).2 = [true,false,true] := rfl
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
