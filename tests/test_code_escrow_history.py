# SPDX-License-Identifier: Apache-2.0
"""Mixed successful and rejected attempts at one conditional escrow."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeEscrowHistory
open SoraSwap CodeEscrowHistory
open EscrowExecution (Call Context Covered Separate reserved)
open EscrowExecution.Projection (initial execute)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def cfg : Escrow.Config 4 := ⟨1,1,fun _ => 1,by simp⟩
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
def delivered (id : Nat) (code : Int) : Context 4 :=
  {actor 3 with eventId := some id, eventCode := some code}
def denied : Context 4 := {actor 0 with auth := fun _ _ => false}
def first : Call 4 := .openEscrow 2 10 13 9 40
def refused : List (Attempt 4) :=
  [⟨denied,0,first⟩,⟨{actor 0 with assetOps := false},0,first⟩,⟨actor 0 10,0,first⟩,
   ⟨actor 1,0,.openEscrow 2 10 1 0 40⟩,⟨actor 0,0,.openEscrow 2 10 101 0 40⟩,
   ⟨actor 0,0,.openEscrow 2 10 1 0 (-1)⟩,⟨actor 0,0,.openIntent 10 11 3 1 0 9 0⟩]
def opens : List (Attempt 4) :=
  [⟨actor 0,0,first⟩,⟨actor 0,1,.openEscrow 2 10 14 9 41⟩,
   ⟨actor 2,2,.openEscrow 3 11 5 11 42⟩,⟨actor 0,3,.openEscrow 3 10 7 9 43⟩,
   ⟨actor 2,4,.openEscrow 0 11 3 0 44⟩]
-- Admission for the trigger sees the custody balance *after* the direct exit.
def release : Attempt 4 :=
  ⟨{delivered 1 41 with auth := fun l _ => l.balance 10 1 == 26},1,.trigger⟩
def exits : List (Attempt 4) :=
  [release,⟨actor 0,0,.accept 40⟩,⟨actor 2,0,.accept 41⟩,⟨actor 2,0,.accept 40⟩,
   ⟨actor 3,1,.trigger⟩,⟨delivered 0 41,1,.trigger⟩,⟨delivered 1 40,1,.trigger⟩,
   release,⟨actor 2,1,.accept 41⟩,⟨actor 0,1,.cancel⟩,⟨actor 0,1,first⟩,
   ⟨actor 0,2,.cancel⟩,⟨actor 2,2,.cancel⟩,⟨actor 0,3,.refund⟩,
   ⟨actor 3 10,3,.accept 43⟩,⟨actor 2 10,3,.refund⟩,⟨actor 0 120,4,.refund⟩,
   ⟨actor 0,4,.fill 1⟩]
def attempts := refused ++ opens ++ exits
def finish := (run cfg start attempts).1
def bits := (run cfg start attempts).2
def kept := accepted attempts bits
def ops := packets cfg finish kept
"""


class EscrowHistoryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEscrowHistory")

    def test_every_attempt_has_a_bit_and_failures_roll_back(self):
        check_bundle(MODEL + """
example : run cfg start refused = (start,[false,false,false,false,false,false,false]) := rfl
example : bits.length = attempts.length := CodeEscrowHistory.length cfg start attempts
example : run cfg start kept = (finish,List.replicate kept.length true) :=
  omitRejected cfg start attempts
example : bits = [false,false,false,false,false,false,false,true,true,true,true,true,
    false,false,false,true,false,false,false,true,false,false,false,false,true,false,
    false,true,false,false] := rfl
example : run cfg start (refused ++ attempts) = (finish,(run cfg start refused).2 ++ bits) := by
  rw [cut]
  rfl
""", ROOT / "formal")

    def test_direct_and_event_exits_compete_for_one_id(self):
        check_bundle(MODEL + """
example : (kept.map key).Nodup := unique cfg start attempts
example : kept.map key = [(0,false),(1,false),(2,false),(3,false),(4,false),
    (0,true),(1,true),(2,true),(3,true)] := rfl
example (ctx : Context 4) (call : Call 4) : execute .escrow cfg ctx finish 1 call = none := by
  have hit : release ∈ accepted attempts (run cfg start attempts).2 := by
    change release ∈ opens ++ [⟨actor 2,0,.accept 40⟩,release,
      ⟨actor 2,2,.cancel⟩,⟨actor 2 10,3,.refund⟩]
    apply List.mem_append_right
    simp
  exact CodeEscrowHistory.final hit trivial ctx call
example : (finish.book 1).map Escrow.Row.result =
    some (some ⟨3,9,.accepted 41 true⟩) := rfl
example : (finish.book 0).map Escrow.Row.result =
    some (some ⟨2,9,.accepted 40 false⟩) := rfl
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
def ids := [4,0,1,2,3,120]
example (coin : Nat) : finish.ledger.balance coin 1 + reserved start coin ids =
    start.ledger.balance coin 1 + reserved finish coin ids := by
  apply surplus localBook cfg attempts coin ids (by decide +kernel)
  simp [attempts,refused,opens,exits,release,ids]
example : reserved finish 11 ids = 3 ∧ reserved finish 10 ids = 0 ∧
    finish.ledger.balance 10 1 = 5 ∧ finish.ledger.balance 11 1 = 3 := by decide +kernel
""", ROOT / "formal")

    def test_accepted_terms_and_final_book_reproduce_gross_wallet_effects(self):
        check_bundle(MODEL + """
open Accounting (sumFor)
example : replay cfg finish till kept = some finish.ledger := replayExact cfg start attempts
example : ops.length = 9 ∧ funded 10 0 kept = 34 ∧ funded 11 2 kept = 8 ∧
    sumFor 10 (Ledger.credit 0) ops = 7 ∧ sumFor 10 (Ledger.credit 2) ops = 27 ∧
    sumFor 11 (Ledger.credit 2) ops = 5 ∧ finish.ledger.balance 10 0 = 73 ∧
    finish.ledger.balance 11 2 = 27 := by decide +kernel
example (who : Fin 4) (away : who ≠ cfg.custody) (coin : Nat) :
    finish.ledger.balance coin who + funded coin who kept =
      till.balance coin who + sumFor coin (Ledger.credit who) ops :=
  userBalance cfg start attempts coin who away
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
