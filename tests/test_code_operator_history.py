# SPDX-License-Identifier: Apache-2.0
"""Exercise chronological receipts, delay changes, shared custody and role checks."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeOperatorHistory
open SoraSwap CodeOperatorHistory
open OperatorExecution (Context Terms Task State Role Service Solvent owed Sound available forId increase paid)
open OperatorExecution.Projection (initial execute)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def tick (a : Ledger.Asset) := if a = 10 then 100 else 1
theorem positive (a : Ledger.Asset) : 0 < tick a := by unfold tick; split <;> decide

def till : Ledger.State 4 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 2400 else 0,
   fun a i => if a ≠ 10 then 0 else if i = 0 then 1500 else if i = 1 then 100 else if i = 2 then 800 else 0⟩
def start : State 4 3 := initial till
theorem backed : Ledger.Backed till := by
  intro a
  by_cases same : a = 10
  · subst a; decide +kernel
  · simp [till,same]; rfl
theorem safe : Sound tick start := (OperatorExecution.initialized tick 3 backed).1
theorem held : Solvent start := (OperatorExecution.initialized tick 3 backed).2
def who (actor : Fin 4) (height : Nat) (role : Role) : Context 4 :=
  ⟨actor,height,fun r => r == role,fun _ _ => true⟩
def register (id : Fin 3) (owner vault : Fin 4) (minBond : Nat := 300) : Attempt 4 3 :=
  ⟨who 3 0 .admin,.register id ⟨owner,10,vault,10,vault,minBond⟩⟩
def delay (slots : Nat) : Attempt 4 3 := ⟨who 3 0 .admin,.setDelay slots⟩
def act (actor : Fin 4) (id : Fin 3) (height : Nat) (task : Task) : Attempt 4 3 :=
  ⟨who actor height .assetOps,.act id task⟩
def beat (slot : Nat) (health : Int) (height : Nat := 32) : Attempt 4 3 :=
  ⟨who 0 height .entry,.act 0 (.heartbeat slot health)⟩
def deny (a : Attempt 4 3) := {a with ctx := {a.ctx with auth := fun _ _ => false}}
def claim := act 0 0 32 .claim
def withdraw (slot : Nat) := act 0 0 slot .withdraw
def services := [register 0 0 1,register 1 2 1,register 2 1 3]
def paymentsIn := [act 0 0 5 (.bond 700),act 2 1 6 (.bond 400),act 2 0 7 (.accrue 200)]
def firstSet := services ++ paymentsIn
def firstReq := act 0 0 20 (.request 100)
def secondReq := act 0 0 30 (.request 300)
def almost := 5000 * (10 : Int)^28 - 1
def firstPart := firstSet ++ [firstReq,delay 100,secondReq,delay 200,beat 31 almost]
def requests := firstPart ++ [claim,beat 32 (almost+1),deny claim,claim,claim,
  withdraw 129,deny (withdraw 130),withdraw 130,withdraw 200]
def result := run tick start requests
def finish := result.1
def rs := journal tick start requests
def row (s : State 4 3) (i : Fin 3) :=
  ((s.book i).map fun x => (x.funds.bonded,x.funds.pending,x.funds.fees,x.last,x.funds.jailed))
def currency (s : State 4 3) := ([0,1,2,3] : List (Fin 4)).map (s.ledger.balance 10)
"""


class OperatorHistoryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeOperatorHistory")

    def test_mixed_chronological_history_with_failed_collections(self):
        check_bundle(MODEL + """
#guard result.2 == List.replicate 11 true ++ [false,true,false,true,false,false,false,true,false]
example : packets rs = [⟨10,.transfer 0 1 700⟩,⟨10,.transfer 2 1 400⟩,⟨10,.transfer 2 1 200⟩,
  ⟨10,.transfer 1 0 200⟩,⟨10,.transfer 1 0 400⟩] := rfl
#guard currency finish == [1400,800,200,0] && finish.ledger.supply 10 == 2400
#guard row finish 0 == some (300,0,0,32,false)
#guard row finish 1 == some (400,0,0,0,false)
#guard owed finish 10 1 == 700 && free finish 10 1 == 100
#guard (rs.map (forId 0 (paid .pending))).sum == 400
#guard (rs.map (forId 0 (increase .fees))).sum == 200
example : Sound tick finish := (accounting positive safe requests).1
example : replay start.ledger requests rs = some finish.ledger := replayExact ..
example : let kept := accepted requests result.2
    run tick start kept = (finish,List.replicate kept.length true) ∧
    packets (journal tick start kept) = packets rs := omitRejected ..
example : available .fees finish 0 + (rs.map (forId 0 (paid .fees))).sum =
    available .fees start 0 + (rs.map (forId 0 (increase .fees))).sum := rights ..
""", ROOT / "formal")

    def test_last_successful_request_controls_when_all_pending_bonds_release(self):
        check_bundle(MODEL + """
def beginning := (run tick start (firstSet ++ [firstReq,delay 100])).1
def pending := (run tick start firstPart).1
#guard due beginning 0 == 7220 && beginning.delay == some 100
#guard pending.delay == some 200 && due pending 0 == 130
#guard available .pending pending 0 == 400
#guard (run tick pending [act 0 0 33 (.request 1),withdraw 129,withdraw 130]).2 == [false,false,true]
#guard due finish 0 == 130 && available .pending finish 0 == 0
example : due finish 0 = scheduled 0 (due start 0) start.delay requests result.2 :=
  schedule tick start requests 0
example : (run tick start [delay 0,delay 1000001,delay 1,delay 1000000]).2 =
    [false,false,true,true] := rfl
""", ROOT / "formal")

    def test_roles_health_and_exact_boundary(self):
        check_bundle(MODEL + """
def wrong : List (Attempt 4 3) := [⟨who 0 0 .entry,.register 0 ⟨0,10,1,10,1,300⟩⟩,
  register 0 0 1 0,act 0 2 1 (.bond 100),⟨who 0 1 .assetOps,.setDelay 5⟩]
#guard (run tick start wrong).2 == List.replicate 4 false
def active := (run tick start firstSet).1
def rejected := [register 0 3 2,act 2 0 9 (.bond 100),act 3 0 9 .claim,
  act 0 0 11 (.request 1),act 0 0 11 (.request 800),act 0 0 11 (.heartbeat 10 1),
  beat 12 (-1),beat 12 (10000*10^28+1),beat 35 0,beat 0 0,act 1 0 30 (.accrue 1)]
#guard (run tick active rejected).2 == List.replicate 11 false
def grades := [beat 11 almost,claim,beat 11 (almost+1),beat 12 (almost+1),claim,
  beat 13 (10000*10^28),beat 14 0,claim]
#guard (run tick active grades).2 == [true,false,false,true,true,true,true,false]
#guard (run tick active [act 0 0 11 (.request 500),beat 12 (almost+1),claim,
  act 0 0 12 (.bond 100),claim]).2 == [true,false,false,true,true]
""", ROOT / "formal")

    def test_vault_spending_requires_aggregate_free_funds(self):
        check_bundle(MODEL + """
def spill (q : Nat) := act 1 2 40 (.accrue q)
def heldState := (run tick start firstSet).1
def raw := (run tick heldState [spill 200]).1
#guard owed heldState 10 1 == 1300 && heldState.ledger.balance 10 1 == 1400
#guard (run tick heldState [spill 200]).2 == [true]
#guard owed raw 10 1 == 1300 && raw.ledger.balance 10 1 == 1200
example : ¬ Solvent raw := fun h => (by decide +kernel : ¬ owed raw 10 1 ≤ raw.ledger.balance 10 1) (h 10 1)
def mixed := firstSet ++ [spill 200,spill 100,spill 1]
def effective := restrict tick start mixed
#guard (run tick start effective).2 == List.replicate 6 true ++ [false,true,false]
#guard currency (run tick start effective).1 == [800,1300,200,100]
example : Solvent (run tick start effective).1 := (protectedRun positive safe held mixed).1
example : Every tick start effective ↔ funded tick start effective := each positive safe held _
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
