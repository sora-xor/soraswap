# SPDX-License-Identifier: Apache-2.0
"""Chronological margin calls, self liquidation, zero seizures and exact replay."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeMarginHistory
open SoraSwap CodeMarginHistory
open MarginExecution (Config State Call Sound Account counted outstanding)
open MarginExecution.Projection (initial valid)
open Markets.Margin (S)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def cfg : Config 4 := ⟨2,1,10,10000*S,10000*S,100⟩
def till : Ledger.State 4 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 2400 else 0,
   fun a i => if a ≠ 10 then 0 else if i = 0 then 1500 else if i = 1 then 100 else if i = 2 then 800 else 0⟩
def start : State 4 3 := initial till
theorem config : valid cfg := by unfold valid; decide +kernel
theorem backed : Ledger.Backed till := by
  intro a
  by_cases same : a = 10
  · subst a; decide +kernel
  · simp [till,same]; rfl
theorem safe : Sound cfg start := MarginExecution.started cfg 3 till backed
def act (who : Fin 4) (id : Fin 3) (i : Call) : Attempt 4 3 :=
  ⟨who,id,.account i,fun r => r == role (.account i),true,true,fun _ _ => true⟩
def price (value : Int) : Attempt 4 3 :=
  ⟨2,0,.penalty value,fun r => r == .admin,true,true,fun _ _ => true⟩
def deny (a : Attempt 4 3) := {a with auth := fun _ _ => false}
def missing (a : Attempt 4 3) := {a with found := false}
def other (a : Attempt 4 3) := {a with matchesMarket := false}
def revoke (a : Attempt 4 3) := {a with granted := fun _ => false}
def deposit (q : Nat) := act 0 0 (.deposit q)
def withdraw (q : Nat) := act 0 0 (.withdraw q)
def approve (q : Nat) := act 0 0 (.approve q)
def lock (q : Nat) := act 2 0 (.lock q)
def release (q : Nat) := act 2 0 (.release q)
def liquidate := act 3 0 .liquidate
def firstPart := [deposit 700,approve 901,lock 500,withdraw 300,withdraw 200,
  lock 401,approve 900,release 401,release 501,price (-1),price (1000*10^28),lock 400]
def calls := firstPart ++ [missing liquidate,deny liquidate,liquidate,liquidate]
def before := (run cfg start firstPart).1
def result := run cfg start calls
def finish := result.1
def ops := journal cfg start calls
def transfer (op : Ledger.Op 4) := match op.action with
  | .transfer a b q => (op.asset,a.val,b.val,q)
  | _ => (0,0,0,0)
def row (s : State 4 3) (i : Fin 3) :=
  (s.account i).map fun x => (x.owner.val,x.collateral,x.exposure,x.approval,x.healthBps,x.liquidations)
def currency (s : State 4 3) := ([0,1,2,3] : List (Fin 4)).map (s.ledger.balance 10)
"""


class MarginHistoryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMarginHistory")

    def test_mixed_chronological_journal(self):
        check_bundle(MODEL + """
#guard result.2 == [true,true,true,false,true,true,false,true,false,false,true,true,false,false,true,false]
#guard ops.map transfer == [(10,0,1,700),(10,1,0,200),(10,1,2,500)]
#guard before.penalty == 1000*S
#guard row before 0 == some (0,500,900,901,500*10000*S/900,0)
#guard row finish 0 == some (0,0,0,901,10000*S,1)
#guard currency finish == [1000,100,1300,0]
#guard (journal cfg start (accepted calls result.2)).map transfer == ops.map transfer
example : replay till (batches cfg start calls) = some finish.ledger :=
  (replayExact cfg start calls).1
example (i : Fin 4) :
    finish.ledger.balance 10 i + Accounting.sumFor 10 (Ledger.debit i) ops =
      till.balance 10 i + Accounting.sumFor 10 (Ledger.credit i) ops :=
  wallet cfg start calls 10 i
""", ROOT / "formal")

    def test_selection_role_and_policy_boundaries(self):
        check_bundle(MODEL + """
#guard (run cfg start [act 1 0 (.deposit 300),deny (deposit 700),other (deposit 700),
  other (deposit 100),act 2 0 (.deposit 100),revoke (approve 200),act 2 0 (.approve 200),
  other (approve 200),approve 200,other (lock 100),act 3 0 (.lock 100),lock 100,
  other (release 100),release 100,other (withdraw 200)]).2 ==
    [false,false,true,false,false,false,false,false,true,false,false,true,false,true,true]
#guard (run cfg before [revoke liquidate,missing liquidate,other liquidate]).2 == [false,false,true]
#guard (run cfg start [price (-1),price 0,price (2000*10^28),price (2000*10^28+1),
  {price 1 with actor := 0},revoke (price 0),other (price 125)]).2 ==
    [false,true,true,false,false,false,true]
#guard (run cfg start [missing (deposit 100),missing (withdraw 100)]).2 == [true,true]
#guard (run cfg before [act 3 0 (.withdraw 1),act 0 0 (.approve 0),release 0,lock 0,
  deposit 0,withdraw 0]).2 == List.replicate 6 false
""", ROOT / "formal")

    def test_zero_and_repeated_seizures(self):
        check_bundle(MODEL + """
def zero := [deposit 100,withdraw 100,approve 300,lock 200,deny liquidate,liquidate,
  lock 400,liquidate,lock 100,liquidate]
def y := run cfg start zero
#guard y.2 == [true,true,true,true,true,false,false,false,true,true]
#guard (journal cfg start zero).length == 2
#guard currency y.1 == currency start
#guard row y.1 0 == some (0,0,0,300,10000*S,2)
example (s t : State 4 3) (sound : Sound cfg s)
    (hit : execute cfg s liquidate = some t) (xs : List (Attempt 4 3))
    (precise : ∀ b ∈ xs, Precise cfg b)
    (unlocked : ∀ b ∈ accepted xs (run cfg t xs).2, locks 0 b = false) :
    execute cfg (run cfg t xs).1 liquidate = none :=
  noReplay config sound rfl hit precise unlocked liquidate rfl rfl
""", ROOT / "formal")

    def test_self_controller_returns_free_balance(self):
        check_bundle(MODEL + """
def shared := {cfg with controller := 1}
def paid := [deposit 500,approve 900,act 1 0 (.lock 900),deny liquidate,liquidate]
def y := run shared start paid
#guard y.2 == [true,true,true,false,true]
#guard (journal shared start paid).map transfer == [(10,0,1,500),(10,1,1,500)]
#guard currency y.1 == [1000,600,800,0]
#guard outstanding y.1.account == 0
#guard released shared start paid == 500
#guard free shared y.1 == 600
example (xs : List (Attempt 4 3)) (precise : ∀ b ∈ xs, Precise shared b) :
    let t := (run shared start xs).1
    t.ledger.balance 10 1 = outstanding t.account + 100 + released shared start xs :=
  custody (c := shared) config (MarginExecution.started shared 3 till backed) precise
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
