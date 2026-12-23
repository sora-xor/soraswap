# SPDX-License-Identifier: Apache-2.0
"""Treasury, staker and reward funder with a shared asset and initial surplus."""
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

FORMAL = Path(__file__).resolve().parents[1] / "formal"

PROGRAM = """
import SoraSwap.FarmCustody

namespace FarmExample
open SoraSwap SoraSwap.FarmCustody SoraSwap.Staking.Farm
open FarmLedger (Totals move fresh)
open Cohorts (updated)

def venue : Venue 4 := ⟨2,7,7,1,by decide,2⟩
def initial : Ledger.State 4 :=
  ⟨fun _ => .closed,fun a => if a == 7 then 20 else 0,
   fun a x => if a != 7 then 0 else [12,6,2,0][x.val]?.getD 0⟩
def auth : Ledger.Admit 4 := fun _ _ => true
def denied : Ledger.Admit 4 := fun _ _ => false
def send (s : Ledger.State 4) (x y : Fin 4) (q : Nat) :=
  Ledger.commit auth s [⟨7,.transfer x y q⟩]
def funded := send initial 1 2 4
def held := send funded 0 2 8
def paid := send held 2 0 4
def finish := send paid 2 0 3

def donors : Funds 4 := put (fun _ => 0) 1 4
def start : Farm := ⟨0,4,⟨0,0,0⟩⟩
def zero := fresh start.index
def active := updated start.index 0 zero 8
def advanced := sync start 2 2 8 0
def owed := updated advanced.index 8 active 8
def afterPay := claim owed 1
def remaining := updated advanced.index 8 afterPay 5
def totals : Totals := ⟨5,8,3,4,4,2⟩

theorem fundedAtStart : History venue initial funded start [] ⟨0,0,0,4,0,0⟩ donors :=
  .fund 0 (by decide) 1 (by decide) 4 (by decide) (by decide) (.start 0) auth rfl
theorem deposited : History venue initial held start [(0,active)] ⟨8,8,0,4,0,1⟩ donors :=
  .stake [] [] 0 (by decide) zero 8 (by decide)
    (.register 0 (by decide) fundedAtStart) auth rfl
theorem ready : History venue initial held advanced [(0,owed)] ⟨8,8,0,4,0,1⟩ donors :=
  .accrueOnly [] [] 0 active (.advance 2 (by decide) deposited)
theorem claimed : History venue initial paid advanced [(0,afterPay)] ⟨8,8,0,4,4,1⟩ donors :=
  .pay [] [] 0 (by decide) owed (by decide) ready auth rfl
theorem finalState : History venue initial finish advanced [(0,remaining)] totals donors :=
  .unstake [] [] 0 (by decide) afterPay 3 (by decide) (by decide) claimed auth rfl

-- A rejected payout cannot draw down the treasury. A successful one has
-- no second payable reward without fresh accrual.
example : Ledger.step denied held ⟨7,.transfer 2 0 4⟩ = none ∧
    Ledger.commit denied held [⟨7,.transfer 2 0 4⟩] = held ∧
    reward venue owed = 4 ∧ reward venue afterPay = 0 := ⟨rfl,rfl,rfl,rfl⟩

example : finish.balance 7 0 = 11 ∧ finish.balance 7 1 = 2 ∧
    finish.balance 7 2 = 7 ∧ finish.balance 7 3 = 0 ∧ finish.supply 7 = 20 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
example : finish.balance 7 0 + 5 + 0 = initial.balance 7 0 + 4 :=
  wallet finalState 7 0 (by decide)
example : finish.balance 7 1 + 0 + 4 = initial.balance 7 1 + 0 :=
  wallet finalState 7 1 (by decide)
example : initial.balance 7 2 + 5 ≤ finish.balance 7 2 :=
  protectedStake finalState (by decide)
example : initial.balance 7 2 + 0 + 0 + 5 ≤ finish.balance 7 2 :=
  rewardReserve finalState (by decide)
example : Ledger.Backed finish :=
  (supply finalState 7).2.2 (by
    intro a
    by_cases h : a = 7
    · subst a
      rfl
    · simp [initial,h,beq_iff_eq]
      rfl)
end FarmExample
"""


class FarmCustody(unittest.TestCase):
    def test_shared_asset(self):
        build_lean_modules("SoraSwap.FarmCustody")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=FORMAL, text=True, input=PROGRAM, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
