# SPDX-License-Identifier: Apache-2.0
"""Two stakers, a state-dependent grant, and both farm transfer directions."""
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

FORMAL = Path(__file__).resolve().parents[1] / "formal"

PROGRAM = """
import SoraSwap.FarmJournal

namespace FarmJournalExample
open SoraSwap FarmCustody FarmJournal
open AssetAccess (Entry approved origins)
open Staking.Farm (Position)
open Ledger (State Admit)

def label : Labels := fun m => ⟨m.name,true,.assetOps,.write .transfer⟩
def entries := [label .fund,label .stake,label .unstake,label .claim]
theorem pass : approved entries = true := by decide +kernel
theorem exact_transfer : origins entries .transfer =
    ["farms.farm.fund_rewards","farms.farm.stake","farms.farm.unstake","farms.farm.claim"] := rfl
theorem bundle : Checked entries :=
  FarmJournal.checked pass (by rw [exact_transfer]; decide +kernel)
example : ¬ Roots (origins [label .fund,label .stake,label .claim] .transfer) := by decide +kernel

def venue : Venue 3 := ⟨2,7,11,1,by decide,4⟩
def opening : State 3 :=
  ⟨fun _ => .closed,fun a => if a == 7 then 20 else if a == 11 then 8 else 0,
   fun a x => if a == 7 then [12,8,0][x.val]?.getD 0
     else if a == 11 && x == 1 then 8 else 0⟩
def allow : Admit 3 := fun _ _ => true
def second : Admit 3 := fun s _ => s.balance 7 2 == 4
def send (s : State 3) (asset : Nat) (x y : Fin 3) (q : Nat) :=
  Ledger.commit allow s [⟨asset,.transfer x y q⟩]
def funded := send opening 11 1 2 8
def first := send funded 7 0 2 4
def doubled := send first 7 0 2 4
def pooled := send doubled 7 1 2 8
def paid := send pooled 11 2 0 4
def distributed := send paid 11 2 1 4
def finish := send distributed 7 2 1 3

def gift : Payment 3 := ⟨.fund,1,8,allow⟩
def deposit : Payment 3 := ⟨.stake,0,4,allow⟩
def repeatDeposit : Payment 3 := ⟨.stake,0,4,second⟩
def lastPayments : List (Payment 3) :=
  [⟨.stake,1,8,allow⟩,⟨.claim,0,4,allow⟩,⟨.claim,1,4,allow⟩,⟨.unstake,1,3,allow⟩]
def payments := [gift,deposit,repeatDeposit] ++ lastPayments
def empty : Position := ⟨0,0,0,0,0⟩
def four : Position := ⟨4,0,0,0,0⟩
def eight : Position := ⟨8,0,0,0,0⟩
def accrued : Position := ⟨8,500000000,0,4,0⟩
def collected : Position := ⟨8,500000000,0,0,4⟩
def closing : Rows 3 := [(1,{collected with stake := 5}),(0,collected)]
def totals : FarmLedger.Totals := ⟨13,16,3,8,8,4⟩

theorem witnessed : ∃ h : History venue opening finish ⟨2,0,⟨500000000,0,16⟩⟩
    closing totals (put (fun _ => 0) 1 8), Trace venue opening h payments := by
  have start := Trace.start (v := venue) (i := opening) 0
  have a := Trace.fund (t := funded) 0 (by decide) 1 (by decide) 8 (by decide)
    (by decide) start allow rfl
  have b := Trace.register 0 (by decide) a
  have c := Trace.stake (t := first) [] [] 0 (by decide) empty 4 (by decide) b allow rfl
  have d := Trace.stake (t := doubled) [] [] 0 (by decide) four 4 (by decide) c second rfl
  have e := Trace.register 1 (by decide) d
  have f := Trace.stake (t := pooled) [] [(0,eight)] 1 (by decide) empty 8 (by decide) e allow rfl
  have g := Trace.accrueOnly [(1,eight)] [] 0 eight (Trace.advance 2 (by decide) f)
  have j := Trace.pay (t := paid) [(1,eight)] [] 0 (by decide) accrued (by decide) g allow rfl
  have k := Trace.accrueOnly [] [(0,collected)] 1 eight j
  have l := Trace.pay (t := distributed) [] [(0,collected)] 1 (by decide) accrued (by decide) k allow rfl
  have last := Trace.unstake (t := finish) [] [(0,collected)] 1 (by decide) collected 3
    (by decide) (by decide) l allow rfl
  exact ⟨_,last⟩

example : ∃ labels, Bound entries labels ∧
    Result entries labels venue opening finish totals payments ∧
    Admitted labels venue opening finish [gift,deposit] repeatDeposit lastPayments := by
  obtain ⟨h,trace⟩ := witnessed
  obtain ⟨labels,binding,proof⟩ := bundle
  have result := (proof h).2 payments trace
  exact ⟨labels,binding,result,result.grants _ _ _ rfl⟩

example : AssetHistory.journal opening (payments.map (call label venue)) =
    [(label .fund,⟨11,.transfer 1 2 8⟩),
     (label .stake,⟨7,.transfer 0 2 4⟩),(label .stake,⟨7,.transfer 0 2 4⟩),
     (label .stake,⟨7,.transfer 1 2 8⟩),(label .claim,⟨11,.transfer 2 0 4⟩),
     (label .claim,⟨11,.transfer 2 1 4⟩),(label .unstake,⟨7,.transfer 2 1 3⟩)] := by
  obtain ⟨_,trace⟩ := witnessed
  exact (posted label (accepted trace)).2

example : finish.balance 7 0 = 4 ∧ finish.balance 7 1 = 3 ∧ finish.balance 7 2 = 13 ∧
    finish.balance 11 0 = 4 ∧ finish.balance 11 1 = 4 ∧ finish.balance 11 2 = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Swapping the identical ledger rows changes whose policy is applied first.
example : run venue opening ([gift,repeatDeposit,deposit] ++ lastPayments) = none := rfl
example (tail : List (AssetTrace.Invocation 3)) :
    AssetTrace.execute funded (call label venue repeatDeposit :: tail) =
      AssetTrace.execute funded tail ∧
    AssetHistory.journal funded (call label venue repeatDeposit :: tail) =
      AssetHistory.journal funded tail :=
  refused label (y := repeatDeposit) rfl tail
end FarmJournalExample
"""


class FarmJournal(unittest.TestCase):
    def test_ordered_principal_history(self):
        build_lean_modules("SoraSwap.FarmJournal")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=FORMAL, text=True, input=PROGRAM, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
