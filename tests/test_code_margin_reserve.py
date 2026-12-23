# SPDX-License-Identifier: Apache-2.0
"""Shared margin vaults, atomic outside batches and optional reservation checks."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_margin_scale import MODEL as SCALE
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeMarginReserve\n" + SCALE + """
open CodeMarginReserve (Reserve Solvent Action Effect settled reserved)
def outside : Reserve 4 := fun a i =>
  if a ≠ 10 then 0 else if i = 0 then 700 else if i = 1 then 100 else if i = 2 then 800 else 0
theorem held : Solvent cfg outside start := by
  intro a i
  by_cases same : a = 10
  · subst a
    have all : ∀ j, reserved cfg outside start 10 j ≤ till.balance 10 j := by decide +kernel
    exact all i
  · simp [reserved,CodeMarginReserve.atVault,cfg,outside,start,initial,till,same]

def move (i j : Fin 4) (q : Nat) : Ledger.Op 4 := ⟨10,.transfer i j q⟩
def external (ops : List (Ledger.Op 4)) : Action 4 3 := .other (fun _ _ => true) ops
def guarded (xs : List (Action 4 3)) := CodeMarginReserve.run cfg outside true start xs
def raw (xs : List (Action 4 3)) := CodeMarginReserve.run cfg outside false start xs
def bits (x : State 4 3 × List (Option (Effect 4))) := x.2.map Option.isSome
def journalOf (x : State 4 3 × List (Option (Effect 4))) := (settled x.2).flatMap Effect.ops
"""


class MarginReserveTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMarginReserve")

    def test_deposit_limits_and_atomic_external_credit(self):
        check_bundle(MODEL + """
def sequenceA : List (Action 4 3) := [
  .margin (deposit 900),.margin (deposit 800),.margin (deposit 100),
  .margin (act 2 1 (.deposit 100)),.margin (approve 901),.margin (lock 900),
  external [move 1 3 100,move 3 1 100],external [move 1 3 100],.margin liquidate,
  .margin (withdraw 100)]
def outA := guarded sequenceA
#guard bits outA == [false,true,false,false,true,true,true,false,true,false]
#guard (journalOf outA).map transfer == [(10,0,1,800),(10,1,3,100),(10,3,1,100),(10,1,2,800)]
#guard currency outA.1 == [700,100,1600,0]
#guard (settled outA.2).map (fun e => (e.placed,e.released)) ==
  [(800,0),(0,0),(0,0),(0,0),(0,800)]
example : Solvent cfg outside outA.1 := (CodeMarginReserve.protectedRun held sequenceA).1
example (a : Attempt 4 3) (t : State 4 3)
    (ran : execute cfg start (enforce sc a) = some t) :
    CodeMarginReserve.affordable cfg outside start
      (CodeMarginReserve.receipt cfg start t (enforce sc a)) = true ↔
    CodeMarginReserve.depositCost (enforce sc a) ≤ CodeMarginReserve.free cfg outside start 10 a.actor :=
  CodeMarginReserve.marginBudget config safe held (CodeMarginScale.enforced unit a) ran
""", ROOT / "formal")

    def test_prefix_insolvency_and_later_repayment(self):
        check_bundle(MODEL + """
def short : List (Action 4 3) := [.margin (deposit 800),external [move 1 3 300]]
def repaid := short ++ [external [move 3 1 300]]
#guard bits (raw repaid) == [true,true,true]
#guard bits (guarded repaid) == [true,false,false]
#guard currency (raw short).1 == [700,600,800,300]
#guard outstanding (raw short).1.account == 800
#guard currency (raw repaid).1 == [700,900,800,0]
theorem deficit : ¬ Solvent cfg outside (raw short).1 := by
  intro h
  have low : ¬ reserved cfg outside (raw short).1 10 1 ≤
    (raw short).1.ledger.balance 10 1 := by decide +kernel
  exact low (h 10 1)
example : ¬ CodeMarginReserve.Funded cfg outside start repaid := by
  intro h
  exact deficit ((CodeMarginReserve.each held repaid).mpr h short [external [move 3 1 300]] rfl)
example : Solvent cfg outside (raw repaid).1 := by
  intro coin i
  by_cases same : coin = 10
  · subst coin
    have all : ∀ j, reserved cfg outside (raw repaid).1 10 j ≤
        (raw repaid).1.ledger.balance 10 j := by decide +kernel
    exact all i
  · simp [reserved,CodeMarginReserve.atVault,cfg,outside,same]
""", ROOT / "formal")

    def test_self_transfer_and_zero_claim(self):
        check_bundle(MODEL + """
def selfConfig := {cfg with controller := 1}
def us : List (Action 4 3) := [
  .margin (deposit 800),.margin (approve 901),.margin (act 1 0 (.lock 900)),
  .margin (deny liquidate),.margin liquidate,.margin (act 1 0 (.lock 100)),
  .margin (deny liquidate),external [move 1 3 900],external [move 1 3 800]]
def aliasRun := CodeMarginReserve.run selfConfig outside true start us
#guard bits aliasRun == [true,true,true,false,true,true,true,false,true]
#guard (journalOf aliasRun).map transfer == [(10,0,1,800),(10,1,1,800),(10,1,3,800)]
#guard row aliasRun.1 0 == some (0,0,0,901,10000*S,2)
#guard currency aliasRun.1 == [700,100,800,800]
example (s t : State 4 3) (sound : Sound selfConfig s) (funded : Solvent selfConfig outside s)
    (ran : execute selfConfig s (enforce sc liquidate) = some t) :
    CodeMarginReserve.free selfConfig outside t 10 1 =
      CodeMarginReserve.free selfConfig outside s 10 1 + counted (s.account 0) := by
  exact (CodeMarginReserve.seizure (c := selfConfig) (by unfold valid; decide +kernel)
    sound funded (CodeMarginScale.enforced unit liquidate) rfl ran).2.2.2.2.2.2
""", ROOT / "formal")

    def test_checked_mixed_mint_burn_and_rollback(self):
        check_bundle(MODEL + """
def mixed : List (Action 4 3) := [
  .margin (deposit 100),external [⟨11,.registerOnce⟩,⟨11,.mint 3 500⟩,
    ⟨11,.transfer 3 1 300⟩,⟨11,.burn 1 100⟩],external [⟨11,.mint 3 500⟩],
  external [⟨11,.transfer 1 2 100⟩,⟨11,.burn 2 300⟩],external [move 0 1 77],
  .margin (approve 101),.margin (lock 101),.margin liquidate,
  external [⟨10,.burn 2 100⟩],external [⟨10,.burn 2 100⟩]]
def applied := guarded (mixed.map (CodeMarginReserve.enforce sc))
#guard bits applied == [true,true,false,false,false,true,true,true,true,false]
#guard applied.1.ledger.supply 10 == 2300 && applied.1.ledger.supply 11 == 400
#guard currency applied.1 == [1400,100,800,0]
#guard ([0,1,2,3] : List (Fin 4)).map (applied.1.ledger.balance 11) == [0,200,0,200]
example : Sound cfg applied.1 ∧ LedgerScale.Safe sc applied.1.ledger ∧
    ∀ e ∈ settled applied.2, CodeMarginScale.Fits sc e.ops := by
  obtain ⟨_,sound,_,valid,all⟩ := CodeMarginReserve.checkedRun config unit safe precise held mixed
  exact ⟨sound,valid,all⟩
example (coin : Ledger.Asset) : applied.1.ledger.supply coin +
    ((settled applied.2).map (CodeMarginReserve.supply coin Ledger.destroyed)).sum =
    till.supply coin + ((settled applied.2).map (CodeMarginReserve.supply coin Ledger.issued)).sum :=
  (CodeMarginReserve.mixed cfg start outside true (mixed.map (CodeMarginReserve.enforce sc))).1.supply coin
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
