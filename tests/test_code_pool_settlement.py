# SPDX-License-Identifier: Apache-2.0
"""Lean regressions for checked pool receipts and atomic reserve settlement."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeBinExample
import SoraSwap.CodePoolRouter
open SoraSwap
open CodeBinExample (pool limited valid)
open CodePoolBundle (Checked)
open CodePoolExecution (Snapshot executed quoted submit)
open CodePoolEval (view helper settle publicCall)
open CodePoolLedger (prepare prepared commit decode)
open CodePoolWalk (planner trace)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option Elab.async false

variable {x : CodePolicy.Loaded}

def venue (p : SwapExecution.Pool) : SwapIntent.Venue 3 :=
  ⟨p,fun b => if b then 10 else 11,by decide,1,2⟩

def env (i : Fin 3) : CodeQuoteEval.Inputs :=
  ⟨fun k => match k with
    | 0 => i.val | 15 => 1 | 58 => 10 | 60 => 11 | _ => 999,
    fun _ => true,fun _ => none,fun _ _ => 999⟩

def marker (t : CodeBinWalk.Trace) := t.plan.output + t.changes.length
def always : CodePoolEval.Planner := fun _ _ _ _ => some (300,278,280)

theorem trader : Snapshot (venue pool) (env 0) 0 :=
  ⟨rfl,rfl,rfl,rfl,by decide,valid⟩
theorem capped : Snapshot (venue limited) (env 0) 0 :=
  ⟨rfl,rfl,rfl,rfl,by decide,valid⟩
theorem routed : Snapshot (venue pool) (env 2) (venue pool).router :=
  ⟨rfl,rfl,rfl,rfl,by decide,valid⟩
"""

LEDGER = MODEL + """
-- Trader 0 starts with 300. Vault 1 holds the three bins' reserves. Router 2 is empty.
def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 ∨ a = 11 then .closed else .absent,
   fun a => if a = 10 then 560 else if a = 11 then 909 else 0,
   fun a i => if a = 10 then (if i = 0 then 300 else if i = 1 then 260 else 0)
     else if a = 11 ∧ i = 1 then 909 else 0⟩
def allow : Ledger.Admit 3 := fun _ _ => true
def prior : List SwapExecution.Write := [⟨2,80,400,0⟩]
def observe (z : Ledger.State 3 × List SwapExecution.Write) :=
  ([z.1.balance 10 0,z.1.balance 10 1,z.1.balance 10 2],
   [z.1.balance 11 0,z.1.balance 11 1,z.1.balance 11 2],
   z.2.map fun w => (w.key,w.base,w.quoteReserve,w.fee))
"""


class PoolSettlementTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBinExample", "SoraSwap.CodePoolRouter")

    def test_exact_and_partial_quotes_and_receipts(self):
        check_bundle(MODEL + """
example (ok : Checked x) :
    view x.file (env 0) (planner x.file (env 0) pool marker) 300 1 278 true =
      some ⟨[278],[]⟩ ∧
    submit x.file (env 0) (venue pool) marker 300 278 true =
      some ⟨[278],[.fills 280,.transfer 4310 0 1 10 300,.transfer 4310 1 0 11 278]⟩ := by
  constructor
  · exact quoted ok (v := venue pool) trader.links (env 0) marker 300 278 true
  · rw [executed ok trader]
    decide +kernel

-- The selected-asset call collects only 230 of the 300 offered ticks.
example (ok : Checked x) :
    view x.file (env 0) (planner x.file (env 0) limited marker) 300 1 215 false =
      some ⟨[215],[]⟩ ∧
    submit x.file (env 0) (venue limited) marker 300 215 false =
      some ⟨[215],[.fills 217,.transfer 4310 0 1 10 230,.transfer 4310 1 0 11 215]⟩ := by
  constructor
  · exact quoted ok (v := venue limited) capped.links (env 0) marker 300 215 false
  · rw [executed ok capped]
    decide +kernel
""", ROOT / "formal")

    def test_minimum_full_and_signed_side_guards(self):
        check_bundle(MODEL + """
example (ok : Checked x) :
    submit x.file (env 0) (venue pool) marker 300 279 true = none ∧
    submit x.file (env 0) (venue limited) marker 300 216 false = none ∧
    submit x.file (env 0) (venue limited) marker 300 215 true = none ∧
    submit x.file (env 0) (venue pool) marker 0 0 false = none := by
  simp only [executed ok trader,executed ok capped]
  decide +kernel

-- A planner accepting both directions exposes accidental clamping of a negative side.
example (ok : Checked x) :
    view x.file (env 0) always 300 0 278 true = some ⟨[278],[]⟩ ∧
    view x.file (env 0) always 300 (-1) 278 true = none ∧
    view x.file (env 0) always 300 2 278 false = none ∧
    publicCall x.file (env 0) always .selected [12,300,278] none = none := by
  refine ⟨CodePoolPublic.projected ok.programs _ always 300 278 true false,
    CodePoolPublic.invalid ok.programs _ always _ _ _ _ (by decide),
    CodePoolPublic.invalid ok.programs _ always _ _ _ _ (by decide),?_⟩
  rw [CodePoolPublic.general ok.programs]
  rfl
""", ROOT / "formal")

    def test_routed_caller_and_distinct_parties(self):
        check_bundle(MODEL + """
example (ok : Checked x) :
    submit x.file (env 2) (venue pool) marker 300 278 true =
      some ⟨[278],[.fills 280,.transfer 4310 2 1 10 300,.transfer 4310 1 2 11 278]⟩ := by
  rw [executed ok routed]
  decide +kernel

example (ok : Checked x) :
    let child := CodePoolRouter.answer x.file (env 2) (venue pool) marker 17
    child 1252 46 17 [300,1,278,1] = some 278 ∧ child 1597 50 17 [300,278] = some 278 ∧
    child 1597 50 17 [300,279] = none ∧ child 1597 50 18 [300,278] = none := by
  have child := CodePoolRouter.child (address := 17) ok routed marker
  exact ⟨child true 300 278,child false 300 278,child false 300 279,rfl⟩

example (ok : Checked x) :
    helper x.file (env 0) [1,1,10,0] = some ⟨[0],[]⟩ ∧
    helper x.file (env 0) [1,1,10,1] = none ∧
    settle x.file (env 0) always (CodePoolTransfers.args 1 0 300 278 true true) = none ∧
    settle x.file (env 0) always (CodePoolTransfers.args 0 1 300 278 true true) = none := by
  simp only [CodePoolTransfers.moves ok.programs,CodePoolTransfers.routed ok.programs]
  decide +kernel
""", ROOT / "formal")

    def test_balances_and_ordered_reserve_writes(self):
        check_bundle(LEDGER + """
example (ok : Checked x) :
    observe (commit allow opening prior
      (prepare x.file (env 0) (venue pool) marker 300 278 true)) =
      ([0,560,0],[278,631,0],[(2,80,400,0),(0,199,10,1),(1,278,221,2)]) ∧
    observe (commit allow opening prior
      (prepare x.file (env 0) (venue limited) marker 300 215 false)) =
      ([70,490,0],[215,694,0],[(2,80,400,0),(0,199,10,1),(1,208,284,2)]) := by
  rw [prepared ok trader,prepared ok capped]
  constructor <;> rfl
""", ROOT / "formal")

    def test_decoder_rejects_inconsistent_receipts(self):
        check_bundle(MODEL + """
def readBack (id src vault recipient amount : Nat) :=
  decode 3 marker (trace pool 300)
    ⟨[278],[.fills id,.transfer 4310 src 1 10 300,.transfer 4310 vault recipient 11 amount]⟩

example : (readBack 280 0 1 0 278).isSome ∧
    (readBack 217 0 1 0 278).isNone ∧
    (readBack 280 0 2 0 278).isNone ∧
    (readBack 280 0 1 2 278).isNone ∧
    (readBack 280 3 1 3 278).isNone ∧
    (readBack 280 0 1 0 277).isNone := by decide +kernel
""", ROOT / "formal")

    def test_second_leg_denial_rolls_back_debit_and_writes(self):
        check_bundle(LEDGER + """
def denyPayout : Ledger.Admit 3 := fun _ op => op.asset != 11
def deposit : Ledger.Op 3 := ⟨10,.transfer 0 1 300⟩
def payout : Ledger.Op 3 := ⟨11,.transfer 1 0 278⟩
def interim := Ledger.commit denyPayout opening [deposit]

example : Ledger.step denyPayout opening deposit = some interim := by rfl
example : interim.balance 10 0 = 0 ∧ interim.balance 10 1 = 560 ∧
    Ledger.allowed interim 11 payout.action = true := by decide +kernel
example : Ledger.step denyPayout interim payout = none := by rfl
example (ok : Checked x) :
    commit denyPayout opening prior (prepare x.file (env 0) (venue pool) marker 300 278 true) =
      (opening,prior) :=
  CodePoolLedger.reverted ok trader marker denyPayout opening prior CodeBinExample.full rfl
example (ok : Checked x) :
    commit allow opening prior (prepare x.file (env 0) (venue limited) marker 300 215 true) =
      (opening,prior) :=
  CodePoolLedger.rejected ok capped marker allow opening prior (by decide +kernel)
""", ROOT / "formal")
