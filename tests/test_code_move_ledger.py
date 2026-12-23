# SPDX-License-Identifier: Apache-2.0
"""Lean regressions for the fifteen private transfer helpers and their ledger effects."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeMoveConversion
open SoraSwap CodeMoveSpec CodeMoveLedger
set_option Elab.async false

def host : Host where
  cover := 13
  options := 17
  asset := fun k => k != "unknown"
  vault := fun k => k != "unconfigured"
  market := fun k => if k = "missing" then none else some 7
  convert := fun z => if 0 ≤ z ∧ z ≤ 5 then some (z.toNat * 10^28) else none

def call (k : Kind) (src dst : Fin 4) (q : Nat) : Call 4 :=
  ⟨k, src, dst, 11, q, "spot", q⟩
"""

BOOK = """
def opening (privateAmount : Nat) : Ledger.State 4 where
  policy := fun a => if a = 7 then .closed else .absent
  supply := fun a => if a = 7 then 12 + privateAmount else 0
  balance := fun a i => if a = 7 then
    if i = 0 then 12 else if i = 3 then privateAmount else 0
    else 0

def grant : Ledger.Admit 4 := fun _ _ => true
def veto : Ledger.Admit 4 := fun _ o => match o.action with
  | .transfer i _ _ => decide (i ≠ 1)
  | _ => false

def deposit := {call .pool 0 1 9 with asset := 7}
def skipped := call .seed 1 1 99
def spend := {call .farm 1 2 5 with asset := 7}
def refund := call .margin 2 0 2
def batch := [deposit, skipped, spend, refund]
def start := opening 18
def final := commit grant host start batch
def balances (s : Ledger.State 4) := (s.balance 7 0,s.balance 7 1,s.balance 7 2,s.balance 7 3)
"""


class MoveLedgerTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMoveConversion")

    def test_guard_order_and_error_ids(self):
        check_bundle(MODEL + """
def decisions (dst : Fin 4) (q : Nat) := kinds.map fun k => outcome host (call k 0 dst q)
example :
    decisions 1 1 = List.replicate 15 .send ∧
    decisions 0 1 = [.reject 36,.reject 28,.reject 42,.reject 44,.reject 30,.reject 15,
      .reject 10,.reject 16,.skip,.reject 44,.send,.reject 19,.reject 42,.skip,.reject 14] ∧
    decisions 0 0 = [.skip,.skip,.reject 42,.skip,.skip,.skip,.skip,.skip,.skip,.skip,
      .send,.reject 19,.skip,.skip,.skip] ∧
    decisions 1 0 = [.skip,.skip,.send,.skip,.skip,.skip,.skip,.skip,.skip,.skip,
      .send,.send,.skip,.skip,.skip] := by decide +kernel

example :
    outcome host {call .perps 0 1 1 with whole := -1} = .skip ∧
    outcome host (call .perps 0 0 6) = .skip ∧
    outcome host (call .perps 0 1 6) = .reject 1627965731 ∧
    outcome host (call .perps 0 1 5) = .send := by decide +kernel

theorem conversion : host.Sound := by
  intro z q _ ok
  simp [host] at ok
  exact ok.2.symm
example : op host (call .perps 0 1 5) = ⟨11,.transfer 0 1 (5 * 10^28)⟩ :=
  scaled conversion (c := call .perps 0 1 5) rfl rfl
""", ROOT / "formal")

    def test_host_fields_zero_and_alias(self):
        check_bundle(MODEL + BOOK + """
example : op host (call .cover 1 2 3) = ⟨13,.transfer 1 2 3⟩ := rfl
example : op host (call .options 1 2 3) = ⟨17,.transfer 1 2 3⟩ := rfl
example : op host refund = ⟨7,.transfer 2 0 2⟩ := rfl
example : ["unknown","unconfigured","missing","spot"].map
    (fun key => outcome host {refund with market := key}) =
    [.reject 15,.reject 15,.reject 15,.send] := by decide +kernel

-- Give each of the three unconditional amount paths a live funded asset.
def live := {host with cover := 7}
example : step grant live start (call .cover 0 1 0) = none := rfl
example : step grant live start {call .operators 0 1 0 with asset := 7} = none := rfl
example : step grant live start (call .margin 0 1 0) = none := rfl
example : step veto live start (call .pool 1 1 0) = some start := rfl
example : step grant live start (call .margin 0 0 12) = some start :=
  (CodeMoveLedger.self rfl).mpr ⟨rfl,.inr ⟨rfl,rfl,rfl,by decide,by decide,by decide⟩⟩
example : step grant live start (call .margin 0 0 13) = none := rfl
example : step grant live start (call .pool 0 0 1) = none := rfl
""", ROOT / "formal")

    def test_ordered_funding_and_atomic_refusal(self):
        check_bundle(MODEL + BOOK + """
example : transfers host batch = [⟨7,.transfer 0 1 9⟩,⟨7,.transfer 1 2 5⟩,⟨7,.transfer 2 0 2⟩] :=
  rfl
theorem paid : run grant host start batch = some final := rfl
example : balances final = (5,4,3,18) ∧ final.supply 7 = 30 := by decide +kernel
example : final.balance 7 1 + 5 = start.balance 7 1 + 9 := wallets paid 7 1
example : final.balance 7 3 = start.balance 7 3 := by
  apply untouched
  intro c mem
  simp [batch] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> decide
example : Ledger.Backed final := by
  apply (conserved grant host start batch).2.2
  intro a
  by_cases hit : a = 7
  · subst a; decide +kernel
  · simp [start,opening,hit]
    decide +kernel

-- A prior credit can fund a later outgoing payment. Reordering fails.
example : run grant host start [spend,deposit] = none := rfl
example : run grant host start [deposit,call .cover 1 2 1] = none := rfl
example : commit veto host start batch = start := by
  exact (rollback (first := [deposit,skipped]) (c := spend) (last := [refund])
    (u := commit veto host start [deposit,skipped]) rfl rfl).2
example : commit grant host start [deposit,call .perps 0 1 6,refund] = start :=
  (rejected (c := call .perps 0 1 6) (.tail _ (.head _)) (id := 1627965731) rfl).2
""", ROOT / "formal")

    def test_asset_ticks_and_precision_rollback(self):
        check_bundle(MODEL + BOOK + """
def digits : Ledger.Asset → Nat := fun a => if a = 7 then 27 else 28
def ten := {deposit with quantity := 10}
def ninth := {spend with quantity := 9}
def whole := {call .perps 0 1 2 with asset := 7}

example : (run grant host start [ten,ninth]).isSome = true := by decide +kernel
example : (run (LedgerScale.checked digits grant) host start [ten,ninth]).isSome = false :=
  by decide +kernel
example : balances (commit (LedgerScale.checked digits grant) host start [ten,ninth]) =
    balances start := by decide +kernel
example : (run (LedgerScale.checked digits grant) host start [ten,skipped]).isSome = true :=
  by decide +kernel
example : ∀ sc, CodeMoveScale.Aligned sc host whole := by
  have sound : host.Sound := by
    intro z q pos result
    simp [host] at result
    exact result.2.symm
  exact CodeMoveScale.perps sound rfl
""", ROOT / "formal")

    def test_signed_integer_and_status_result_register(self):
        check_bundle(MODEL + """
open CodeMoveConversion (integer quantity unpack output convert typed)
open CodeMoveMachine
open NumericFrame (envelope)
set_option exponentiation.threshold 512
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def asWord (z : Int) := envelope (integer z)
example : unpack (asWord 3) = some 3 ∧
    output (asWord 3) = some (envelope (quantity 3)) ∧
    output (asWord (-1)) = none ∧
    unpack (envelope (quantity 3)) = none ∧
    unpack ((asWord 3).dropLast) = none := by decide +kernel
example : convert (2^511-1) = some ((2^511-1)*10^28) ∧
    convert (2^511) = none ∧ convert (-1) = none := by
  simp only [CodeMoveConversion.exact,AssetNumber.Fits]
  decide +kernel

def beforeStatus :=
  (((((initial .perps).put 10 .whole).put 11 (.raw 0)).put 12 (.raw 0)).put 13 (.raw 0)).put 14 (.raw 1)
def returned (ok : Bool) :=
  (service .perps ⟨true,true,false,false,false,ok⟩ beforeStatus 0x62010140).map
    fun s => (s.reg 10,s.reg 11,s.events)
example : returned false = some (.raw 0,.badStatus,[.convert]) ∧
    returned true = some (.converted,.raw 0,[.convert]) := by decide +kernel

example {files} (images : CodeMoveImage.Bundle files) :
    CodeMoveBatch.dispatch files (typed host) (call .perps 0 1 6) =
      some [⟨11,.transfer 0 1 (6*10^28)⟩] :=
  CodeMoveConversion.payment (c := call .perps 0 1 6) (raw := asWord 6) images rfl
    (CodeMoveConversion.input.mpr ⟨by decide,rfl⟩) host
""", ROOT / "formal")

    def test_private_wallets_and_unused_host_state(self):
        check_bundle(MODEL + BOOK + """
def other := {host with
  cover := 500
  options := 501
  convert := fun _ => none
  market := fun key => if key = "spot" then some 7 else none}
def view (a : Ledger.Asset) (i : Fin 4) := a = 7 ∧ i ≠ 3
theorem used : ∀ c ∈ batch, Reads host other c := by
  intro c mem
  simp [batch] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> simp [Reads,deposit,skipped,spend,refund,call,host,other]
example : commit grant host start batch = commit grant other start batch :=
  (isolated used (fun _ _ _ _ => rfl)).2.2.2
example : Reads host other (call .perps 0 0 5) := by simp [Reads,call]
example : ¬Reads host other (call .perps 0 1 5) := by simp [Reads,call,host,other]
example : ¬Reads host other (call .cover 0 1 5) := by simp [Reads,call,host,other]

example (secret : Nat) :
    (run grant other (opening secret) batch).isSome = true ∧
    Agree view final (commit grant other (opening secret) batch) := by
  have startEq : Agree view start (opening secret) := by
    rintro a i ⟨rfl,apart⟩
    simp [start,opening,apart]
  have covered : ∀ c ∈ batch, outcome host c = .send → view (selected host c) c.source := by
    intro c mem
    simp [batch] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> unfold view <;> decide
  obtain ⟨success,closing⟩ := private_wallets (auth := grant) (other := grant)
    startEq used covered (fun _ _ _ _ _ _ => rfl)
  exact ⟨success.symm,closing⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
