# SPDX-License-Identifier: Apache-2.0
"""Kernel regressions for ledger balance and authorization dependencies."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle, theorem_audit


class LedgerLocality(unittest.TestCase):
    def test_locality(self):
        build_lean_modules("SoraSwap.LedgerLocality")
        source = """
import Lean
import SoraSwap.LedgerLocality
open SoraSwap Ledger LedgerLocality
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

-- The sender holds nine in both ledgers. Move two units between
-- the receiver and a bystander without changing the total supply.
def opening (r : Nat) : State 3 :=
  ⟨fun a => if a = 7 then .unlimited else .absent,
   fun a => if a = 7 then 19 else 0,
   fun a i => if a ≠ 7 then 0 else if i = 0 then 9 else if i = 1 then r else 10-r⟩

theorem funded (r : Nat) (small : r ≤ 10) : Backed (opening r) := by
  intro a
  by_cases h : a = 7 <;> simp [opening,h,show List.finRange 3 = [0,1,2] by decide]
  omega

def visible : View 3 :=
  ⟨fun a => a = 7 ∨ a = 8,fun a => a = 7 ∨ a = 8,fun a i => (a = 7 ∨ a = 8) ∧ i = 0⟩

theorem same (r t : Nat) : Agree visible (opening r) (opening t) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun a i h => ?_⟩
  simp [opening,show i = 0 from h.2]

def grant : Admit 3 := fun _ _ => true
def plan : List (Op 3) :=
  [⟨7,.transfer 0 0 9⟩,⟨7,.transfer 0 1 5⟩,⟨7,.burn 0 4⟩,
   ⟨8,.registerOnce⟩,⟨8,.mint 0 7⟩,⟨8,.burn 0 2⟩]

theorem covered : Covers visible grant grant plan := by
  simp [Covers,Grants,grant,plan,Reads,visible]

theorem notRead : ¬ (fields plan).balance 7 1 := by
  intro h
  have included := footprint.mpr (fun op mem => (covered op mem).1)
  have diff := (included.2.2 7 1 h).2
  exact (by decide : (1 : Fin 3) ≠ 0) diff

theorem successful (r t : Nat) :
    Related visible (run grant (opening r) plan) (run grant (opening t) plan) := by
  exact batch (same r t) covered

theorem selfEligibility (q : Nat) :
    allowed (opening 4) 7 (.transfer 0 0 q) = allowed (opening 6) 7 (.transfer 0 0 q) := by
  exact eligible (op := ⟨7,.transfer 0 0 q⟩) (same 4 6) (by simp [Reads,visible])

def observe (auth : Admit 3) (s : State 3) (ops : List (Op 3)) :=
  let t := commit auth s ops
  [(run auth s ops).isSome.toNat,t.balance 7 0,t.balance 7 1,t.balance 7 2,t.supply 7,
   (decide (t.policy 8 = .closed)).toNat,t.balance 8 0,t.supply 8]

theorem finalBalances :
    observe grant (opening 4) plan = [1,0,9,6,15,1,5,5] ∧
    observe grant (opening 6) plan = [1,0,11,4,15,1,5,5] := by decide +kernel

-- Each extra operation is rejected. No part of the plan is committed.
def invalid : List (Op 3) :=
  [⟨8,.registerOnce⟩,⟨8,.mint 1 1⟩,⟨8,.burn 0 6⟩,⟨7,.transfer 0 0 1⟩]

theorem rejection (op : Op 3) (bad : op ∈ invalid) (xs : List (Op 3))
    (cut : List.IsPrefix xs (plan ++ [op])) :
    (run grant (opening 4) xs).isSome = (run grant (opening 6) xs).isSome := by
  have all : Covers visible grant grant (plan ++ [op]) := by
    simp [invalid] at bad
    rcases bad with rfl | rfl | rfl | rfl <;> simp [Covers,Grants,grant,plan,Reads,visible]
  exact (prefixes (same 4 6) all cut).2

theorem rollbackAll :
    invalid.all (fun op =>
      observe grant (opening 4) (plan ++ [op]) == [0,9,4,6,19,0,0,0] &&
      observe grant (opening 6) (plan ++ [op]) == [0,9,6,4,19,0,0,0]) = true := by
  decide +kernel

-- The authority consults account 1 only when asset 8 is used.
def selective : Admit 3 := fun s op => op.asset != 8 || s.balance 7 1 == 9

theorem divergent :
    observe selective (opening 4) plan = [1,0,9,6,15,1,5,5] ∧
    observe selective (opening 6) plan = [0,9,6,4,19,0,0,0] := by decide +kernel

theorem authorizationNeeded :
    (∀ op ∈ plan, Reads visible op) ∧ ¬ Covers visible selective selective plan := by
  refine ⟨fun op mem => (covered op mem).1,fun h => ?_⟩
  have equal := status (batch (same 4 6) h)
  exact (by decide +kernel :
    (run selective (opening 4) plan).isSome ≠ (run selective (opening 6) plan).isSome) equal
"""
        names = ("funded", "same", "covered", "notRead", "successful", "selfEligibility",
                 "finalBalances", "rejection", "rollbackAll", "divergent", "authorizationNeeded")
        check_bundle(source + theorem_audit(names), ROOT / "formal")

    def test_compiled_journals(self):
        build_lean_modules("SoraSwap.CodeC10N3xLocality", "SoraSwap.N3xIntentExamples")
        source = """
import Lean
import SoraSwap.CodeC10N3xLocality
import SoraSwap.N3xIntentExamples
open SoraSwap CodeC10N3xLocality CodeC10N3xJournal LedgerLocality
open N3xExecution.Projection
open N3xIntentExamples (cfg ctx units opening)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

-- User 2 receives the reserves. Vary their existing collateral and
-- its supply together, leaving the trader and vault funded identically.
def snapshot (extra : Nat) : Snapshot 3 :=
  ⟨emptyBook,{ opening with
    supply := fun a => opening.supply a + if a = 10 then units extra else 0
    balance := fun a i => opening.balance a i + if a = 10 ∧ i = 2 then units extra else 0
  },0⟩

def view : View 3 := ⟨fun _ => True,fun a => a = 13,fun _ i => i ≠ 2⟩

theorem visibility : Visible cfg.hub view :=
  ⟨⟨trivial,trivial,trivial⟩,⟨trivial,rfl⟩,by simp [funds,cfg,view]⟩

theorem equivalent (q t : Nat) : Opening view (snapshot q) (snapshot t) := by
  refine ⟨rfl,rfl,fun _ _ => rfl,fun a h => ?_,fun a i h => ?_⟩
  · change a = 13 at h
    subst a
    simp [snapshot]
  · change i ≠ 2 at h
    simp [snapshot,h]

def request (d : Nat) (k : Input 3) : Attempt 3 := ⟨ctx,k,fun i j => d + i + j,d⟩
def calls (d : Nat) := [request d (.deposit (units 10) (units 10) (units 20)),
  request d (.burn (units 37)),request d (.burn (units 36)),request d (.claimFees 2)]

theorem sameCall (k : Input 3) : SameRequest cfg view (request 0 k) (request 4 k) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,fun _ _ _ _ _ _ _ _ => rfl⟩
  cases k <;> simp [debits,request,funds,ctx,view]

theorem paired : Parallel cfg view (calls 0) (calls 4) :=
  .cons (sameCall _) (.cons (sameCall _) (.cons (sameCall _) (.cons (sameCall _) .nil)))

theorem different :
    (snapshot 0).ledger.balance 10 2 ≠ (snapshot 99).ledger.balance 10 2 ∧
    (snapshot 0).ledger.supply 10 ≠ (snapshot 99).ledger.supply 10 := by decide +kernel

def whole : Nat → Option Nat := fun _ => some 0
theorem outcomes {x : CodeC10Policy.Loaded} (cert : CodeC10N3xCaller.Certified x) :
    SameOutcome view (run x.file cfg whole (snapshot 0) (calls 0))
      (run x.file cfg whole (snapshot 99) (calls 4)) := by
  have scales : CodeQuoteEval.Scales cfg whole := ⟨rfl,rfl,rfl,rfl⟩
  exact history cert scales scales visibility (equivalent _ _) paired
"""
        names = ("visibility", "equivalent", "sameCall", "paired", "different", "outcomes")
        check_bundle(source + theorem_audit(names), ROOT / "formal")
