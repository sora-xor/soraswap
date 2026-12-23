# SPDX-License-Identifier: Apache-2.0
"""Payer balances, independent recipient balances and adaptive payment decisions."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_intent_commit import _image
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
SESSION = """
open CodeIntentSession (Scope Same context)
open CodeIntentAdaptive (Plan Response Policy collect bit)
open CodeIntentFunds (Balances allowed charge)
open CodeIntentIsolation (Rule publicRule precise capacity uses)
set_option exponentiation.threshold 512
deriving instance DecidableEq for CodeIntentReceipt.Receipt
deriving instance DecidableEq for Response

-- Only ID 4 can be written. ID 5 can be viewed. ID 8 is outside the scope.
def scope : Scope := ⟨(· = 4),(· = 4),fun i => i = 4 ∨ i = 5⟩
def payer (who : Fin 4) := who = 0 ∨ who = 1 ∨ who = 2
def cash (extra : Nat) : Ledger.State 4 :=
  ⟨fun _ => if extra = 0 then .unlimited else .closed,
   fun coin => till.supply coin + (if coin = 10 then extra else 0),
   fun coin who => till.balance coin who + (if coin = 10 ∧ who = 3 then extra else 0)⟩
def book (variant : Bool) (i : Nat) : Option (Escrow.Row 4) :=
  if i = 5 then
    if variant then some ⟨⟨3,17,20,15,.intent 22 6 0 9⟩,8,some ⟨0,9,.filled 6 0⟩⟩
    else some ⟨⟨2,15,20,15,.intent 10 6 0 9⟩,12,some ⟨3,15,.filled 6 0⟩⟩
  else if variant && i == 8 then some ⟨⟨2,11,31,20,.intent 10 9 2 57⟩,7,none⟩
  else none
def first : Escrow.State 4 := ⟨cash 0,book false⟩
def second : Escrow.State 4 := ⟨cash 50,book true⟩
theorem booksAgree : Same scope first second := by
  refine ⟨?_,?_,?_⟩
  · intro i h; cases h; rfl
  · intro i h; cases h; rfl
  intro i h
  rcases h with rfl | rfl <;> rfl
theorem payers : Balances payer first.ledger second.ledger := by
  constructor
  · intro coin; simp [first,second,cash]
  intro coin who paid
  rcases paid with rfl | rfl | rfl <;> simp [first,second,cash]

def grant : Rule 4 := fun _ _ _ _ => true
def scale (coin : Nat) := if coin = 10 then 27 else 28
def startPlan (q : Nat) : Plan 4 scope :=
  .read maker 5 (.inr rfl) fun state =>
    if state == some [1,2,20,6,0,15,9,1,6,0] then
      .ask maker 4 offer rfl fun opened =>
        if opened.2 then
          .read solver 4 (.inl rfl) fun active =>
            if active == some [1,1,260,6,3333,15,77,0,0,0] then
              .ask solver 4 (.fill q) rfl fun settled =>
                if settled.2 then .read maker 4 (.inl rfl) fun _ => .done
                else .ask maker 4 .cancel rfl fun _ =>
                  .read maker 4 (.inl rfl) fun _ => .done
            else .done
        else .done
    else .done
theorem guarded (q : Nat) : uses payer (startPlan q) := by
  simp only [startPlan,uses]
  repeat' first | intro data | split | simp only [uses] | apply And.intro | trivial |
    exact Or.inl rfl | exact Or.inr (Or.inr rfl)
def transcript (policy : Policy 4) (s : Escrow.State 4) (q : Nat := 7) :=
  collect image market cfg policy s (startPlan q)
def bits (rows : List (Response 4)) := rows.filterMap bit
def views (rows : List (Response 4)) :=
  rows.filterMap fun row => match row with | .view v => v | _ => none
"""


class IntentIsolationTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeIntentIsolation")
        cls.subject = "import SoraSwap.CodeIntentIsolation\n" + _image() + SESSION

    def test_scoped_queries_and_public_and_checked_payments(self):
        check_bundle(self.subject + """
theorem limit (extra : Nat) (small : extra = 0 ∨ extra = 50) :
    capacity scale (cash extra).supply := by
  intro coin
  rcases small with rfl | rfl <;> by_cases a : coin = 10 <;> by_cases b : coin = 11 <;>
    simp [cash,till,scale,a,b,LedgerScale.limit,LedgerScale.tick] <;> decide +kernel
example {x} (ok : CodeIntentImage.Checked x) (rule : Rule 4) (q : Nat) :
    collect x.file market cfg (publicRule rule) first (startPlan q) =
      collect x.file market cfg (publicRule rule) second (startPlan q) :=
  CodeIntentIsolation.independent ok booksAgree (.inr (.inl rfl)) payers rule _ (guarded q)
example {x} (ok : CodeIntentImage.Checked x) (rule : Rule 4) (q : Nat) :
    collect x.file market cfg (precise scale rule) first (startPlan q) =
      collect x.file market cfg (precise scale rule) second (startPlan q) :=
  CodeIntentIsolation.checked ok booksAgree (.inr (.inl rfl)) payers
    (limit 0 (.inl rfl)) (limit 50 (.inr rfl)) rule _ (guarded q)
#guard first.book 5 != second.book 5 && first.book 8 != second.book 8
#guard first.ledger.supply 10 != second.ledger.supply 10 &&
    first.ledger.balance 10 3 != second.ledger.balance 10 3
#guard transcript (publicRule grant) first == transcript (publicRule grant) second
#guard transcript (precise scale grant) first == transcript (precise scale grant) second
#guard bits (transcript (publicRule grant) first) == [true,true]
#guard views (transcript (precise scale grant) second) ==
    [[1,2,20,6,0,15,9,1,6,0],[1,1,260,6,3333,15,77,0,0,0],[1,2,260,6,3333,15,77,1,7,80]]
""", ROOT / "formal")

    def test_intermediate_ledger_rule_rejects_only_the_last_leg(self):
        check_bundle(self.subject + """
-- The first two transfers see 260 in custody. The fee sees just 80.
def guardFee : Policy 4 := fun _ _ _ op l _ =>
  match op with | .fill _ => 100 < l.balance 10 1 | _ => true
example {x} (ok : CodeIntentImage.Checked x) (q : Nat) :
    collect x.file market cfg guardFee first (startPlan q) =
      collect x.file market cfg guardFee second (startPlan q) := by
  refine CodeIntentIsolation.equal (limit := fun _ => True) ok booksAgree (.inr (.inl rfl))
    payers ?_ trivial trivial _ (guarded q)
  intro s t ctx i op _ _ _ _ _ _ u v balances _ _ coin src dst amount _
  simp only [guardFee,balances.funds 10 1 (.inr (.inl rfl))]
#guard transcript guardFee first == transcript guardFee second
#guard bits (transcript guardFee first) == [true,false,true]
#guard (views (transcript guardFee second)).getLast? ==
    some [1,3,260,6,3333,15,77,0,0,0]
#guard bits (transcript (publicRule grant) second 91) == [true,false,true]
""", ROOT / "formal")

    def test_fee_recipient_credit_and_preservation_of_balance_differences(self):
        check_bundle(self.subject + """
def locked (s : Escrow.State 4) := commit image market cfg maker s 4 offer
def settle (s : Escrow.State 4) := commit image market cfg solver (locked s) 4 (.fill 7)
#guard charge image market cfg solver (locked first) 4 (.fill 7) ==
  some [⟨11,.transfer 2 0 7⟩,⟨10,.transfer 1 2 180⟩,⟨10,.transfer 1 3 80⟩]
#guard (settle first).ledger.balance 10 3 == 80 && (settle second).ledger.balance 10 3 == 130
#guard (settle first).ledger.balance 11 3 == first.ledger.balance 11 3
example {x} (ok : CodeIntentImage.Checked x) (s : Escrow.State 4) (auth : Ledger.Admit 4) :
    let active := context solver auth
    let ops := (charge x.file market cfg active s 4 (.fill 7)).getD []
    (commit x.file market cfg active s 4 (.fill 7)).ledger.balance 10 3 = s.ledger.balance 10 3 +
      if (execute x.file market cfg active s 4 (.fill 7)).isSome then
        Accounting.sumFor 10 (Ledger.credit 3) ops else 0 :=
  CodeIntentFunds.nonpayer (payer := payer) (ctx := solver) (op := .fill 7)
    ok (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) 10 3 (by unfold payer; decide)
example {x} (ok : CodeIntentImage.Checked x) (s t : Escrow.State 4) (same : Same scope s t)
    (p : Balances payer s.ledger t.ledger) (coin : Nat) (who : Fin 4) :
    let a := context solver solver.auth
    (commit x.file market cfg a s 4 (.fill 7)).ledger.balance coin who + t.ledger.balance coin who =
    (commit x.file market cfg a t 4 (.fill 7)).ledger.balance coin who + s.ledger.balance coin who := by
  have access : CodeIntentSession.within scope solver 4 (.fill 7) := rfl
  apply CodeIntentFunds.offset ok same access
  exact (CodeIntentFunds.consistent ok same access (.inr (.inl rfl)) (.inr (.inr rfl))
    p (by unfold CodeIntentFunds.Agreement; intros; rfl)).1
""", ROOT / "formal")

    def test_solver_funds_and_private_policy_are_observable_boundaries(self):
        check_bundle(self.subject + """
def short := {second with ledger := {second.ledger with
  balance := fun coin who => if coin = 11 ∧ who = 2 then 6 else second.ledger.balance coin who}}
example : ¬ Balances payer first.ledger short.ledger := by
  intro same
  have h := same.funds 11 2 (.inr (.inr rfl))
  change 90 = 6 at h
  contradiction
#guard bits (transcript (publicRule grant) short) == [true,false,true]
-- A rule reading the recipient's unrelated balance violates compatibility.
def dependent : Policy 4 := fun _ _ _ _ l _ => l.balance 10 3 == 0
#guard bits (transcript dependent first) == [true,true]
#guard bits (transcript dependent second) == [false]
def huge := {first with ledger := cash (LedgerScale.limit scale 10)}
#guard bits (transcript (precise scale grant) huge) == [false]
#guard bits (transcript (publicRule grant) huge) == [true,true]
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
