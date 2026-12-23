/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingHistory

/-!
Small admission examples. The deliberately unbacked state isolates the
burn supply check from the source balance check.
-/
namespace SoraSwap.FundingExamples
open FundingLedger (check required)
open FundingAdmission (accept post)
open Ledger (State Op Admit)
open FundingPlan (total)
open FundingPeak (Failure)

def allow : Admit 3 := fun _ _ => true

def opening (q : Nat) : State 3 where
  policy a := if a = 7 then .unlimited else .absent
  supply a := if a = 7 then q else 0
  balance a i := if a = 7 ∧ i = 0 then q else 0

def cycle : List (Op 3) :=
  [⟨8,.registerOnce⟩,⟨8,.mint 0 3⟩,⟨8,.transfer 0 1 3⟩,⟨8,.burn 1 3⟩]

theorem lifecycle :
    check (opening 0) cycle = true ∧ accept allow (opening 0) cycle = true ∧
    (post allow (opening 0) cycle).supply 8 = 0 ∧
    (post allow (opening 0) cycle).balance 8 0 = 0 ∧
    (post allow (opening 0) cycle).balance 8 1 = 0 ∧
    (post allow (opening 0) cycle).policy 8 = .closed ∧
    check (opening 0) (cycle ++ [⟨8,.mint 2 1⟩]) = true ∧
    accept allow (opening 0) (cycle ++ [⟨8,.mint 2 1⟩]) = false := by
  decide +kernel

theorem rollback :
    Ledger.commit allow (opening 0) (cycle ++ [⟨8,.mint 2 1⟩]) = opening 0 := by
  rw [FundingAdmission.atomic,post,lifecycle.2.2.2.2.2.2.2]; rfl

def self : Op 3 := ⟨7,.transfer 0 0 3⟩
def send : Op 3 := ⟨7,.transfer 0 1 3⟩
def refund : Op 3 := ⟨7,.transfer 1 0 3⟩

theorem chronological :
    required [self] (.balance 7 0) = 3 ∧
    required [self,self] (.balance 7 0) = 3 ∧
    required [send,send,refund] (.balance 7 0) = 6 ∧
    required [send,refund,send] (.balance 7 0) = 3 ∧
    check (opening 3) [send,send,refund] = false ∧
    check (opening 3) [send,refund,send] = true ∧
    accept allow (opening 3) [send,refund,send] = true := by
  decide +kernel

theorem repeated :
    Failure (FundingLedger.change (.balance 7 0)) 5 [send,send,refund] [send] send [refund] := by
  exact ⟨rfl,by decide +kernel,by decide +kernel⟩

theorem burn :
    let bad := { opening 3 with supply := fun _ => 2 }
    let xs : List (Op 3) := [⟨7,.burn 0 3⟩]
    required xs (.supply 7) = 3 ∧ required xs (.balance 7 0) = 3 ∧
    check bad xs = false ∧ accept allow (opening 3) xs = true := by
  decide +kernel

def route := Flows.route 7 8 (0 : Fin 3) 1 2 5 3

theorem router :
    required route (.balance 7 0) = 5 ∧ required route (.balance 8 2) = 3 ∧
    required route (.balance 7 1) = 0 ∧ required route (.balance 8 1) = 0 ∧
    required route (.supply 7) = 0 ∧ required route (.supply 8) = 0 ∧
    required route.reverse (.balance 8 1) = 3 := by
  decide +kernel

end SoraSwap.FundingExamples
