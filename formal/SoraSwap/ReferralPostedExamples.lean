/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ReferralPosted
import SoraSwap.PostedExamples

/-!
The child receives three whole units from five at 65 percent. The parent
receives the remaining two. The treasury starts with an unrelated unit.
-/
namespace SoraSwap.ReferralPostedExamples
open AssetPermitExamples (approve instantiate)
open PostedExamples (Item allow call selected)
open ReferralPosted (Manager Route Ready step)
open ReferralExecution (Config Registry applyCall)
open MultiSigner (Step)
open PostedHistory (batch scan posted lookup)
open SignerTimeline (Population)

set_option exponentiation.threshold 512

def unit := 10 ^ 28
def cfg : Config 3 := ⟨10,1,3 * unit,6500,3500,unit⟩
def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 then .closed else .absent,
   fun a => if a = 10 then 6 * unit else 0,
   fun a i => if a ≠ 10 then 0 else if i = 0 then 5 * unit else if i = 1 then unit else 0⟩

def identify (raw : String) : Option (Fin 2) :=
  if raw = "child" then some 0 else if raw = "parent" then some 1 else none
def name (j : Fin 2) := if j = 0 then "child" else "parent"
def manager : Manager 3 2 :=
  ⟨"referral.registry",cfg,unit,identify,name,by
    intro raw j eq
    unfold identify at eq
    split at eq
    · cases eq; exact Eq.symm (by assumption)
    · split at eq
      · cases eq; exact Eq.symm (by assumption)
      · contradiction,fun _ => true⟩

def blank := ReferralExecution.initial opening 2
def bound := applyCall cfg allow blank 1 2 (.bind none)
def start := applyCall cfg allow bound 0 0 (.bind (some 1))
def funded := applyCall cfg allow start 0 0 (.accrue (5 * unit) true)
def paid := applyCall cfg allow funded 0 0 .claim

theorem ready : Ready manager start := by
  have valid : ReferralExecution.valid cfg := by unfold ReferralExecution.valid; decide +kernel
  have backed : Ledger.Backed opening := by
    intro a
    by_cases hit : a = 10
    · subst a; decide +kernel
    · simp [opening,hit]; rfl
  have safe : ReferralExecution.Sound cfg unit blank := ReferralExecution.started 2 backed
  have calls : ReferralExecution.History cfg blank start :=
    (.next (.next .start allow 1 2 (.bind none)) allow 0 0 (.bind (some 1)))
  exact ⟨valid,(ReferralExecution.accounting valid safe calls).1⟩

def accrue : Item :=
  ⟨approve "referral.registry" "accrue" Route.accrue.signature.params [("member","child"),("amount","5")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "amount")],
   [⟨10,.transfer 0 1 (5 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def claim : Item :=
  ⟨approve "referral.registry" "claim" Route.claim.signature.params [("member","child")]
    [.transfer (.fixed 10) (.fixed 1) .authority (.quoted (3 * unit))],
   [⟨10,.transfer 1 0 (3 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
   by rw [instantiate] <;> decide +kernel⟩

def policy := PostedExamples.policy [accrue,claim]
def fund := call accrue
def pay := call claim

theorem picked :
    lookup policy (batch fund) = some accrue.approval ∧ lookup policy (batch pay) = some claim.approval := by
  have distinct : (policy.approvals.map PostedExamples.method).Nodup := by decide +kernel
  exact ⟨selected distinct (.head _),selected distinct (.tail _ (.head _))⟩

theorem moves :
    step policy manager start (batch fund) = some funded ∧
    step policy manager funded (batch pay) = some paid ∧
    step policy manager paid (batch pay) = none ∧
    step policy {manager with definitionFound := fun _ => false} start (batch fund) = none ∧
    step policy {manager with config := {cfg with threshold := 4 * unit}} funded (batch pay) = none := by
  have amt : ReferralPosted.read manager accrue.approval.ticket .accrue =
      some (0,.accrue (5 * unit) true) := rfl
  have route : ReferralPosted.route (batch fund).name = some .accrue := rfl
  simp only [step,picked.1,picked.2,route,amt,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def history (p : Population) : List (Step p 3) := [.invoke fund,.invoke pay]

theorem replay (p : Population) :
    scan (step policy manager) start (posted start.ledger (history p)) = some paid ∧
    MultiSigner.ledger opening (history p) = paid.ledger := by
  have list : posted start.ledger (history p) = [batch fund,batch pay] := rfl
  refine ⟨?_,rfl⟩
  simp only [list,scan,moves.1,moves.2.1,Option.bind_some]

theorem checked (p : Population) :
    ReferralPosted.Checked policy manager start (history p) paid :=
  ReferralPosted.verified ready (replay p).1

theorem amounts :
    (funded.book 0).pending = 3 * unit ∧ (funded.book 1).pending = 2 * unit ∧
    (paid.book 0).pending = 0 ∧ (paid.book 0).paid = 3 * unit ∧ (paid.book 0).count = 1 ∧
    (paid.book 1).pending = 2 * unit ∧ paid.ledger.balance 10 1 = 3 * unit ∧
    paid.ledger.balance 10 0 = 3 * unit ∧ paid.ledger.supply 10 = 6 * unit :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem duplicate (p : Population) :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy manager) start (posted start.ledger (history p ++ [.invoke pay])) = none := by
  have list : posted start.ledger (history p ++ [.invoke pay]) = [batch fund,batch pay,batch pay] := rfl
  refine ⟨rfl,?_⟩
  simp only [list,scan,moves.1,moves.2.1,moves.2.2.1,Option.bind_some,Option.bind_none]

end SoraSwap.ReferralPostedExamples
