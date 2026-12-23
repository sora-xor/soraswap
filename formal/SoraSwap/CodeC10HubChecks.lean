/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HubReceipt
import SoraSwap.N3xIntentExamples

/-! Kernel examples on the scalar projection. Physical KRV1, guest
return and point-proof tests are checked separately. -/
namespace SoraSwap.CodeC10HubChecks
open N3xIntentExamples (opening mintedLedger burnedLedger paidLedger units ctx
  deposit burn claim mintedPlan burnedPlan paidPlan)
open N3xExecution.Projection (Book emptyBook)
open AssetPermitExamples (resolve users)
open CodeC10HubBook (Access Names Terms values)
open CodeC10HubQuote (check Quote matched posted)
open Ledger (State Op)

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 512

def names : Names := ⟨"alice","base","quote","third","hub","vault"⟩
def rates : Terms := ⟨1000,1000,2500,2500,5000⟩
def rows (s : Book) := values names rates s
def resolver : AssetInstruction.Resolution 3 :=
  {resolve with
    asset := fun x => if x = "third" then some 12 else if x = "hub" then some 13 else resolve.asset x
    storage := {resolve.storage with scale := fun _ => 0}}

def permission : Access 3 := ⟨fun i => i == 0,ctx.readable⟩

def apply (a : AssetPermit.Approval 3) (l : State 3) (before after : Book)
    (ops : List (Op 3)) (net : Nat) :=
  check resolver users a.ticket permission ctx.auth l (rows before) ops (units net) (rows after)

def issue := apply (deposit 36) opening emptyBook mintedPlan.book mintedPlan.ops 36
def redeem := apply burn mintedLedger mintedPlan.book burnedPlan.book burnedPlan.ops 35
def collect := apply (claim (.param "recipient")) burnedLedger burnedPlan.book
  paidPlan.book paidPlan.ops 5

theorem accepted : issue.isSome ∧ redeem.isSome ∧ collect.isSome := by decide +kernel

theorem settled :
    ∃ x y z, issue = some x ∧ redeem = some y ∧ collect = some z ∧
    CodeC10HubQuote.Posted x opening mintedLedger (rows mintedPlan.book) ∧
    CodeC10HubQuote.Posted y mintedLedger burnedLedger (rows burnedPlan.book) ∧
    CodeC10HubQuote.Posted z burnedLedger paidLedger (rows paidPlan.book) := by
  obtain ⟨a,b,c⟩ := accepted
  obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp a
  obtain ⟨y,k⟩ := Option.isSome_iff_exists.mp b
  obtain ⟨z,j⟩ := Option.isSome_iff_exists.mp c
  unfold issue apply at h
  unfold redeem apply at k
  unfold collect apply at j
  exact ⟨x,y,z,h,k,j,posted (matched h) rfl,posted (matched k) rfl,posted (matched j) rfl⟩

theorem rejected :
    (apply (deposit 36) opening emptyBook mintedPlan.book mintedPlan.ops.reverse 36).isSome = false ∧
    (apply (deposit 36) opening emptyBook mintedPlan.book mintedPlan.ops 37).isSome = false ∧
    (apply burn mintedLedger mintedPlan.book mintedPlan.book burnedPlan.ops 35).isSome = false ∧
    (apply burn mintedLedger mintedPlan.book burnedPlan.book burnedPlan.ops.tail 35).isSome = false ∧
    (apply (claim (.param "recipient")) paidLedger paidPlan.book paidPlan.book
      paidPlan.ops 5).isSome = false := by decide +kernel

def short : State 3 :=
  {mintedLedger with balance := fun coin i =>
    if coin = 11 ∧ i = 1 then units 9 else mintedLedger.balance coin i}

theorem custody :
    (apply burn short mintedPlan.book burnedPlan.book burnedPlan.ops 35).isSome = false ∧
    (apply burn {mintedLedger with supply := fun _ => 0} mintedPlan.book burnedPlan.book
      burnedPlan.ops 35).isSome = false ∧
    (apply burn mintedLedger {mintedPlan.book with mintFees := 0} burnedPlan.book
      burnedPlan.ops 35).isSome = false := by decide +kernel

end SoraSwap.CodeC10HubChecks
