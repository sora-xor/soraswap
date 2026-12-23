/- SPDX-License-Identifier: Apache-2.0 -/
import C10HubStateTree
import SoraSwap.CodeC10HubTransition
import SoraSwap.N3xIntentExamples

/-! Four synthetic hub roots, three requests and eleven ordered ledger
operations. Use the reviewed approval templates with the physical
fixture's address and identifiers. The request bodies exercise approval
and quote checks without live signatures or external state. -/
namespace HubStateHistory
open SoraSwap
open HubTree (address names terms account build)
open N3xIntentExamples (opening mintedPlan burnedPlan paidPlan units ctx
  mintedLedger burnedLedger paidLedger)
open N3xExecution.Projection (Book emptyBook)
open CodeC10HubBook (Access values)
open CodeC10HubTransition (roots verify)
open StatePoint (Store Proof commitment)
open StatePrincipals (codec)
open Ledger (Op State)
open AssetPermit (Approval)
open AssetPermitExamples (network)
open CodeC10HubQuote (Quote)

def recipient := account 19

def users : MultiSigner.Directory := fun _ =>
  ⟨names.owner,fun s => if s = address then some CodeC10HubLayout.owner else none⟩

def resolver : AssetInstruction.Resolution 3 where
  account s :=
    if s = names.owner then some 0
    else if s = names.vault then some 1
    else if s = recipient then some 2
    else none
  asset s :=
    if s = names.usdt then some 10
    else if s = names.usdc then some 11
    else if s = names.kusd then some 12
    else if s = names.token then some 13
    else none
  storage := {AssetPermitExamples.resolve.storage with scale := fun _ => 0}

def access : Access 3 := ⟨fun i => i == 0,ctx.readable⟩

def adapt (a : Approval 3) (args : AssetPayload.Fields) : Approval 3 :=
  let fields := AssetPermitExamples.fields address a.ticket.method (AssetPayload.encode args)
  let body := BodyCodec.encode fun k => if k = "authority" then some names.owner else fields k
  let req := {a.ticket.request with body}
  ⟨{a.ticket with address,request := req,args},a.lines⟩

def deposit :=
  let a := N3xIntentExamples.deposit 36
  adapt a a.ticket.args
def burn := adapt N3xIntentExamples.burn N3xIntentExamples.burn.ticket.args
def claim := adapt (N3xIntentExamples.claim (.param "recipient")) [("recipient",recipient)]

def compile (a : Approval 3) :=
  AssetPermit.compile network users AssetSignatures.all resolver a

abbrev Snapshot := Store × List Proof

def snapshot (book : Book) := build address (values names terms book)

def replay (left right : Snapshot) (a : Approval 3) (l : State 3) (ops : List (Op 3))
    (result : Nat) : Option (Quote 3) :=
  verify codec (roots left.1 right.1) ⟨left.2,right.2⟩ access resolver users
    a.ticket ctx.auth l ops (units result)

def ordered : List (Op 3) :=
  [⟨10,.transfer 0 1 (units 10)⟩,⟨11,.transfer 0 1 (units 10)⟩,
   ⟨12,.transfer 0 1 (units 20)⟩,⟨13,.mint 0 (units 36)⟩,
   ⟨13,.burn 0 (units 36)⟩,⟨10,.transfer 1 0 (units 9)⟩,
   ⟨11,.transfer 1 0 (units 9)⟩,⟨12,.transfer 1 0 (units 17)⟩,
   ⟨10,.transfer 1 2 (units 1)⟩,⟨11,.transfer 1 2 (units 1)⟩,
   ⟨12,.transfer 1 2 (units 3)⟩]

def agrees (l r : State 3) :=
  [10,11,12,13].all fun k =>
    decide (l.supply k = r.supply k ∧ l.policy k = r.policy k) &&
      [0,1,2].all fun i => decide (l.balance k i = r.balance k i)

open Lean in
run_elab do
  let some s₀ := snapshot emptyBook | throwError "missing opening hub tree"
  let some s₁ := snapshot mintedPlan.book | throwError "missing funded hub tree"
  let some s₂ := snapshot burnedPlan.book | throwError "missing redeemed hub tree"
  let some s₃ := snapshot paidPlan.book | throwError "missing paid hub tree"
  unless ([s₀,s₁,s₂,s₃].map (fun s => commitment s.1)).Nodup do
    throwError "expected four distinct n3x roots"
  let some deposits := compile deposit | throwError "deposit approval failed"
  let some redemptions := compile burn | throwError "redemption approval failed"
  let some payments := compile claim | throwError "fee approval failed"
  unless deposits ++ redemptions ++ payments = ordered do
    throwError "approved n3x operation order differs"
  let some x := replay s₀ s₁ deposit opening deposits 36 | throwError "deposit proof failed"
  let some l₁ := Ledger.run ctx.auth opening x.plan.ops | throwError "deposit failed"
  let some y := replay s₁ s₂ burn l₁ redemptions 35 | throwError "redemption proof failed"
  let some l₂ := Ledger.run ctx.auth l₁ y.plan.ops | throwError "redemption failed"
  let some z := replay s₂ s₃ claim l₂ payments 5 | throwError "fee proof failed"
  let some l₃ := Ledger.run ctx.auth l₂ z.plan.ops | throwError "fee payout failed"
  unless x.plan.ops ++ y.plan.ops ++ z.plan.ops = ordered ∧
      agrees l₁ mintedLedger ∧ agrees l₂ burnedLedger ∧ agrees l₃ paidLedger do
    throwError "n3x replay differs from the three expected ledger states"
  unless (replay s₀ s₂ deposit opening deposits 36).isNone do
    throwError "deposit accepted a valid redemption root as its closing state"
  let a::b::tail := deposits | throwError "missing deposit transfers"
  unless (replay s₀ s₁ deposit opening (b::a::tail) 36).isNone do
    throwError "deposit accepted swapped collateral transfers"
  unless (replay s₁ s₂ burn l₁ redemptions 36).isNone do
    throwError "redemption accepted the gross burn as its net result"
  unless (replay s₃ s₃ claim l₃ payments 5).isNone do
    throwError "stale claim survived the reserve reset"
  unless (replay (s₃.1,s₂.2) s₃ claim l₂ payments 5).isNone do
    throwError "opening proofs from before payout passed against the paid root"

end HubStateHistory
