/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRoutePublication
import SoraSwap.CodeRouteAuthority
import SoraSwap.SwapPostedExamples

/-!
Instantiate the image theorems at a synthetic directed venue. Exercise
the full-fill quote, both ways of selecting base input, a late refusal,
a successful retry and the two history views. No real keys or signatures
are needed for this ledger example.
-/
namespace SoraSwap.CodeRouteExamples
open CodeRouteBundle (Checked)
open CodeRouteLedger (prepare commit)
open CodeRoutePool (model)
open CodeRouteRecord (head)
open CodeRouteMirror (Snapshot readRow readHead)
open SwapContinuityExamples (opening middle before fill)
open SwapIntentExamples (amount received small)
open CodePolicy (Loaded)

def env : CodeQuoteEval.Inputs :=
  ⟨fun k => match k with
    | 0 | 12 => 0
    | 14 => 10
    | 15 => 11
    | 16 => 2
    | 18 => 900
    | _ => 717,
   fun id => id == 10 || id == 11,fun id => if id = 10 then some 2 else some 1,
   fun _ _ => 777⟩

def history : Snapshot :=
  ⟨fun c => if c = head then 41 else 713,fun _ => false,fun _ _ => none⟩

def proposed (x : Loaded) (method : CodeRouteTable.Method) (limit : Nat) :=
  prepare x.file before env (model before 900) history.state 7331 0 method amount 1 limit

def planned := CodeRouteApproval.expected before fill history.state 7331
def entry := CodeRouteApproval.record before fill 7331

def declineThird : Ledger.Admit 3 := fun _ op => decide (op.asset = 10)

theorem configured : CodeRoutePool.Snapshot before env 0 900 ∧ CodeRoutePool.Ready before env := by
  exact ⟨⟨rfl,rfl,fun b => by cases b <;> rfl,rfl⟩,rfl,rfl,rfl⟩

theorem filled : SwapExecution.execute before.pool amount small true = some (amount,received) ∧
    SwapExecution.execute before.pool amount (received+1) true = none := by decide +kernel

variable {x : Loaded} {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}

theorem quoteAndPay (image : Checked x hash dir) :
    proposed x .direct small = some ⟨received,[],[]⟩ ∧
    proposed x .base small = some planned ∧ proposed x .swap small = some planned ∧
    proposed x .swap (received+1) = none := by
  have ok := image.routes.toVerified
  have link := CodeRoutePool.model_child before 900
  have route := fun m h write limit =>
    CodeRouteLedger.prepared (m := m) (x := 1) (q := amount) (limit := limit)
      (s := history.state) (height := 7331) (depth := 0) ok image.history
      configured.1 configured.2 link h write
  unfold proposed
  rw [CodeRouteLedger.quoted ok configured.1 configured.2 link rfl,
    route .base rfl (by decide) small,route .swap rfl (by decide) small,
    route .swap rfl (by decide) (received+1),filled.1,filled.2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem retry (image : Checked x hash dir) :
    (∃ u, Ledger.run declineThird opening.ledger (planned.ops.take 2) = some u ∧
      Ledger.run declineThird u (planned.ops.drop 2) = none) ∧
    commit declineThird opening.ledger history.state (proposed x .swap small) =
      (opening.ledger,history.state) ∧
    commit SwapPostedExamples.router.inv.auth opening.ledger history.state (proposed x .swap small) =
      (middle.ledger,CodeRouteRecord.commit history.state entry) := by
  rw [(quoteAndPay image).2.2.1]
  exact ⟨⟨_,rfl,rfl⟩,rfl,rfl⟩

theorem readback (image : Checked x hash dir) :
    let final := CodeRouteMirror.written x.file history [entry]
    readRow x.file history 42 = some (.abort 14) ∧
    final.bind (readHead x.file) = some [42] ∧
    final.bind (fun s => readRow x.file s 42) = some (.returned [0,1,amount,received,small,7331]) := by
  exact ⟨(image.mirrors.bound.missing _ _).2 rfl,
    image.mirrors.bound.headAfter image.history history [entry],
    image.mirrors.bound.readBack image.history history [] [] entry⟩

end SoraSwap.CodeRouteExamples
