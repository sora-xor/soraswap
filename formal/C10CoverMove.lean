/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverOutput
import C10Publication

/-!
Replay the approved cover funding example with a synthetic point store.
Use the signed contract address as the namespace and the invocation's
own asset resolver. No choice of unobserved defaults changes the payment.
-/
namespace CoverPayment
open SoraSwap
open GuestCover (observation payment)
open GuestPrincipal (quantity)
open CodeC10MoveEvidence (Data openRow Realizes)
open CodeMoveStorage (Snapshot)
open CodeMoveJournal (recover)
open CodeC10MoveOpening (check)
open CodeMoveSpec (Call)
open StatePoint (Store)
open StatePrincipals (codec assetRaw)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 512

def transfer : Call 2 := ⟨.cover,0,1,7,quantity,"",0⟩
def settlementKey := StateCell.base ticket.address "CoverSettlementAsset"
def settlementDb : Store := some (.entry settlementKey assetRaw)
def settlementPoint := StateOpening.prove settlementKey settlementDb
def snapshot : Snapshot :=
  ⟨codec,fun _ => ticket.address,StatePoint.read settlementDb,resolution.asset,fun _ => none⟩
def evidence : Data := ⟨"",snapshot,StatePoint.commitment settlementDb,[],[settlementPoint]⟩

theorem instruction :
    CodeC10Receipt.Witness inputs ticket 0 observation.card site binding payment.op :=
  ⟨matched,writer.1,writer.2,by decide +kernel,by decide +kernel,GuestCover.kind,predicted⟩

theorem recoveredCall (f : SourceScope.Defaults 2) :
    recover (CodeScoped.isolate inputs ticket f) ticket 0 binding .cover "" 0 = some transfer := by
  have valid := (checked paid).valid observation List.mem_cons_self
  have live : 0 < (inputs.model.word ticket).length := by
    change 0 < (model.word ticket).length
    rw [word]; decide
  exact CodeC10MoveJournal.recovered (src := 0) (dst := 1) (a := 7) (q := quantity)
    instruction (CodeC10Entry.member.mp valid.record).1 live .cover "" 0 f

theorem typedSettlement :
    CodeMoveStorage.read snapshot .cover "" = some transfer.asset := by decide +kernel

theorem acceptsPoint :
    StateJournal.accepts evidence.root evidence.points
      (CodeMoveOpening.journal snapshot [] transfer) = true := by decide +kernel

theorem distinctFrames : ¬ StateJournal.ConflictAt settlementDb evidence.points := by
  simp only [StateJournal.ConflictAt,evidence,List.mem_singleton,exists_eq_left]
  unfold StateRoot.Conflict
  decide +kernel

theorem exactTransfer : check compiled snapshot transfer evidence.root [] evidence.points = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(CodeC10MoveOpening.exact_check movePrograms).mpr ⟨by decide,?_⟩,acceptsPoint⟩
  exact show transfer.source ≠ transfer.destination ∧
    CodeMoveStorage.read snapshot .cover "" = some transfer.asset from ⟨by decide,typedSettlement⟩

theorem constructed : CodeC10MoveEvidence.build observation.card.name evidence.market payment.op =
    some transfer := by decide +kernel

theorem compiledPayment :
    openRow compiled observation.card.name payment.op evidence = some transfer := by
  have yes : check compiled evidence.state transfer evidence.root evidence.prior evidence.points =
      true := exactTransfer
  simp [openRow,constructed,yes,guard]

theorem rejectedProof :
    openRow compiled observation.card.name payment.op {evidence with points := []} = none := by
  have lost : StateJournal.accepts evidence.root [] (CodeMoveOpening.journal snapshot [] transfer) =
      false := by decide +kernel
  rw [openRow]
  change (CodeC10MoveEvidence.build observation.card.name evidence.market payment.op >>= _) = _
  rw [constructed]
  have no : check compiled snapshot transfer evidence.root [] [] = false := by simp [check,lost]
  simp [evidence] at no ⊢
  simp [no,guard]

theorem replayed (s t : Ledger.State 2) (allow : Ledger.Admit 2)
    (ok : Ledger.run allow s [payment.op] = some t) :
    ReviewedPayment allow s t ∧
    CodeC10IntervalOutput.Protected IdentifierSamples.profile chain GuestCover.guest
      (run s allow) [] ticket modelCodecs localCredentials [] [] ["amount"]
      (ClientEcho.utf8 "0") (ClientEcho.utf8 "K") shown ∧
    CodeC10MoveJournal.Image observation.image .cover ∧
    (∀ f, recover (CodeScoped.isolate inputs ticket f) ticket 0 binding .cover "" 0 = some transfer) ∧
    openRow compiled observation.card.name payment.op evidence = some transfer ∧
    Realizes compiled evidence transfer settlementDb allow payment.op s t := by
  have step : Ledger.step allow s payment.op = some t := by
    rw [Ledger.run] at ok
    cases h : Ledger.step allow s payment.op <;> simp [h,Ledger.run] at ok ⊢
    exact ok
  have valid := (checked ok).valid observation List.mem_cons_self
  have image : CodeC10MoveJournal.Image observation.image .cover :=
    movePrograms.special.all .cover (by decide) observation.image valid.file
      ((CodeC10Entry.member.mp valid.record).2.symm.trans rfl)
  exact ⟨full ok,protectedResponse ok,image,recoveredCall,compiledPayment,
    CodeC10MoveEvidence.realizes movePrograms (by decide : StatePoint.size settlementDb < 2^64)
      distinctFrames rfl exactTransfer step⟩

theorem funded : Realizes compiled evidence transfer settlementDb authorize payment.op opening closing :=
  (replayed opening closing authorize paid).2.2.2.2.2

open Lean in
run_elab do
  for name in #[`CoverPayment.replayed, `CoverPayment.funded, `CoverPayment.rejectedProof] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"

end CoverPayment

