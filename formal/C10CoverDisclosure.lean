/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverCapture

/-! Use the full reviewed source table and byte-level journal to compute
exactly which strings the modeled payment publishes. -/
namespace CoverPayment
open SoraSwap
open GuestCover (observation payment guest seed senderId)
open CodeC10PrincipalChecks (coin user)
open CodeC10Events (observed service)
open CodeC10Exposure (domains ops)
open GuestChildren (env)
open IdentifierSamples (profile)
open Ledger (State Admit)
set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def run (s : State 2) (allow : Admit 2) :=
  (trace s allow inventory).record [host observation]

variable {s t : State 2} {allow : Admit 2}

theorem recorded (ok : Ledger.run allow s [payment.op] = some t) :
    NativeC10JournalReceipt.Observed compiled bundle names literals
      (run s allow) output.principals :=
  NativeC10ChildReceipt.observed (out := output) (sourceProof ok) GuestCover.compared

theorem checked (ok : Ledger.run allow s [payment.op] = some t) :
    CodeC10Exposure.Checked compiled bundle names literals (run s allow) :=
  NativeC10ByteReceipt.checked (CodeC10ByteAudit.checked imageCoverage)
    (NativeC10GuestReceipt.observed (NativeC10JournalReceipt.observed
      (xs := [host observation]) GuestCover.journal.1 (recorded ok) rfl))

def packet := [Identifier.text 369 senderId,Identifier.text 369 (user 18),
  Identifier.text 369 coin,"0.25","0"]

private theorem noDomains : domains [observation] = [] := by
  simp only [domains,List.map_cons,List.map_nil,List.filterMap_cons,CodeC10Exposure.domain,
    service,GuestCover.kind]
  rfl

theorem projection (ok : Ledger.run allow s [payment.op] = some t) :
    (run s allow).calls.map observed = [(.transfer,some (packet,packet))] := by
  have pred := CodeC10Exposure.predict imageCoverage (checked ok)
  have exactOps : ops (run s allow) = [payment.op] := ordered inventory observation ok
  have empty : domains (run s allow).calls = [] := noDomains
  rw [← pred,exactOps,empty]
  rfl

theorem publicPayment : observed observation = (.transfer,some (packet,packet)) :=
  (List.cons.inj (projection paid)).1

theorem publicService : service observation = (.transfer,some packet) := by
  rw [service,publicPayment,GuestCover.kind]; rfl

theorem recoveredPayment :
    CodePublicFrame.recover (CodePublicFrame.reader resolution) (service observation) =
      some payment.op := by
  have fromAccount : resolution.account (Identifier.text 369 senderId) = some 0 := sender
  have asset : resolution.asset (Identifier.text 369 coin) = some 7 := rfl
  simp only [publicService,packet,CodePublicFrame.recover,CodePublicFrame.reader,
    asset,fromAccount,recipient,bind,Option.bind_some]
  rfl

structure ReviewedPayment (allow : Admit 2) (s t : State 2) : Prop where
  signed : Signed allow s t
  routes : AssetPath.Certified bundle inventory.table
  history : SourceAudit.reconstruct inputs [(0,accepted.val)] = some [PostedHistory.batch (invoke allow)]
  source : CodeC10Exposure.Checked compiled bundle names literals (run s allow)
  ordered : ops (run s allow) = [payment.op]
  approved : CodeC10ArgumentPayment.Paid profile chain seed guest (run s allow)
    (invoke allow) approval accepted delivery
  priced : NativeC10PriceReceipt.verify profile env 1 [] [] [] [reading] chain
    (trace s allow inventory) [host observation] (some pair) = some ((pair,[]),[charge])
  visible : (run s allow).calls.map observed = [(.transfer,some (packet,packet))]
  recovered : CodePublicFrame.recover (CodePublicFrame.reader resolution) (service observation) =
    some payment.op

theorem full (ok : Ledger.run allow s [payment.op] = some t) : ReviewedPayment allow s t :=
  ⟨confirmed ok,allRoutes,reconstructPayment review ok,checked ok,ordered inventory observation ok,
    approvedPayment inventory rfl ok observation,priced GuestCover.kind inventory ok,
    projection ok,recoveredPayment⟩

theorem completeIff : ReviewedPayment allow s t ↔ Ensures allow s t :=
  ⟨fun h => h.signed.effects,fun h => full (CoverPayment.exact.mpr h)⟩

theorem examplePayment : ReviewedPayment authorize opening closing := full paid

open Lean in
run_elab do
  for name in #[`CoverPayment.completeIff, `CoverPayment.examplePayment,
      `CoverPayment.recorded, `CoverPayment.publicService, `CoverPayment.publicPayment] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CoverPayment
