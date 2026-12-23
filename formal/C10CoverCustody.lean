/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverResponse
import SoraSwap.CustodyExamples
import SoraSwap.CodeC10ExportPrivacy

/-! Replay the signed reserve payment with synthetic signing descriptors.
The host replies, process traces and codecs are examples. -/
namespace CoverPayment
open SoraSwap
open GuestCover (observation payment seed)
open CodeC10Events (service observed)
open CodeC10Privacy (stream)
open Ledger (State Admit)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 512

def sessions : WriterCustody.Sessions users := fun _ _ _ => SoraSwap.CustodyExamples.session

def postedRow : MultiSigner.Row 2 := ⟨some (0,accepted),seed.source,payment.op⟩

variable {allow : Admit 2} {s t : State 2}

theorem posting (ok : Ledger.run allow s [payment.op] = some t) :
    MultiSigner.journal s (steps allow) = [postedRow] := by
  rw [steps,MultiSigner.journal,MultiSigner.journal,
    show (invoke allow).inv.auth = allow from rfl,show (invoke allow).inv.ops = [payment.op] from rfl,ok]
  rfl

theorem custodySite (ok : Ledger.run allow s [payment.op] = some t) :
    CodeC10Custody.Located compiled targetCalls sessions config inventory (fun _ => none)
      s (steps allow) [] postedRow [] :=
  custodySites rfl rfl (sourceAudit ok) (fun _ _ d _ _ => SoraSwap.CustodyExamples.observed d)
    [] postedRow [] (posting ok)

theorem capturedPayment (ok : Ledger.run allow s [payment.op] = some t) :
    CodeC10Custody.Recorded compiled targetCalls (run s allow) sessions [] postedRow [] := by
  have proof : CodeC10Custody.Captured compiled bundle targetCalls := custodyEvents
  unfold CodeC10Custody.Captured at proof
  exact (proof (logs := sessions) (checked ok)
    (fun _ _ d _ _ => SoraSwap.CustodyExamples.observed d)).1 [] postedRow [] (posting ok)

theorem screenedPayment (ok : Ledger.run allow s [payment.op] = some t) :
    CodeC10Privacy.Checked modelCodecs localCredentials [] [] names s (steps allow)
      (((run s allow).calls.map service).map CodePublicFrame.extra) = true := by
  unfold CodeC10Privacy.Checked
  rw [posting ok]
  change [CodeC10Privacy.Channel.publication,.frame,.combined].all (fun ch =>
    PrivateCoverage.scan modelCodecs localCredentials [sent] [] []
      (CodeC10Privacy.chunks ch (CodeC10Privacy.projected names [payment.op]
        [CodePublicFrame.extra (service observation)]))) = true
  rw [publicService]
  decide +kernel

theorem credentials (ok : Ledger.run allow s [payment.op] = some t) :
    ∀ ch, let out := stream ch [(.transfer,some (packet,packet))]
          PrivateCoverage.Protected SignedExample.sk out ∧
          PrivateRecordPrivacy.TextSafe SignedExample.sk out := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,guarded⟩ := capturedPayment ok
  intro ch
  have safe := guarded modelCodecs localCredentials [] [] names (checked ok).normal (screenedPayment ok) ch
  rw [projection ok] at safe
  exact safe

theorem privateExport (ok : Ledger.run allow s [payment.op] = some t) :
    ∀ ch, let out := stream ch [(.transfer,some (packet,packet))]
          ∀ view ∈ [out,OutputEscapes.decode out],
            ¬ List.IsInfix (KeyCustody.ending SoraSwap.CustodyExamples.record).data view ∧
            ¬ List.IsInfix (SigningBoundary.der SignedExample.sk) view := by
  intro ch out view mem
  have h := CodeC10ExportPrivacy.channels (k := 0) (q := accepted)
    (c := modelCodecs) (creds := localCredentials) (idle := []) (texts := [])
    (capturedPayment ok) rfl (checked ok).normal (screenedPayment ok) ch
  rw [projection ok] at h
  have clear := h view mem
  exact ⟨clear.2.2.2 _ SoraSwap.CustodyExamples.stored.2.1,clear.2.1⟩

theorem custodyExample :
    CodeC10Custody.Recorded compiled targetCalls (run opening authorize) sessions [] postedRow [] ∧
    ∀ ch, let out := stream ch [(.transfer,some (packet,packet))]
          PrivateCoverage.Protected SignedExample.sk out ∧
          PrivateRecordPrivacy.TextSafe SignedExample.sk out :=
  ⟨capturedPayment paid,credentials paid⟩

open Lean in
run_elab do
  for name in #[`CoverPayment.posting, `CoverPayment.custodySite, `CoverPayment.capturedPayment,
      `CoverPayment.screenedPayment, `CoverPayment.credentials, `CoverPayment.privateExport,
      `CoverPayment.custodyExample] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CoverPayment
