/- SPDX-License-Identifier: Apache-2.0 -/
import NativePermits
import SoraSwap.BrowserExample

/-!
Reuse the synthetic browser estimate and signing tools with a canonical
Ed25519 authority on discriminant 369. The tool observes the new UTF-8
body in its HTTP message. The simulated tool returns a valid test
signature over this message. No network or ledger is involved.
-/
namespace SoraSwap.NativeOwnerDelivery

open BrowserExample (context selector endpoint flags concrete)
open BrowserSubmission (Input Preparation Delivery)
open SignedExample (sk pk blake sha network tool payload transaction inner sig)
open DetachedSigning.Projection (Wire digest parts submit)
open RequestSigning.Projection (request build)
open SignerCommitment.Projection (ed)

def account := Authority.Projection.authority 369 SignedExample.pk

private theorem present (chain : UInt16) (key : SigningBoundary.Seed) :
    Authority.Projection.authority chain key ≠ "" := by
  intro empty
  have size := congrArg (fun text : String => text.toList.length) empty
  simp only [Authority.Projection.authority, I105.Projection.render, String.toList_ofList,
    List.length_append] at size
  have := (I105Readings.sentinel_size chain).1
  change _ = 0 at size
  omega

def raw : Privacy.Draft :=
  { BrowserExample.raw with
    scope := { BrowserExample.raw.scope with caller := .browser (some account), account := account }
    initialAccount := account
    outbound := account }

def prep : Preparation := { BrowserExample.prep with raw := raw }

theorem scope : prep.draft.scope.Bound :=
  ⟨rfl, rfl, rfl, present 369 pk, SignedExample.network_present, rfl, Or.inr rfl⟩

theorem reached : Privacy.reaches (Privacy.passed (digest blake) prep.draft)
    .sign Privacy.Source.stages := by
  refine (Privacy.reaches_signing ..).mpr
    ⟨?_, SignedExample.transaction_size, ?_, ?_, by decide, rfl, by decide,
      scope, by decide, rfl, rfl⟩
  · simp only [prep, Preparation.draft, CallBudget.checkedDraft, Bool.and_eq_true]
    exact ⟨⟨rfl, decide_eq_true ⟨rfl, rfl, by decide, rfl⟩⟩, BrowserExample.fee_ok⟩
  · dsimp only [prep,Preparation.draft,CallBudget.checkedDraft,raw,BrowserExample.raw,
      SignedExample.draft,transaction]
  · exact decide_eq_true BrowserExample.estimate

def exchange : Protocol.Exchange (digest blake) :=
  { BrowserExample.exchange with
    draft := prep.draft
    selected := account
    reached := reached
    native := by
      intro _
      change Privacy.Source.intentChecks payload.length account account SignedExample.call.network
        SignedExample.call.network SignedExample.artifactHash SignedExample.artifactHash
        SignedExample.argumentDigest SignedExample.argumentDigest payload payload (digest blake payload) transaction true true = true
      have lower : 0 < payload.length := by decide
      have size : payload.length ≤ 2097152 := by decide
      have upper : payload.length ≤ 16777216 := by decide
      simp [Privacy.Source.intentChecks, transaction, size, lower, upper] }

def make (http : SigningResult.Projection.RunTool) : Input context :=
  { BrowserExample.make http flags with
    prep := prep
    native := fun _ _ => ⟨exchange, rfl⟩ }

def outer : SigningFiles.Bytes :=
  [0x7f, 0x4c, 0xdf, 0x90, 0xfa, 0x7a, 0xd9, 0xfa,
   0x4e, 0xd6, 0xcf, 0xeb, 0xb3, 0xde, 0x5e, 0xe1,
   0x6e, 0x4c, 0x82, 0x71, 0x5d, 0xe6, 0x8d, 0xa2,
   0x05, 0xe5, 0x18, 0x5f, 0x52, 0x30, 0xfb, 0x95,
   0xab, 0xbe, 0x3f, 0xef, 0x93, 0x56, 0xca, 0x6d,
   0x45, 0x91, 0x00, 0xa6, 0x7c, 0xa4, 0x38, 0xa9,
   0x74, 0x3b, 0xc5, 0x4f, 0x36, 0x35, 0x60, 0xa7,
   0x5c, 0xa4, 0x5e, 0x61, 0x5f, 0xcf, 0x60, 0x0c]

def call := (make (tool [] outer)).call
def submitted := Submission.assemble (parts call sig)
def body := BodyCodec.encode submitted
def httpMessage := CanonicalRequest.signed sha
  (request network (DetachedSigning.Projection.target call body))
def input : Input context := make (tool httpMessage outer)
def wire : Wire :=
  ⟨submitted, body, RequestSigning.fields pk outer (DetachedSigning.Projection.target call body)⟩

theorem headers_ok : build sha (tool httpMessage outer) call.network call.secret call.pub
    (DetachedSigning.Projection.target call body) = some wire.headers := by
  refine RequestSigning.build_iff.mpr
    ⟨httpMessage, sk, pk, outer, [], [], [], ?_, SigningKeys.parse_encode ..,
      SigningKeys.parse_encode .., ?_, by simp [outer], ?_, by decide, rfl⟩
  · unfold RequestSigning.Projection.message
    rw [show RequestSigning.Projection.network call.network = some network from
      RequestSigning.network_iff.mpr rfl]
    rfl
  · simp [tool]
  · simp [tool]

theorem submitted_ok : submit context.blake context.sha context.json input.tx input.http
    input.call = some wire := by
  rw [show input.call = call from rfl, concrete.json]
  unfold submit
  refine Option.bind_eq_some_iff.mpr ⟨_, SignedExample.prepared, ?_⟩
  refine Option.bind_eq_some_iff.mpr
    ⟨sig, congrArg Except.toOption SignedExample.transaction_ok, ?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, headers_ok, rfl⟩

theorem destination : input.attempt.destination = some endpoint := by
  refine MutationConsent.key_iff.mpr ⟨?_, reached⟩
  refine ⟨⟨some account, rfl⟩, .inr ⟨rfl, ?_⟩, ?_, scope, ?_⟩
  · intro cfg h
    have same : endpoint = cfg := Option.some.inj h
    rw [same]
  · change "testnet" ≠ ""
    decide
  · change MutationConsent.Consent flags "testnet"
    exact ⟨fun eq => (by contradiction), fun _ => rfl⟩

theorem recorded : BrowserSignatures.record input.attempt = some exchange := by
  unfold BrowserSignatures.record
  split
  · rename_i missing
    rw [destination] at missing
    contradiction
  · rfl

theorem success : input.send = some (exchange, wire) :=
  (Input.send_iff ..).mpr
    ⟨recorded, ⟨(Privacy.reaches_submission ..).mpr
      ⟨reached, rfl, rfl, rfl, by decide⟩, rfl⟩, submitted_ok⟩

def delivery : Delivery BrowserExample.context :=
  BodyCodec.delivery concrete success
    ⟨BrowserExample.fragments.payload, BrowserExample.fragments.fee⟩

theorem account_eq : delivery.input.prep.raw.scope.account = account := rfl

theorem target : delivery.prep.stable.target = BrowserExample.selector := rfl

theorem controller :
    SigningKeys.Projection.parse .verification delivery.input.pub = some SignedExample.pk :=
  delivery.input.controller

def loader : SignerDiagnostics.Flags := ⟨"fixture", false, false, false, none⟩

theorem loaded :
    Authority.Projection.readBinding delivery.input.pub 369 loader (.finished 0 [account] "") =
      .ok (some delivery.input.prep.raw.scope.account, []) :=
  Authority.load_exact (chain := 369) loader [] "" rfl controller (.inl rfl)

theorem exact_authority : Authority.Exact delivery 369 369 (some (ed SignedExample.pk)) := by
  refine Authority.from_loader (p := loader) rfl loaded ?_
  change true = SignerCommitment.Projection.binds AccountHeader.blake
    (I105Readings.Projection.decode 369 (Authority.Projection.authority 369 pk)) (some (ed pk))
  rw [Authority.matching]
  rfl

end SoraSwap.NativeOwnerDelivery

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeOwnerDelivery.success, `SoraSwap.NativeOwnerDelivery.delivery,
      `SoraSwap.NativeOwnerDelivery.account_eq, `SoraSwap.NativeOwnerDelivery.target,
      `SoraSwap.NativeOwnerDelivery.controller, `SoraSwap.NativeOwnerDelivery.loaded,
      `SoraSwap.NativeOwnerDelivery.exact_authority] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked canonical chain-369 authority in the synthetic browser delivery"
