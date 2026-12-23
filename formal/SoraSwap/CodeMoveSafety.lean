/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveRelease
import SoraSwap.CodeMoveJournal

/-!
For one committed payment protect both the charged profile and the
earliest releasing profile. The receipt and signer proofs share a
single operation, request, delivery and history, including aliases.
-/
namespace SoraSwap.CodeMoveSafety
open CodeMoveSpec (Call Host)
open CodeMoveJournal (recorded Compatible)
open CodeMoveRelease (Chunks release)
open CodePolicy (Loaded)
open CodeRoutePublication (Safe)
open MultiSigner (Step Row events)
open SignerTimeline (Population)
open Ledger (Admit State)
open SigningFiles (Bytes)

variable {n : Nat} {p : Population} {files : List Loaded} {d : PostedHistory.Policy n}
  {xs l rest : List (Step p n)} {before after : List (Row n)} {r : Row n}
  {x : MultiSigner.Call n} {left right : List (Ledger.Op n)} {s u v t : State n}
  {a : AssetPermit.Approval n} {req : CanonicalRequest.Accepted} {j : Nat}
  {delivery : BrowserSubmission.Delivery (p.context j)}

def Protected (files : List Loaded) (auth : Admit n) (u v : State n) (xs : List (Step p n))
    (k j : Nat) (delivery : BrowserSubmission.Delivery (p.context j))
    (h : Host) (c : Call n) :=
  CodeMoveBatch.run files auth h u [c] = some v ∧
  ∀ render prior later codecs creds idle texts chunks,
    release files auth h u [c] render prior later codecs creds (events xs) idle texts = some chunks →
    let raw := (chunks.map Prod.snd).flatten
    chunks = prior ++ render (CodeMoveReceipt.projected h c) ++ later ∧
    Safe p k codecs texts raw ∧ Safe p j codecs texts raw ∧
    (∀ i, CredentialBinding.Uses (events xs) i ∨ i ∈ idle → Safe p i codecs texts raw) ∧
    ∀ (decode : Bytes → Option String) prod first second key user out,
      KeyContinuity.Loaded decode prod first second key delivery →
      KeyContinuity.SameClock first second → KeyContinuity.Published user key out →
      creds.privateKey = decode first.raw →
      SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey key) = some (p.secret k) ∧
      PrivateRecordPrivacy.TextSafe (p.secret k) raw ∧
      ∀ stream ∈ [raw,OutputEscapes.decode raw],
        ¬ List.IsInfix (KeyContinuity.written out) stream ∧
        ¬ List.IsInfix (SigningBoundary.der (p.secret k)) stream

theorem paid (ok : CodeMoveImage.Bundle files)
    (receipt : WriterReceipt.Receipt d s xs before r after l x rest left right u v t a req)
    (early : SharedSafety.Earliest l a.ticket.key req j delivery)
    (signed : WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery)
    {c : Call n} {h : Host} (same : recorded c = r.op) (positive : 0 < c.quantity)
    (matchHost : Compatible h c) : Protected files x.inv.auth u v xs a.ticket.key j delivery h c := by
  have send := (CodeMoveJournal.matches_call ok h c positive).mpr matchHost
  rw [same] at send
  have active (id : Nat) (msg : BrowserSubmission.Event (p.context id))
      (used : SignerTimeline.Event.send id msg ∈ events l) : CredentialBinding.Uses (events xs) id := by
    left
    refine ⟨msg,?_⟩
    rw [receipt.history]
    simpa [events] using Or.inl (b := SignerTimeline.Event.send id msg ∈ events rest) used
  obtain ⟨browser,_,sent,_⟩ := receipt.browser
  obtain ⟨earlier,later,cut,_⟩ := early.2
  have first := active j (.browser delivery) (by rw [cut]; simp)
  have charged := active a.ticket.key (.browser browser) sent
  constructor
  · simp [CodeMoveBatch.run,CodeMoveBatch.collect,send,Ledger.run,receipt.step]
  intro render prior later codecs creds idle texts chunks published
  have all := (CodeMoveRelease.protected_output ok published).2
  refine ⟨?_,all _ (.inl charged),all _ (.inl first),all,?_⟩
  · have eq := ((CodeMoveRelease.released ok).mp published).1
    cases e : CodeMoveLedger.step x.inv.auth h u c <;>
      simpa [CodeMoveHistory.reports,e] using eq
  · intro decode prod left right key user out loaded clock written source
    exact CodeMoveRelease.writer_key ok published signed loaded clock written source

end SoraSwap.CodeMoveSafety
