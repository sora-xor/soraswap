/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeApproval
import SoraSwap.CodeBridgePrivacy
import SoraSwap.CodeRoutePublication

/-!
Validate the entire rendered stream, including adjacent bytes. Couple
both credentials to the same approved call, even when profiles share a key.
The theorem requires coverage of the actual output and sensitive tokens.
-/
namespace SoraSwap.CodeBridgeRelease
open CodePolicy (Loaded)
open CodeBridgeSelect (Encoding)
open CodeBridgeReceipt (report Receipt)
open CodeRoutePublication (Safe)
open SignerTimeline (Population)
open MultiSigner (Step Row events)
open BridgePosted (Manager Applied Route)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)

abbrev Chunks := List (Bool × Bytes)

variable {n : Nat} {p : Population}

def release (f : CodeImage.File) (z : Encoding) (cfg : Manager n) (b : BridgePosted.State n)
    (actor : Fin n) (op : BridgePosted.Action n) (render : Receipt n → Chunks)
    (prior later : Chunks) (c : Codecs) (creds : Credentials)
    (es : List (SignerTimeline.Event p)) (idle : List Nat) (texts : List String) : Option Chunks := do
  let row ← report f z cfg b actor op
  let all := prior ++ render row ++ later
  guard (PrivateCoverage.scan c creds es idle texts all)
  return all

variable {g : Loaded} {cfg : Manager n} {z : Encoding} {b : BridgePosted.State n}
  {actor : Fin n} {op : BridgePosted.Action n} {render : Receipt n → Chunks}
  {prior later chunks : Chunks} {c : Codecs} {creds : Credentials}
  {idle : List Nat} {texts : List String} {es : List (SignerTimeline.Event p)}

theorem emitted :
    release g.file z cfg b actor op render prior later c creds es idle texts = some chunks ↔
      (∃ row, report g.file z cfg b actor op = some row ∧ chunks = prior ++ render row ++ later) ∧
      PrivateCoverage.scan c creds es idle texts chunks = true := by
  have reject : (failure : Option Unit) = none := rfl
  cases read : report g.file z cfg b actor op with
  | none => simp [release,read]
  | some row =>
    by_cases pass : PrivateCoverage.scan c creds es idle texts (prior ++ render row ++ later) = true
    · simp [release,guard,read]
      grind
    · simp [release,guard,read,reject]
      grind

theorem covers
    (published : release g.file z cfg b actor op render prior later c creds es idle texts =
      some chunks) :
    PrivateCoverage.Complete c creds es idle texts ∧
      ∀ i, CredentialBinding.Uses es i ∨ i ∈ idle →
        Safe p i c texts (chunks.map Prod.snd).flatten := by
  have pass := (emitted.mp published).2
  exact ⟨(PrivateCoverage.scan_iff.mp pass).1,fun _ used =>
    ⟨PrivateCoverage.signer pass used,PrivateCoverage.signer_text pass used,
      fun _ hit _ live choices => PrivateCoverage.sensitive pass hit live choices⟩⟩

variable {d : PostedHistory.Policy n} {xs l rest : List (Step p n)}
  {before after : List (Row n)} {r : Row n} {x : MultiSigner.Call n}
  {left right : List (Ledger.Op n)} {s u v t : Ledger.State n}
  {a : AssetPermit.Approval n} {req : CanonicalRequest.Accepted} {j : Nat}
  {delivery : BrowserSubmission.Delivery (p.context j)}
  {manager : Manager n} {pre post : BridgePosted.State n} {route : Route}

def result (s : BridgePosted.State n) : BridgePosted.Action n → Option Nat
  | .register .. => none
  | .relay e => CodeBridgePlan.result s.cash e

theorem approved (app : Applied d manager pre x post a route actor op) :
    CodeBridgeReceipt.expected manager pre actor op = some (x.inv.ops,result pre op) := by
  cases op with
  | register k coin h d =>
    obtain ⟨_,away,pos,_,ops,_⟩ := app.registered
    obtain ⟨on,fresh,valid,lo,hi,_⟩ := app.listed
    simp [CodeBridgeReceipt.expected,CodeBridgeListing.allowed,CodeBridgeListing.fee,
      BridgePosted.State.book,CodeBridgeApproval.registration,result,on,fresh,valid,lo,hi,away,pos,ops]
  | relay e =>
    obtain ⟨_,_,_,⟨o,plan,ops⟩,paid⟩ := app.routed
    unfold Settlement.settle at paid
    split at paid
    · rename_i valid
      simp [CodeBridgeReceipt.expected,result,valid,ops,plan]
    contradiction

theorem protected_row (ok : CodeBridgeImage.Checked g)
    (receipt : WriterReceipt.Receipt d s xs before r after l x rest left right u v t a req)
    (early : SharedSafety.Earliest l a.ticket.key req j delivery)
    (signed : WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery)
    (app : Applied d manager pre x post a route actor op)
    (published : release g.file z manager pre actor op render
      prior later c creds (events xs) idle texts = some chunks) :
    let raw := (chunks.map Prod.snd).flatten
    (∃ row, report g.file z manager pre actor op = some row ∧
      row.proposal = some (left ++ r.op :: right,result pre op) ∧ chunks = prior ++ render row ++ later) ∧
    Safe p a.ticket.key c texts raw ∧ Safe p j c texts raw ∧
    (∀ i, CredentialBinding.Uses (events xs) i ∨ i ∈ idle → Safe p i c texts raw) ∧
    ∀ (decode : Bytes → Option String) prod first second key user out,
      KeyContinuity.Loaded decode prod first second key delivery →
      KeyContinuity.SameClock first second → KeyContinuity.Published user key out →
      creds.privateKey = decode first.raw →
      SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey key) =
        some (p.secret a.ticket.key) ∧
      PrivateRecordPrivacy.TextSafe (p.secret a.ticket.key) raw ∧
      ∀ stream ∈ [raw,OutputEscapes.decode raw],
        ¬ List.IsInfix (KeyContinuity.written out) stream ∧
        ¬ List.IsInfix (SigningBoundary.der (p.secret a.ticket.key)) stream := by
  have active (id : Nat) (msg : BrowserSubmission.Event (p.context id))
      (used : SignerTimeline.Event.send id msg ∈ events l) : CredentialBinding.Uses (events xs) id := by
    left
    refine ⟨msg,?_⟩
    rw [receipt.history]
    simpa [events] using Or.inl (b := SignerTimeline.Event.send id msg ∈ events rest) used
  obtain ⟨browser,_,sent,_⟩ := receipt.browser
  obtain ⟨_,_,cut,_⟩ := early.2
  have first := active j (.browser delivery) (by rw [cut]; simp)
  have charged := active a.ticket.key (.browser browser) sent
  have all := (covers published).2
  obtain ⟨⟨row,seen,eq⟩,pass⟩ := emitted.mp published
  refine ⟨⟨row,seen,?_,eq⟩,all _ (.inl charged),all _ (.inl first),all,?_⟩
  · obtain ⟨_,_,found⟩ := CodeBridgeReceipt.captured (s := pre) (c := manager) (z := z)
      (a := actor) (op := op) ok
    rw [found] at seen
    cases Option.some.inj seen
    rw [← receipt.inside]
    exact approved app
  · intro decode prod one two key user out loaded clock written source
    exact WriterKey.protectedOutput signed loaded clock written source
      (PrivateCoverage.scan_iff.mp pass).2

end SoraSwap.CodeBridgeRelease
