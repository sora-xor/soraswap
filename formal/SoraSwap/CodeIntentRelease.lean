/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentApproval
import SoraSwap.CodeIntentPrivacy
import SoraSwap.CodeRoutePublication

/-!
Validate the entire rendered stream, including adjacent bytes. Couple
both credentials to the same approved call, even when profiles share a key.
The theorem requires coverage of the actual output and sensitive tokens.
-/
namespace SoraSwap.CodeIntentRelease
open CodePolicy (Loaded)
open CodeIntentSelect (Frame input)
open CodeIntentReceipt (report Receipt)
open CodeRoutePublication (Safe)
open SignerTimeline (Population)
open MultiSigner (Step Row events)
open EscrowPosted (Manager Applied Route)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)

abbrev Chunks := List (Bool × Bytes)

variable {n : Nat} {p : Population}

def release (file : CodeImage.File) (f : Frame n) (render : Receipt n → Chunks)
    (prior later : Chunks) (c : Codecs) (creds : Credentials)
    (es : List (SignerTimeline.Event p)) (idle : List Nat) (texts : List String) : Option Chunks := do
  let row ← report file f
  let all := prior ++ render row ++ later
  guard (PrivateCoverage.scan c creds es idle texts all)
  return all

variable {g : Loaded} {f : Frame n} {render : Receipt n → Chunks}
  {prior later chunks : Chunks} {c : Codecs} {creds : Credentials}
  {idle : List Nat} {texts : List String} {es : List (SignerTimeline.Event p)}

theorem emitted :
    release g.file f render prior later c creds es idle texts = some chunks ↔
      (∃ row, report g.file f = some row ∧ chunks = prior ++ render row ++ later) ∧
      PrivateCoverage.scan c creds es idle texts chunks = true := by
  have reject : (failure : Option Unit) = none := rfl
  cases read : report g.file f with
  | none => simp [release,read]
  | some row =>
    by_cases pass : PrivateCoverage.scan c creds es idle texts (prior ++ render row ++ later) = true
    · simp [release,guard,read]
      grind
    · simp [release,guard,read,reject]
      grind

theorem covers
    (published : release g.file f render prior later c creds es idle texts =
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
  {manager : Manager n} {pre post : EscrowPosted.State n} {route : Route}
  {actor : Fin n} {id : Nat} {op : EscrowExecution.Call n} {out : EscrowExecution.Result n}

theorem protected_row (ok : CodeIntentImage.Checked g) (venue : manager.venue = .router)
    {m : CodeIntentSelect.Registry}
    (reg : CodeIntentSelect.Consistent m manager.config) (localBook : CodeIntentHistory.Local pre.book)
    (receipt : WriterReceipt.Receipt d s xs before r after l x rest left right u v t a req)
    (early : SharedSafety.Earliest l a.ticket.key req j delivery)
    (signed : WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery)
    (app : Applied d manager pre x post a route actor id op out)
    (frame : input m manager.config (EscrowPosted.context manager a.ticket actor x.inv.auth)
      pre.book id op = some f)
    (published : release g.file f render
      prior later c creds (events xs) idle texts = some chunks) :
    let raw := (chunks.map Prod.snd).flatten
    (∃ row q, report g.file f = some row ∧
      CodeIntentExecution.preview g.file f = some q ∧ f.subject = id ∧
      out.state.book id = some q.row ∧
      row.proposal = some (left ++ r.op :: right) ∧
      chunks = prior ++ render row ++ later) ∧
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
  obtain ⟨_,other,q,got,key,preflight,saved,paid,_⟩ :=
    CodeIntentApproval.reproduced ok venue reg localBook app
  cases Option.some.inj (got.symm.trans frame)
  refine ⟨⟨row,q,seen,preflight,key,saved,?_,eq⟩,all _ (.inl charged),all _ (.inl first),all,?_⟩
  · obtain ⟨_,_,found⟩ := CodeIntentReceipt.captured ok f
    rw [found] at seen
    cases Option.some.inj seen
    rw [← receipt.inside,← paid]
    rw [CodeIntentPlan.proposed ok] at preflight
    simp [CodeIntentReceipt.effects,preflight]
  · intro decode prod one two key user out loaded clock written source
    exact WriterKey.protectedOutput signed loaded clock written source
      (PrivateCoverage.scan_iff.mp pass).2

end SoraSwap.CodeIntentRelease
