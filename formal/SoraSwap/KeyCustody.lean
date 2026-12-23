/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateCleanup
import SoraSwap.SigningCustody
import SoraSwap.NoticeWire
import SoraSwap.WriterCertified

/-!
Descriptor evidence for a browser delivery. The key-file export is an
optional, separately observed CLI operation. A signer can use an inline
key without creating that export. The host relates the logs to the
actual signer and OS choices.
-/
namespace SoraSwap.KeyCustody
open SignerTimeline (Population)
open BrowserSubmission (Delivery)
open SignerProcess (Log Realized)
open SigningCustody (Fresh Released)
open SigningBoundary (Seed)
open SigningFiles (Bytes)
open CanonicalRequest (Accepted signed)
open KeyContinuity (Reading Export Loaded SameClock Published content written)
open FileCustody (Action fresh run)
open PrivateStage (Interleaved Protected finished)
open ClientEcho.Projection (signerKey passed)
open SigningKeys.Projection (parse)

structure Session where
  user : Nat
  table : SigningCustody.Table
  inner : Log user
  outer : Log user

structure Staged where
  user : Nat
  writer : Nat
  events : List Action
  decode : Bytes → Option String
  production : Bool
  cli : Reading
  browser : Reading
  key : String
  file : Export

variable {p : Population} {k j : Nat} {d : Delivery (p.context j)}
  {q : Accepted} {a : Staged} {s : Session}

structure Observed (d : Delivery (p.context j)) (s : Session) : Prop where
  inner : Realized s.inner d.sent.tx
  outer : Realized s.outer d.sent.http
  distinctInner : Fresh s.table s.inner d.sent.tx
  distinctOuter : Fresh s.table s.outer d.sent.http

structure Matches (d : Delivery (p.context j)) (a : Staged) : Prop where
  inputs : Loaded a.decode a.production a.cli a.browser a.key d
  stable : SameClock a.cli a.browser
  published : Published a.user a.key a.file
  actions : Interleaved a.user a.writer a.file.chunks a.events

def ending (a : Staged) := run a.user (fresh a.user a.writer 1) a.events

structure Stored (sk : Seed) (a : Staged) : Prop where
  selected : parse .secret (signerKey a.key) = some sk
  secret : (ending a).data = content a.key
  emitted : (ending a).data = written a.file
  privateAtCuts : Protected a.user a.writer a.events
  closed : (ending a).control.handles = []
  native : PrivateAdmission.read (ending a).data = some sk ↔ PrivateRecord.Nonzero sk ∧ a.key = PrivateRecord.text sk
  remove : ∀ sample, ClientCleanup.Projection.single a.user sample = true →
    sample.after.dev = a.file.initial.dev → sample.after.ino = a.file.initial.ino →
    (ending a).control.links = sample.after.nlink → ∀ cleaner,
      let trace := a.events ++ PrivateCleanup.remove a.user cleaner true
      Protected a.user a.writer trace ∧ PrivateCleanup.Removed a.user
        (run a.user (fresh a.user a.writer 1) trace)
  output : ∀ {codecs : ResponseTokens.Codecs} {creds : ClientEcho.Credentials} {files : List (Bool × Bytes)},
    creds.privateKey = a.decode a.cli.raw → passed codecs creds files = true →
      let raw := (files.map Prod.snd).flatten
      PrivateRecordPrivacy.TextSafe sk raw ∧ ∀ view ∈ [raw,OutputEscapes.decode raw],
        ¬ List.IsInfix (ending a).data view ∧ ¬ List.IsInfix (SigningBoundary.der sk) view

theorem stored (m : Matches (p := p) (j := j) d a) : Stored (p.secret j) a := by
  obtain ⟨kept,⟨links,state⟩,_⟩ := PrivateStage.exported m.published m.actions
  change ending a = finished links (content a.key) at state
  have exactKey : (ending a).data = written a.file := by
    rw [state,(KeyContinuity.emitted m.published).1]; rfl
  refine ⟨(KeyContinuity.selected m.inputs m.stable).2.2,by rw [state]; rfl,exactKey,kept,
    by rw [state]; rfl,?_,?_,?_⟩
  · rw [exactKey,KeyContinuity.native m.inputs m.stable m.published]
    exact and_iff_right rfl
  · intro sample ok dev ino link fd
    have result := PrivateCleanup.cleaned m.published m.actions ok ⟨dev,ino⟩ link fd
    exact ⟨result.1,result.2.2.2⟩
  · intro codecs creds files same safe
    rw [exactKey]
    exact KeyContinuity.excluded m.inputs m.stable m.published same safe

structure Evidence (p : Population) (k : Nat) (q : Accepted) (j : Nat)
    (d : Delivery (p.context j)) (s : Session) : Prop where
  delivered : q.val = d.sent.req
  signatures : ∃ sig, BrowserSubmission.Bound d sig ∧
    Released s.table s.inner (p.secret k) (p.verification k)
      (DetachedSigning.Projection.digest p.blake d.exchange.localPayload) sig ∧
    Released s.table s.outer (p.secret k) (p.verification k)
      (signed (p.sha k) q.val) d.wire.headers.signature
  exportFile : ∀ a, Matches (p := p) (j := j) d a → Stored (p.secret k) a

theorem signedBy {users : MultiSigner.Directory} {i : WriterBody.Input}
    (h : WriterKey.Signed (p := p) users k q i j d)
    (seen : Observed (p := p) (j := j) d s) : Evidence p k q j d s := by
  obtain ⟨sig,bound,inner,outer⟩ := h.messages
  refine ⟨h.request,⟨sig,bound,SigningCustody.released seen.inner seen.distinctInner inner,
    SigningCustody.released seen.outer seen.distinctOuter outer⟩,?_⟩
  rw [h.same]
  exact fun _ m => stored m

theorem receipt {n : Nat} {l : List (MultiSigner.Step p n)} {v : WireList.Capture}
    {ins : PrincipalAudit.Inputs p} {sig : String} {delivery : Delivery (p.context k)}
    (h : PrincipalFrame.Released l ins k q v delivery sig)
    (seen : Observed (p := p) (j := k) delivery s) : Evidence p k q k delivery s := by
  refine ⟨h.request,⟨sig,h.authorized,?_,?_⟩,fun _ m => stored m⟩
  · exact SigningCustody.released seen.inner seen.distinctInner h.authorized.evidence.inner
  · rw [h.request]
    exact SigningCustody.released seen.outer seen.distinctOuter h.authorized.evidence.outer

/-- Includes empty committed user calls and oracle calls, which may
    have no row in the transfer journal. -/
theorem wire {n : Nat} {xs l r : List (NoticeTrace.Entry p n)} {v : WireList.Capture}
    {vs : List WireList.Capture} {used next : TransactionOnce.Book}
    {ins : PrincipalAudit.Inputs p} {guard : SettlementPrivacy.Policy} {out : Ledger.State n}
    (h : NoticeWire.Delivery p ins guard used next xs l r vs out k q v) :
    ∃ delivery sig, PrincipalFrame.Released (NoticeTrace.steps l) ins k q v delivery sig ∧
      ∀ s, Observed (p := p) (j := k) delivery s → Evidence p k q k delivery s := by
  obtain ⟨delivery,sig,_,_,_,_,prior,_⟩ := h
  exact ⟨delivery,sig,prior,fun _ obs => receipt prior obs⟩

end SoraSwap.KeyCustody
