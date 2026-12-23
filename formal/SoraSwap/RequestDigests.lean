/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PayloadHash
import SoraSwap.BodyHash
import SoraSwap.EdDelivery

/-!
Recompute both signed digests on the recorded payload and HTTP body.
Compare the local and submitted payloads byte for byte, even when two
different hash outputs could coincide after Iroha's low-bit marker.
-/
namespace SoraSwap.RequestDigests
open SigningFiles (Bytes)
open SignedCalls (Sent Context)
open SignerTimeline (Population Event)
open DetachedSigning.Projection (digest mark)
open CanonicalRequest (signed Request)
open EdPublic (derive)

structure Input where
  localPayload : Bytes
  submitted : Bytes
  transactionHash : Bytes
  body : Bytes
  bodyHash : Bytes

variable {c c' : Context} {p : Population} {es fs : List (Event p)} {j : Nat}

def project (s : Sent c) : Input :=
  ⟨s.exchange.localPayload,s.exchange.draft.payload,c.blake s.exchange.localPayload,
    s.req.body,c.sha s.req.body⟩

def check (x : Input) :=
  decide (x.localPayload = x.submitted) &&
  decide (x.submitted.length < 2^128) && decide (x.body.length < 2^61) &&
  decide (PayloadHash.digest x.submitted = x.transactionHash) &&
  decide (BodyHash.digest x.body = x.bodyHash)

def Matches (x : Input) :=
  x.localPayload = x.submitted ∧ PayloadHash.Conforms x.submitted x.transactionHash ∧
    BodyHash.Conforms x.body x.bodyHash

theorem correct (x : Input) : check x = true ↔ Matches x := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Matches,PayloadHash.exact,BodyHash.exact]
  exact ⟨fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨a,⟨b,d⟩,c,e⟩,
    fun ⟨a,⟨b,d⟩,c,e⟩ => ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩⟩

def view : Event p → Option Input
  | .send _ (.browser d) => some (project d.sent)
  | .send _ (.other (.call s)) => some (project s)
  | _ => none

def accept (es : List (Event p)) := (es.filterMap view).all check

theorem exact :
    accept es = true ↔ ∀ e ∈ es, ∀ x, view e = some x → Matches x := by
  rw [accept,List.all_eq_true]
  constructor
  · exact fun ok e hit x eq => (correct _).mp (ok _ (List.mem_filterMap.mpr ⟨e,hit,eq⟩))
  · intro ok x hit
    obtain ⟨e,mem,eq⟩ := List.mem_filterMap.mp hit
    exact (correct _).mpr (ok e mem x eq)

theorem append : accept (es ++ fs) = (accept es && accept fs) := by
  rw [accept,List.filterMap_append,List.all_append]
  rfl

theorem persists (bad : accept es = false) : accept (es ++ fs) = false := by
  rw [append,bad,Bool.false_and]

theorem independent {q : Population} {ys : List (Event q)}
    (same : es.filterMap view = ys.filterMap view) : accept es = accept ys := by
  rw [accept,accept,same]

theorem concrete (s : Sent c) (short : s.req.body.length < 2^61)
    (blake : c.blake = PayloadHash.digest) (sha : c.sha = BodyHash.digest) :
    check (project s) = true := by
  apply (correct _).mpr
  obtain ⟨_,equal,_,limit⟩ := s.exchange.checked
  have small : s.exchange.draft.payload.length < 2^128 := Nat.lt_of_le_of_lt limit (by decide)
  exact ⟨equal,(PayloadHash.exact ..).mpr ⟨small,(congrArg PayloadHash.digest equal.symm).trans (congrFun blake.symm _)⟩,
    (BodyHash.exact ..).mpr ⟨short,congrFun sha.symm _⟩⟩

theorem messages {s : Sent c} (ok : Matches (project s)) :
    digest c.blake s.exchange.localPayload = PayloadHash.signing s.exchange.draft.payload ∧
    signed c.sha s.req = signed BodyHash.digest s.req := by
  have tx := (PayloadHash.exact ..).mp ok.2.1
  have http := (BodyHash.exact ..).mp ok.2.2
  dsimp only [project] at tx http
  exact ⟨congrArg mark tx.2.symm,by rw [signed,signed,http.2]⟩

structure Verified (s : Sent c) (sig : String) : Prop where
  inputs : Matches (project s)
  verified : EdDelivery.Bound s sig
  field : c.fields s.req.body "transaction_payload_b64" =
    some (SignatureEncoding.encode s.exchange.localPayload)
  transaction : EdDelivery.Checked s.tx c.sk (derive c.sk)
    (PayloadHash.signing s.exchange.draft.payload) sig
  request : EdDelivery.Checked s.http c.sk (derive c.sk)
    (signed BodyHash.digest s.req) s.wire.headers.signature
  separate : PayloadHash.signing s.exchange.draft.payload ≠ signed BodyHash.digest s.req

theorem verified {s : Sent c} {sig : String}
    (matched : Matches (project s)) (ok : EdDelivery.Bound s sig) :
    Verified s sig := by
  obtain ⟨tx,http⟩ := messages matched
  have same : s.exchange.localPayload = s.exchange.draft.payload := matched.1
  obtain ⟨_,sent⟩ := s.evidence
  exact ⟨matched,ok,by rw [same]; exact sent.payload,tx ▸ ok.inner,http ▸ ok.outer,
    by rw [← tx,← http]; exact ok.confirmed.distinct⟩

theorem browser {d : BrowserSubmission.Delivery (p.context j)}
    (ok : accept es = true) (mem : Event.send j (.browser d) ∈ es)
    {sig : String} (evidence : EdDelivery.Bound d.sent sig) : Verified d.sent sig :=
  verified (exact.mp ok _ mem _ rfl) evidence

def Audited (s : Sent c) :=
  ∃ sig, Verified s sig ∧ ∀ other, s.Evidence other → other = sig

def All (es : List (Event p)) :=
  (∀ j d, Event.send j (.browser d) ∈ es → Audited d.sent) ∧
  ∀ j s, Event.send j (.other (.call s)) ∈ es → Audited s

theorem recorded {e : Event p} {s : Sent c} (observed : Matches (project s))
    (signedOK : EdDelivery.accept es = true) (present : e ∈ es)
    (same : EdDelivery.view e = some (EdDelivery.project s)) (key : c.pk = derive c.sk) :
    Audited s := by
  obtain ⟨sig,proof⟩ := s.evidence
  have bytes := EdDelivery.accepted.mp signedOK e present _ same
  have bound := EdDelivery.bound (CredentialBinding.confirmed key proof) bytes
  exact ⟨sig,verified observed bound,fun _ other =>
    Option.some.inj (other.signature.symm.trans proof.signature)⟩

theorem all (ok : accept es = true) (signedOK : EdDelivery.accept es = true)
    (keys : CredentialBinding.Bound derive es) : All es := by
  constructor
  · intro j d hit
    exact recorded (exact.mp ok _ hit _ rfl) signedOK hit rfl (keys j (.inl ⟨_,hit⟩))
  · intro j s hit
    exact recorded (exact.mp ok _ hit _ rfl) signedOK hit rfl (keys j (.inl ⟨_,hit⟩))

theorem same_transaction {s : Sent c} {t : Sent c'}
    (one : Matches (project s)) (two : Matches (project t)) :
    digest c.blake s.exchange.localPayload = digest c'.blake t.exchange.localPayload ↔
      PayloadHash.digest s.exchange.draft.payload = PayloadHash.digest t.exchange.draft.payload ∨
      DetachedSigning.LastBit (PayloadHash.digest s.exchange.draft.payload)
        (PayloadHash.digest t.exchange.draft.payload) := by
  rw [(messages one).1,(messages two).1,PayloadHash.pair]

theorem same_request {s : Sent c} {t : Sent c'}
    (one : Matches (project s)) (two : Matches (project t)) :
    signed c.sha s.req = signed c'.sha t.req ↔
    s.req.network = t.req.network ∧ s.req.method = t.req.method ∧ s.req.path = t.req.path ∧
      s.req.pairs = t.req.pairs ∧ BodyHash.digest s.req.body = BodyHash.digest t.req.body ∧
      s.req.timestamp = t.req.timestamp ∧ s.req.nonce = t.req.nonce := by
  rw [(messages one).2,(messages two).2,CanonicalRequest.signed_iff s.valid t.valid]

end SoraSwap.RequestDigests
