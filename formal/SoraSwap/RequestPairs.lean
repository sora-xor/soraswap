/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignatureReuse
import SoraSwap.RequestDigests

/-!
Compare two submissions with the same verification key. Reuse of a
signature can be attributed to equal inputs, an explicit hash ambiguity,
or a collision of the reduced Ed25519 challenges. No collision assumption.
-/
namespace SoraSwap.RequestPairs
open SignatureReuse (evidence explain Collision)
open RequestDigests (Verified All Audited)
open SignerTimeline (Population Event)
open SignedCalls (Sent Context)
open SigningFiles (Bytes)
open CanonicalRequest (Request signed)
open EdDelivery (Evidence)

variable {c d : Context} {s : Sent c} {t : Sent d} {sig tag : String}

def payload (s : Sent c) := s.exchange.draft.payload
def tx (s : Sent c) := PayloadHash.signing (payload s)
def http (s : Sent c) := signed BodyHash.digest s.req

def AmbiguousPayload (x y : Bytes) :=
  x ≠ y ∧ (PayloadHash.digest x = PayloadHash.digest y ∨
    DetachedSigning.LastBit (PayloadHash.digest x) (PayloadHash.digest y))

def AmbiguousBody (a b : Request) :=
  a.network = b.network ∧ a.method = b.method ∧ a.path = b.path ∧ a.pairs = b.pairs ∧
  a.body ≠ b.body ∧ BodyHash.digest a.body = BodyHash.digest b.body ∧
  a.timestamp = b.timestamp ∧ a.nonce = b.nonce

theorem transaction :
    tx s = tx t ↔ payload s = payload t ∨ AmbiguousPayload (payload s) (payload t) := by
  unfold tx
  by_cases h : payload s = payload t
  · simp [h]
  · simp only [AmbiguousPayload,ne_eq,h,not_false_eq_true,true_and,false_or,PayloadHash.pair]

theorem canonical {a b : Request} (left : CanonicalRequest.Valid a)
    (right : CanonicalRequest.Valid b) : signed BodyHash.digest a = signed BodyHash.digest b ↔
      a = b ∨ AmbiguousBody a b := by
  rw [CanonicalRequest.signed_iff left right]
  obtain ⟨_,_,_,_,x,_,_⟩ := a
  obtain ⟨_,_,_,_,y,_,_⟩ := b
  simp only [Request.mk.injEq,AmbiguousBody]
  constructor
  · rintro ⟨net,m,path,pairs,hash,time,nonce⟩
    by_cases equal : x = y
    · exact .inl ⟨net,m,path,pairs,equal,time,nonce⟩
    · exact .inr ⟨net,m,path,pairs,equal,hash,time,nonce⟩
  · rintro (⟨net,m,path,pairs,equal,time,nonce⟩ | ⟨net,m,path,pairs,_,hash,time,nonce⟩)
    · exact ⟨net,m,path,pairs,congrArg BodyHash.digest equal,time,nonce⟩
    · exact ⟨net,m,path,pairs,hash,time,nonce⟩

theorem fields (ok : Verified s sig) :
    EdPublic.Conforms c.sk c.pk ∧ Evidence c.pk (tx s) sig ∧
    Evidence c.pk (http s) s.wire.headers.signature := by
  rw [ok.verified.confirmed.profile]
  exact ⟨EdPublic.total _,evidence ok.transaction,evidence ok.request⟩

structure Pair (s : Sent c) (t : Sent d) (sig tag : String) : Prop where
  left : Verified s sig
  right : Verified t tag
  key : c.pk = d.pk
  inner : sig = tag → (payload s = payload t ∨ AmbiguousPayload (payload s) (payload t)) ∨
    Collision c.pk (tx s) (tx t) sig
  outer : s.wire.headers.signature = t.wire.headers.signature →
    (s.req = t.req ∨ AmbiguousBody s.req t.req) ∨
    Collision c.pk (http s) (http t) s.wire.headers.signature
  mixed : sig = t.wire.headers.signature → Collision c.pk (tx s) (http t) sig

theorem pair (left : Verified s sig) (right : Verified t tag) (key : c.pk = d.pk) :
    Pair s t sig tag := by
  obtain ⟨bound,inner,outer⟩ := fields left
  obtain ⟨_,other,header⟩ := fields right
  rw [← key] at other header
  refine ⟨left,right,key,?_,?_,?_⟩
  · rintro rfl
    exact (explain bound inner other).imp_left transaction.mp
  · intro eq
    rw [← eq] at header
    exact (explain bound outer header).imp_left (canonical s.valid t.valid).mp
  · intro eq
    rw [← eq] at header
    exact (explain bound inner header).resolve_left
      (Ne.symm (CanonicalRequest.distinct_from_transaction t.valid _ (PayloadHash.signing_length _)))

variable {p q : Population} {es : List (Event p)} {fs : List (Event q)} {i j : Nat}

def Seen (es : List (Event p)) (i : Nat) (s : Sent (p.context i)) :=
  (∃ d, Event.send i (.browser d) ∈ es ∧ d.sent = s) ∨
    Event.send i (.other (.call s)) ∈ es

theorem audit {s : Sent (p.context i)} (ok : All es) (hit : Seen es i s) : Audited s := by
  rcases hit with ⟨d,mem,rfl⟩ | mem
  · exact ok.1 i d mem
  · exact ok.2 i s mem

theorem histories (one : All es) (two : All fs)
    {s : Sent (p.context i)} {t : Sent (q.context j)}
    (left : Seen es i s) (right : Seen fs j t) (key : p.verification i = q.verification j) :
    ∃ sig tag, p.fields i s.req.body "signature_b64" = some sig ∧
      q.fields j t.req.body "signature_b64" = some tag ∧ Pair s t sig tag := by
  obtain ⟨a,first,_⟩ := audit one left
  obtain ⟨b,second,_⟩ := audit two right
  exact ⟨a,b,first.verified.confirmed.field,second.verified.confirmed.field,pair first second key⟩

def Compared (es : List (Event p)) : Prop :=
  ∀ (i j : Nat) (s : Sent (p.context i)) (t : Sent (p.context j)),
    Seen es i s → Seen es j t → p.verification i = p.verification j →
    ∃ sig tag, p.fields i s.req.body "signature_b64" = some sig ∧
      p.fields j t.req.body "signature_b64" = some tag ∧ Pair s t sig tag

theorem within (ok : All es) : Compared es :=
  fun _ _ _ _ left right key => histories ok ok left right key

end SoraSwap.RequestPairs
