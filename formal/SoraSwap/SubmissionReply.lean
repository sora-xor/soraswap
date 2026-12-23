/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BrowserTransport
import SoraSwap.CredentialRoute

/-!
The four signing values in an estimated browser submission, as recovered
from its transmitted body and request headers. The scanner receives the
original request dictionary. Use the same outer members as the body encoder.
The interpretation of structured fragments is arbitrary. Successful sends require a
nonempty printable nonce in BrowserSubmission.Input.send. No restriction on the response
to an earlier preparation, other requests or disclosure by the recipient.
-/
namespace SoraSwap.SubmissionReply

open BrowserSubmission (Delivery)
open BrowserTransport (Disclosure observe)
open BrowserDisclosure (transport visible released)
open ResponseTokens
open CredentialRoute.Projection (handoff Upstream)
open BodyCodec (keys members raw normalizedName)
open Privacy (Tree)

abbrev Fragments := String → String → Tree

def project (read : Fragments) : List (String × String) → Tree
  | [] => .empty
  | (k,v) :: rest => .entry (normalizedName k) false
      (if raw k then read k v else .text v) (project read rest)

def request (read : Fragments) (fields : Submission.Fields) :=
  project read (members fields keys)

def nonce (bs : List UInt8) := String.ofList (bs.map fun b => Char.ofNat b.toNat)

def headers (hs : RequestSigning.Projection.Headers) : Headers :=
  [("X-Iroha-Signature", hs.signature), ("X-Iroha-Nonce", nonce hs.nonce)]

def values (p : Disclosure) :=
  [p.2.1, SignatureEncoding.encode p.1.transaction, p.2.2, nonce p.1.nonce]

private theorem outer_member (read : Fragments) {k s : String}
    (text : raw k = false) {ps : List (String × String)} (mem : (k,s) ∈ ps) :
    Outer (normalizedName k) s (project read ps) := by
  induction ps with
  | nil => contradiction
  | cons p rest ih =>
    obtain ⟨x,y⟩ := p
    rw [project, Outer]
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      exact .inl ⟨rfl, by simp [text]⟩
    · exact .inr (ih tail)

theorem present (read : Fragments) (fields : Submission.Fields)
    {k s : String} (name : k ∈ keys) (text : raw k = false) (found : fields k = some s) :
    Outer (normalizedName k) s (request read fields) := by
  apply outer_member read text
  exact List.mem_filterMap.mpr ⟨k,name,by simp [found]⟩

variable {c : SignedCalls.Context}

theorem sources (d : Delivery c) (codec : BodyCodec.Codec c)
    (read : Fragments) (enc : Codecs) (auth : Auth)
    {v : String} (member : v ∈ values (observe (transport d.wire))) (ne : v ≠ "") :
    Origin enc auth (headers d.wire.headers) (request read d.wire.fields) v := by
  rw [BrowserTransport.read codec] at member
  simp only [values, BrowserTransport.disclosed, List.mem_cons, List.not_mem_nil, or_false] at member
  rw [BrowserDisclosure.reconstruct d]
  rcases member with rfl | rfl | rfl | rfl
  · apply signing_origin enc auth _ (key := normalizedName "signature_b64") (by decide) _ ne
    exact present read _ (by decide) (by decide) rfl
  · apply signing_origin enc auth _ (key := normalizedName "transaction_payload_b64") (by decide) _ ne
    exact present read _ (by decide) (by decide) rfl
  · exact .inr (.inl ⟨ne,"X-Iroha-Signature",by decide,rfl⟩)
  · exact .inr (.inl ⟨ne,"X-Iroha-Nonce",by decide,rfl⟩)

private theorem encoded {bs : List UInt8} (h : bs ≠ []) : SignatureEncoding.encode bs ≠ "" :=
  fun eq => h (SignatureEncoding.encode_injective (ys := []) eq)

private theorem signed {tool sk pk msg sig} (att : DetachedSigning.Attested tool sk pk msg sig) :
    sig ≠ "" := by
  obtain ⟨raw,_,_,_,_,candidate,_⟩ := att
  obtain ⟨size,rfl⟩ := SignatureEncoding.candidate_iff.mp candidate
  exact encoded (by intro eq; simp [eq] at size)

/-- Successful validation excludes an empty string in all four positions.
    This uses both signature checks and the size of the detached payload.
    It does not require that the four values be pairwise distinct. -/
theorem nonempty (d : Delivery c) (codec : BodyCodec.Codec c) :
    ∀ v ∈ values (observe (transport d.wire)), v ≠ "" := by
  rw [BrowserTransport.read codec]
  have att := (BrowserDisclosure.verified d).evidence
  have payload : SignatureEncoding.encode (visible d).transaction ≠ "" := by
    obtain ⟨_,_,bs,_,_,_,_,h⟩ := DetachedSigning.linked d.sent.ok
    change d.sent.call.payload64 ≠ ""
    rw [h.payloadText]
    exact encoded h.payloadSize.1
  have fresh : nonce (visible d).nonce ≠ "" := by
    have pos := d.nonce_ok.1.1
    change nonce d.input.nonce ≠ ""
    intro blank
    have same := congrArg String.length blank
    simp [nonce] at same
    simp [same] at pos
  intro v member
  simp only [values, BrowserTransport.disclosed, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact signed att.inner
  · exact payload
  · exact signed att.outer
  · exact fresh

/-- Successes and readable HTTP errors share the same exclusion, even
    without Basic authentication and independently of nested arguments. -/
theorem withheld (d : Delivery c) (codec : BodyCodec.Codec c)
    (read : Fragments) (enc : Codecs) (auth : Auth)
    {ts : List String} {parse : String → DecodedReply.Json} {input : Upstream}
    {status : Nat} {body : String} {mime : Option String}
    (same : ∀ t, t ∈ ts ↔ t ∈ tokens enc auth (headers d.wire.headers) (request read d.wire.fields))
    (ok : handoff ts parse input = .ok (status,body,mime)) :
    ∀ v ∈ values (observe (transport d.wire)), DecodedReply.Protected body mime (parse body) v ∧
      ∀ y ∈ forms enc v, y ≠ "" → DecodedReply.Protected body mime (parse body) y := by
  intro v member
  have ne := nonempty d codec v member
  have safe := (DecodedReply.wire_iff same).mp (CredentialRoute.handoff_iff.mp ok).2 v
    (sources d codec read enc auth member ne)
  exact ⟨safe v (by simp [forms]) ne,safe⟩

end SoraSwap.SubmissionReply
