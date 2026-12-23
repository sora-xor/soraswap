/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrincipalSource
import SoraSwap.PrincipalCheckpoint
import SoraSwap.WireMatch

/-! Match each captured native payment with the very same browser event
that released the request. Distinct valid HTTP signatures may exist. -/
namespace SoraSwap.PrincipalFrame
open SignerTimeline (Population Event)
open BrowserSubmission (Delivery)
open CanonicalRequest (Accepted)
open RequestSigning.Projection (Network)
open WireList (Capture)
open WireCheck (view)
open PrincipalCheckpoint (Checkpoint Payment)
open MultiSigner (Step Call events)
open PostedHistory (batch posted)
open PrincipalLimits (Ticket)

variable {p : Population} {k : Nat} {q : Accepted} {d : Delivery (p.context k)}
    {sig : String} {net : Network} {chain : UInt16} {v : Capture}
    {inputs : PrincipalAudit.Inputs p}

theorem fields (codec : p.fields k = BodyCodec.decode) (same : q.val = d.sent.req)
    (bound : BrowserSubmission.Bound d sig)
    (ok : WireCheck.check chain net p.blake (p.sha k) (p.verification k) q.val v.frame = true) :
    WireMatch.Same v.frame (view d) ∧ v.frame.payload = d.prep.raw.payload := by
  obtain ⟨network,identity,route,_⟩ := WireCheck.accepted.mp ok
  obtain ⟨netEq,name⟩ := of_decide_eq_true network
  obtain ⟨_,account,_,publicKey,header⟩ := of_decide_eq_true identity
  obtain ⟨_,_,_,address,_,entry,tx,time,nonce⟩ := of_decide_eq_true route
  have eq : (p.context k).fields d.sent.req.body = BodyCodec.decode q.val.body := by
    rw [same]; exact congrFun codec _
  have signer := bound.evidence.authority
  have target := bound.address
  have method := bound.entry
  have raw := bound.transaction
  have localTx := bound.evidence.payload
  rw [eq] at signer target method raw localTx
  rw [← bound.evidence.matchPayload] at localTx
  have networkEq : d.sent.net.bytes = net.bytes := by rw [same] at netEq; exact netEq
  have stamp := bound.evidence.freshnessFields
  rw [← same] at stamp
  exact ⟨⟨name.trans ((congrArg RequestSigning.identifier (WireNetwork.same networkEq)).symm.trans
      bound.evidence.network),Option.some.inj (account.symm.trans signer),
    Option.some.inj (address.symm.trans target),Option.some.inj (entry.symm.trans method),
    SignatureEncoding.encode_injective (Option.some.inj (tx.symm.trans localTx)),
    publicKey.trans (WireSpelling.canonical d.sent).1.symm,
    header.trans (WireAuthority.headers bound.evidence).2.2.symm,
    time.trans stamp.1.symm,nonce.trans stamp.2.symm⟩,
    SignatureEncoding.encode_injective (Option.some.inj (tx.symm.trans raw))⟩

theorem body (privacy : PrincipalAudit.Private inputs k q d) (bytes : q.val.body = v.body) :
    ∀ part, List.IsInfix part v.body →
      SignerWire.Safe (inputs k).codecs d.sent.call.secret (p.secret k) part := by
  have eq : v.body = d.sent.wire.body := by rw [← bytes,privacy.1.1]; rfl
  rw [eq]
  exact privacy.2 _ (by simp [FragmentJournal.fields])

structure Released {n : Nat} (l : List (Step p n)) (inputs : PrincipalAudit.Inputs p)
    (k : Nat) (q : Accepted) (v : Capture) (d : Delivery (p.context k)) (sig : String) : Prop where
  prior : Event.send k (.browser d) ∈ events l
  request : q.val = d.sent.req
  authorized : BrowserSubmission.Bound d sig
  matched : WireMatch.Same v.frame (view d)
  payload : v.frame.payload = d.prep.raw.payload
  inner : EdDelivery.Evidence (p.verification k)
    (DetachedSigning.Projection.digest p.blake d.prep.raw.payload) sig
  outer : EdDelivery.Evidence (p.verification k) (CanonicalRequest.signed (p.sha k) q.val)
    v.frame.headers.signature
  privacy : PrincipalAudit.Private inputs k q d
  protectedBody : ∀ part, List.IsInfix part v.body →
    SignerWire.Safe (inputs k).codecs d.sent.call.secret (p.secret k) part

variable {n : Nat} {l : List (Step p n)} {start last : Checkpoint n}
    {vs : List Capture} {x : Call n} {i : Nat} {ticket : Ticket n}

theorem release (codec : p.fields k = BodyCodec.decode)
    (origin : PrincipalAudit.Source l k q inputs)
    (bytes : q.val.body = v.body)
    (ok : WireCheck.check chain net p.blake (p.sha k) (p.verification k) q.val v.frame = true) :
    ∃ d sig, Released l inputs k q v d sig := by
  obtain ⟨sig,d,left,right,pos,signature,same,bound,privacy,_⟩ := origin
  obtain ⟨matched,payload⟩ := fields codec same bound ok
  obtain ⟨⟨s,read,inner⟩,outer⟩ := (WireCheck.accepted.mp ok).2.2.2
  rw [codec] at signature
  have eq : s = sig := Option.some.inj (read.symm.trans signature)
  subst s
  refine ⟨d,sig,by rw [pos]; simp,same,bound,matched,payload,?_,outer,privacy,body privacy bytes⟩
  rw [← payload]
  exact inner

theorem payment (codec : p.fields k = BodyCodec.decode)
    (tag : x.tag = some (k,q)) (origin : PrincipalAudit.Source l k q inputs)
    (paid : Payment chain net p start last vs (posted start.native.balances l).length
      (batch x) i v ticket) :
    i = k ∧ ticket.request = q.val ∧ ∃ d sig, Released l inputs k q v d sig := by
  have marked := paid.tag
  simp only [batch,tag,Option.map_some,Option.some.injEq,Prod.mk.injEq] at marked
  have wire := paid.checked
  rw [paid.signer,← marked.1,← marked.2] at wire
  exact ⟨marked.1.symm,marked.2.symm,release codec origin
    ((congrArg CanonicalRequest.Request.body marked.2).trans paid.body) wire⟩

end SoraSwap.PrincipalFrame
