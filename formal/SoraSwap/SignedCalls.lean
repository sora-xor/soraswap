/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DetachedSigning
import SoraSwap.SignerIsolation

/-!
Relate the ideal multi-user observer to successful detached signing runs.
Only input handoffs and the decoder on actual sent bodies are assumed.
In particular the signed message, serialized fields, subprocess inputs and
verification results are derived from the successful run. A signature in
the observer's knowledge is still an ideal signature, not a byte string.
-/
namespace SoraSwap.SignedCalls

open SigningFiles (Bytes)
open SigningBoundary (Seed)
open SigningResult.Projection (RunTool)
open DetachedSigning (Attested)
open DetachedSigning.Projection (Call Wire digest submit)
open RequestSigning.Projection (Network network request)
open CanonicalRequest (Request Valid Accepted signed)
open SignatureEncoding (decode encode)

structure Context where
  sk : Seed
  pk : Seed
  blake : Bytes → Bytes
  sha : Bytes → Bytes
  json : Submission.Fields → Bytes
  fields : Bytes → Submission.Fields

/-- The same signer, original authority, network and preparation feed the
    gate model and both subprocesses. The caller supplies the quote. -/
structure Sent (c : Context) where
  exchange : Protocol.Exchange (digest c.blake)
  call : Call
  tx : RunTool
  http : RunTool
  wire : Wire
  sent : Privacy.reaches (Privacy.passed (digest c.blake) exchange.draft)
    .send Privacy.Source.stages = true
  ok : submit c.blake c.sha c.json tx http call = some wire
  secret : SigningKeys.Projection.parse .secret call.secret = some c.sk
  controller : SigningKeys.Projection.parse .verification call.pub = some c.pk
  prepared : decode call.payload64 = some exchange.draft.payload
  authority : call.original "authority" = some exchange.draft.outbound
  selected : call.network = exchange.draft.scope.network
  nonce : ∀ b ∈ call.nonce, 33 ≤ b.toNat ∧ b.toNat ≤ 126
  decoded : c.fields (c.json wire.fields) = wire.fields

variable {c : Context}

namespace Sent

private theorem parsed (s : Sent c) : (network s.call.network).isSome := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := DetachedSigning.linked s.ok
  obtain ⟨n,ok,_⟩ := Option.map_eq_some_iff.mp h.request
  rw [ok]
  rfl

def net (s : Sent c) : Network := (network s.call.network).get s.parsed

theorem network_ok (s : Sent c) : network s.call.network = some s.net := by
  exact (Option.some_get s.parsed).symm

def req (s : Sent c) : Request :=
  request s.net (DetachedSigning.Projection.target s.call s.wire.body)

theorem valid (s : Sent c) : Valid s.req :=
  ⟨s.net.size, by change 10 ∉ Submission.callPath; decide, s.nonce⟩

theorem reached (s : Sent c) :
    Privacy.reachesHTTP s.exchange.draft.scope s.exchange.draft.outbound := by
  obtain ⟨_,_,_,_,_,_,_,bound,env,_,outbound⟩ :=
    (Privacy.reaches_signing ..).mp s.exchange.reached
  exact (Privacy.http_binding ..).mpr ⟨bound,env,outbound⟩

/-- All fields come from the same run. In particular no trusted function
    from messages to signature strings is required. -/
structure Evidence (s : Sent c) (sig : String) : Prop where
  route : s.req.method = Submission.post ∧ s.req.path = Submission.callPath ∧ s.req.pairs = []
  network : RequestSigning.identifier s.net = s.exchange.nativeNetwork
  body : c.fields s.req.body = s.wire.fields
  authority : c.fields s.req.body "authority" = some s.exchange.selected
  payload : c.fields s.req.body "transaction_payload_b64" = some (encode s.exchange.draft.payload)
  fee : c.fields s.req.body "fee_payment" = some s.call.fee
  signature : c.fields s.req.body "signature_b64" = some sig
  controller : ∃ text, c.fields s.req.body "public_key_hex" = some text ∧
    SigningKeys.Projection.decode text.toList = some c.pk.val
  headerKey : decode s.wire.headers.publicKey = some c.pk.val
  headerAccount : s.wire.headers.account =
    RequestSigning.Projection.account (SigningKeys.digits false c.pk.val)
  freshnessFields : s.wire.headers.timestamp = CanonicalRequest.decimal s.req.timestamp ∧
    s.wire.headers.nonce = s.req.nonce
  message : s.call.message64 = encode s.exchange.draft.signingMessage
  inner : Attested s.tx c.sk c.pk (digest c.blake s.exchange.localPayload) sig
  outer : Attested s.http c.sk c.pk (signed c.sha s.req) s.wire.headers.signature
  distinct : digest c.blake s.exchange.localPayload ≠ signed c.sha s.req
  scope : s.exchange.draft.scope.Bound ∧ s.exchange.draft.scope.requestedEnv ≠ ""
  verified : s.exchange.keyBound ∧ s.exchange.feeValid ∧ s.exchange.draft.signatureVerified
  intent : s.exchange.code = s.exchange.artifact ∧ s.exchange.canonical = s.exchange.arguments
  live : s.exchange.draft.beforeSign < s.exchange.draft.expires ∧
    s.exchange.draft.beforeSend < s.exchange.draft.expires
  matchPayload : s.exchange.localPayload = s.exchange.draft.payload

theorem evidence (s : Sent c) : ∃ sig, Evidence s sig := by
  obtain ⟨sk,pk,bs,inner,outer,key,sig,h⟩ := DetachedSigning.linked s.ok
  have hs : sk = c.sk := Option.some.inj (h.secret.symm.trans s.secret)
  have hp : pk = c.pk := Option.some.inj (h.publicKey.symm.trans s.controller)
  have hb : bs = s.exchange.draft.payload := by
    have read := s.prepared
    rw [h.payloadText, SignatureEncoding.round_trip] at read
    exact Option.some.inj read
  subst sk pk bs
  have ho : outer = signed c.sha s.req := by
    have read := h.request
    unfold RequestSigning.Projection.message at read
    rw [s.network_ok] at read
    exact Option.some.inj read.symm
  subst outer
  obtain ⟨_,account,network,keyBound,fee,code,args,computed,same,checked,_⟩ :=
    Privacy.intent_before_signature _ _ _ _ _ _ _ _ _ _ _ _ s.exchange.native s.exchange.reached
  obtain ⟨_,_,_,_,_,_,live,bound,env,_,outbound⟩ :=
    (Privacy.reaches_signing ..).mp s.exchange.reached
  obtain ⟨_,verified,_,_,sent⟩ := (Privacy.reaches_submission ..).mp s.sent
  have hi := h.computed.trans same.symm
  subst inner
  have body : c.fields s.req.body = s.wire.fields := by
    change c.fields s.wire.body = _
    rw [h.serialized, s.decoded]
  have headers := congrArg DetachedSigning.Projection.Wire.headers (DetachedSigning.reconstruct s.ok)
  refine ⟨sig, ⟨rfl,rfl,rfl⟩, ?_, body, ?_, by rw [body,h.sent], by rw [body,h.quote],
    by rw [body,h.signature], ⟨key,by rw [body,h.keyField],h.controller⟩,
    h.header,h.account,?_,?_,h.transaction,h.authentication,h.separated,⟨bound,env⟩,
    ⟨keyBound,fee,verified⟩,⟨code,args⟩,⟨live,sent⟩,checked⟩
  · exact (RequestSigning.network_iff.mp s.network_ok).symm.trans (s.selected.trans network)
  · rw [body,h.original "authority" (by decide),s.authority,outbound,account]
  · exact ⟨congrArg _ headers,congrArg _ headers⟩
  · rw [h.messageText,computed]

end Sent

/-- Include non-call traffic and preparations on the same route. The
    exclusion concerns only the top-level transaction signature, so nested
    keys of the same name in the user's payload need no restrictions. -/
structure Other (c : Context) where
  req : Accepted
  scope : Privacy.Scope
  outbound : String
  reached : Privacy.reachesHTTP scope outbound
  excluded : req.val.path = Submission.callPath → c.fields req.val.body "signature_b64" = none

inductive Event (c : Context) where
  | call (s : Sent c)
  | other (x : Other c)

def Event.req : Event c → Request
  | .call s => s.req
  | .other x => x.req.val

theorem Event.valid (e : Event c) : Valid e.req := by
  cases e with
  | call s => exact s.valid
  | other x => exact x.req.property

def Event.record (e : Event c) : Protocol.Request :=
  let target := CanonicalRequest.target e.req (c.sha e.req.body)
  match e with
  | .call s => ⟨s.req.network,s.valid.networkSize,target,
      s.exchange.draft.scope,s.exchange.draft.outbound,s.reached⟩
  | .other x => ⟨x.req.val.network,x.req.property.networkSize,target,x.scope,x.outbound,x.reached⟩

theorem Event.message (e : Event c) :
    Privacy.message e.record.network e.record.target = signed c.sha e.req := by
  cases e <;> rfl

def Event.transaction : Event c → Option (Protocol.Exchange (digest c.blake))
  | .call s => some s.exchange
  | .other _ => none

abbrev Extra (c : Context) := List (Protocol.Exchange (digest c.blake))

/-- Include all transaction signatures, even when the second stage failed.
    Index the entire history by secret, across all uses of that signer. -/
def history (events : List (Event c)) (extra : Extra c) : Protocol.History (digest c.blake) :=
  ⟨events.map Event.record, events.filterMap Event.transaction ++ extra⟩

variable {w : SignerIsolation.World (digest c.blake)} {k : Nat}
  {events : List (Event c)} {extra : Extra c}

/-- A complete characterization even for repeated requests, arbitrary
    transaction-only signatures and compromised credentials of other users. -/
theorem known_iff (recorded : w.history k = history events extra) (r : Accepted) :
    SignerIsolation.Known w (.signature k (signed c.sha r.val)) ↔
      w.exposedKey k ∨ ∃ e ∈ events, signed c.sha r.val = signed c.sha e.req := by
  rw [SignerIsolation.signature_iff, recorded]
  constructor
  · rintro (leaked | ⟨p,member,eq⟩ | ⟨x,_,eq⟩)
    · exact .inl leaked
    · obtain ⟨e,seen,rfl⟩ := List.mem_map.mp member
      exact .inr ⟨e,seen,eq.trans e.message⟩
    · have size := ((Privacy.reaches_signing ..).mp x.reached).2.1
      exact False.elim (CanonicalRequest.distinct_from_transaction r.property c.sha size eq)
  · rintro (leaked | ⟨e,seen,eq⟩)
    · exact .inl leaked
    · exact .inr (.inl ⟨e.record, List.mem_map.mpr ⟨e,seen,rfl⟩, eq.trans e.message.symm⟩)

/-- Both domains really are released by every recorded submission, even
    with no key exposure or earlier event in the observer's history. -/
theorem released (recorded : w.history k = history events extra)
    {s : Sent c} (seen : Event.call s ∈ events) :
    SignerIsolation.Known w (.signature k (signed c.sha s.req)) ∧
    SignerIsolation.Known w (.signature k (digest c.blake s.exchange.localPayload)) := by
  refine ⟨(known_iff recorded ⟨_,s.valid⟩).mpr (.inr ⟨.call s,seen,rfl⟩),?_⟩
  obtain ⟨_,_,_,_,_,_,_,computed,_⟩ :=
    Privacy.intent_before_signature _ _ _ _ _ _ _ _ _ _ _ _ s.exchange.native s.exchange.reached
  rw [SignerIsolation.signature_iff,recorded]
  exact .inr (.inr ⟨s.exchange,List.mem_append_left _
    (List.mem_filterMap.mpr ⟨.call s,seen,rfl⟩),computed⟩)

/-- Recover a single signing run for the observed call or exhibit an actual
    equal-hash pair of distinct bodies. No uniqueness or freshness of the
    recovered event is asserted. -/
theorem origin (recorded : w.history k = history events extra) (safe : ¬ w.exposedKey k)
    (r : Accepted) (sig : String) (path : r.val.path = Submission.callPath)
    (attached : c.fields r.val.body "signature_b64" = some sig)
    (known : SignerIsolation.Known w (.signature k (signed c.sha r.val))) :
    (∃ e ∈ events, r.val.body ≠ e.req.body ∧ c.sha r.val.body = c.sha e.req.body) ∨
      ∃ s, Event.call s ∈ events ∧ r.val = s.req ∧ s.Evidence sig := by
  obtain ⟨e,mem,eq⟩ := ((known_iff recorded r).mp known).resolve_left safe
  obtain ⟨net,method,route,pairs,hash,time,nonce⟩ :=
    (CanonicalRequest.signed_iff r.property e.valid c.sha).mp eq
  by_cases body : r.val.body = e.req.body
  · have same : r.val = e.req := by
      have ext (a b : Request) (n : a.network = b.network) (m : a.method = b.method)
          (p : a.path = b.path) (q : a.pairs = b.pairs) (d : a.body = b.body)
          (t : a.timestamp = b.timestamp) (u : a.nonce = b.nonce) : a = b := by
        cases a; cases b; simp only [Request.mk.injEq]; exact ⟨n,m,p,q,d,t,u⟩
      exact ext _ _ net method route pairs body time nonce
    rw [same] at path attached
    cases e with
    | other x =>
      have impossible : (none : Option String) = some sig := (x.excluded path).symm.trans attached
      cases impossible
    | call s =>
      obtain ⟨original,proof⟩ := s.evidence
      have id : original = sig := Option.some.inj (proof.signature.symm.trans attached)
      exact .inr ⟨s,mem,same,id ▸ proof⟩
  · exact .inl ⟨e,mem,body,hash⟩

end SoraSwap.SignedCalls
