/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WireAuthority
import SoraSwap.WireNetwork
import SoraSwap.EdDelivery
import SoraSwap.BodyCodec

/-! Connect one exact signed request to the browser, transaction
payload, JSON authority, HTTP headers and network on the wire. -/
namespace SoraSwap.WireOrigin
open SignerTimeline (Population)
open BrowserSubmission (Delivery)
open CanonicalRequest (Accepted signed)
open RequestSigning.Projection (Network)
open Authority.Projection (authority)
open AccountHeader (identifier)
open I105Readings.Projection (decode resolve)
open SigningBoundary (Seed)
open SigningFiles (Bytes)

def Account (chain : UInt16) (pk : Seed) (body : Bytes) :=
  BodyCodec.decode body "authority" = some (authority chain pk) ∧
  ∃ text, BodyCodec.decode body "public_key_hex" = some text ∧
    SigningKeys.Projection.decode text.toList = some pk.val

structure Sent (chain : UInt16) (net : Network) (p : Population) (j : Nat) (req : Accepted)
    (d : Delivery (p.context j)) (sig : String) : Prop where
  delivered : BrowserSubmission.Bound d sig
  signatures : EdDelivery.Bound d.sent sig
  request : req.val = d.sent.req
  network : req.val.network = net.bytes
  literal : d.sent.call.network = RequestSigning.identifier net
  selected : d.exchange.nativeNetwork = RequestSigning.identifier net
  scope : d.prep.raw.scope.network = RequestSigning.identifier net
  account : Account chain (p.verification j) req.val.body
  principal : d.exchange.selected = authority chain (p.verification j)
  resolved : resolve d.exchange.selected = some (chain,identifier (p.verification j).val)
  header : d.sent.wire.headers.account = AccountHeader.hex (identifier (p.verification j).val)
  rawKey : SignatureEncoding.decode d.sent.wire.headers.publicKey = some (p.verification j).val
  timestamp : d.sent.wire.headers.timestamp = CanonicalRequest.decimal req.val.timestamp
  nonce : d.sent.wire.headers.nonce = req.val.nonce
  payload : BodyCodec.decode req.val.body "transaction_payload_b64" =
    some (SignatureEncoding.encode d.prep.raw.payload)
  signature : BodyCodec.decode req.val.body "signature_b64" = some sig

variable {p : Population} {chain : UInt16} {net : Network} {j : Nat} {req : Accepted}
  {d : Delivery (p.context j)} {sig : String}

theorem observed (codec : p.fields j = BodyCodec.decode)
    (network : req.val.network = net.bytes)
    (body : BodyCodec.decode req.val.body "authority" = some (authority chain (p.verification j)))
    (same : req.val = d.sent.req) (bound : BrowserSubmission.Bound d sig)
    (pair : EdDelivery.Bound d.sent sig) : Sent chain net p j req d sig := by
  have bytes : d.sent.net.bytes = net.bytes := by rw [same] at network; exact network
  have name := WireNetwork.same bytes
  have exchange : d.exchange.nativeNetwork = RequestSigning.identifier net :=
    bound.evidence.network.symm.trans (congrArg RequestSigning.identifier name)
  have fields : (p.context j).fields d.sent.req.body = BodyCodec.decode req.val.body := by
    rw [same]
    exact congrFun codec _
  obtain ⟨controller,key,header⟩ := WireAuthority.headers bound.evidence
  rw [fields] at controller
  have principal : d.exchange.selected = authority chain (p.verification j) :=
    Option.some.inj (bound.evidence.authority.symm.trans (fields ▸ body))
  have payload := bound.transaction
  have signature := bound.evidence.signature
  rw [fields] at payload signature
  refine ⟨bound,pair,same,network,(RequestSigning.network_iff.mp d.sent.network_ok).trans
      (congrArg RequestSigning.identifier name),exchange,bound.network.symm.trans exchange,
    ⟨body,controller⟩,principal,?_,header,key,?_,?_,payload,signature⟩
  · rw [principal,WireAuthority.resolved]
  · rw [same]
    exact bound.evidence.freshnessFields.1
  · rw [same]
    exact bound.evidence.freshnessFields.2

theorem identified (wire : Sent chain net p j req d sig) (other : UInt16) (id : Bytes) :
    decode other d.exchange.selected = some id ↔
      other = chain ∧ id = identifier (p.verification j).val := by
  rw [wire.principal]
  exact (WireAuthority.canonical _ _).2 other id

theorem wrongNetwork (wire : Sent chain net p j req d sig) (r : Accepted)
    (different : r.val.network ≠ net.bytes) :
    signed (p.sha j) req.val ≠ signed (p.sha j) r.val := by
  exact WireNetwork.separate (r := req) (s := r) (by rw [wire.network]; exact Ne.symm different) _

end SoraSwap.WireOrigin
