/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PayloadBinding
import SoraSwap.CallDisclosure

/-! A successful comparison ties the same approved fields to the submitted base64, network, authority, fee, verified signature and optional response checks. -/
namespace SoraSwap.PayloadReceipt

open IdSyntax (Profile)
open BrowserSubmission (Delivery Response)
open SignedCalls (Context)
open AssetIntent (Ticket)
open AssetValues (Values)
open NoritoChecksum (Bytes)
open PayloadBinding (Certificate Linked inspect parts)
open CallPayload (bare transactionId)
open ArgumentHash (hex)
open EdPublic (derive)
open ArgumentObject (bytes)
open CallBinding (make)

variable {c : Context} {p : Profile} {chain : UInt16} {d : Delivery c} {t : Ticket}
  {vs : Values} {sig : String} {image fee : Bytes} {args : Option Bytes}

structure Signed (p : Profile) (chain : UInt16) (d : Delivery c) (t : Ticket) (vs : Values)
    (sig : String) (image : Bytes) (args : Option Bytes) (fee : Bytes) : Prop where
  linked : Linked p chain d t vs image args fee
  localRecord : CallPayload.parse d.exchange.localPayload = some (parts d t image args fee)
  submitted : CallPayload.parse d.exchange.draft.payload = some (parts d t image args fee)
  wire : c.fields t.request.body "transaction_payload_b64" =
    some (SignatureEncoding.encode (bare (parts d t image args fee)))
  identity : c.fields t.request.body "authority" =
    some (I105.Projection.render chain (parts d t image args fee).authority)
  owner : (parts d t image args fee).authority = AccountHeader.identifier (derive c.sk).val
  network : (parts d t image args fee).network = t.request.network ∧
    RequestSigning.identifier d.sent.net = d.exchange.nativeNetwork
  creation : c.fields t.request.body "creation_time_ms" = some (toString (parts d t image args fee).created)
  ttl : (parts d t image args fee).ttl = 900000 ∧
    c.fields t.request.body "transaction_ttl_ms" = some (toString (parts d t image args fee).ttl)
  decodedFee : (c.fields t.request.body "fee_payment").bind d.input.readFee = some d.prep.stable.fee
  limits : PayloadFee.recover fee = (d.prep.stable.gas,PayloadFee.rows d.prep.stable.fee)
  quote : CallBudget.SafeQuote d.prep.stable.gas d.prep.stable.fee
  feeSize : fee.length ≤ 266
  verified : EdDelivery.Checked d.sent.tx c.sk (derive c.sk)
    (PayloadHash.signing (bare (parts d t image args fee))) sig
  field : c.fields t.request.body "signature_b64" = some sig
  outer : EdDelivery.Checked d.sent.http c.sk (derive c.sk)
    (CanonicalRequest.signed BodyHash.digest t.request) d.sent.wire.headers.signature

theorem linked (cert : Certificate chain d t vs sig) (ok : Linked p chain d t vs image args fee) :
    Signed p chain d t vs sig image args fee := by
  have input := cert.target.mixed.input
  have browser := cert.browser
  have verify := cert.signed
  obtain ⟨_,_,_,ttl,_,cap,_,_,_,safe⟩ := browser.budget
  have limit := PayloadFee.recovered safe cap ok.payment
  refine ⟨ok,CallPayload.exact.mpr ⟨ok.fits,ok.localBytes⟩,
    CallPayload.exact.mpr ⟨ok.fits,ok.submitted⟩,?_,?_,?_,?_,?_,?_,?_,
    limit.1,safe,limit.2,?_,?_,?_⟩
  · rw [input,ok.localBytes]; exact verify.field
  · rw [input]; exact cert.authority
  · exact congrArg (fun key : SigningBoundary.Seed => AccountHeader.identifier key.val)
      verify.verified.confirmed.profile
  · exact ⟨by rw [input]; rfl,browser.evidence.network⟩
  · rw [input]; exact browser.created
  · rw [input]; exact ⟨ttl,browser.ttl⟩
  · rw [input]; exact browser.decodedFee
  · rw [ok.submitted]; exact verify.transaction
  · rw [input]; exact verify.verified.confirmed.field
  · rw [input]; exact verify.request

theorem exact (cert : Certificate chain d t vs sig) :
    inspect p chain d t image = true ↔ ∃ a f, Signed p chain d t vs sig image a f := by
  rw [cert.compare]
  exact ⟨fun ⟨a,f,h⟩ => ⟨a,f,linked cert h⟩,fun ⟨a,f,h⟩ => ⟨a,f,h.linked⟩⟩

def reference (raw : Bytes) := hex (transactionId raw)

theorem admitted (ok : Signed p chain d t vs sig image args fee) {r : Response}
    (yes : BrowserSubmission.checks d (reference d.exchange.localPayload) r = true) :
    let expected := reference (bare (parts d t image args fee))
    r.stable = d.prep.stable ∧ r.tx = expected ∧ r.entry = expected ∧
      r.receiptTx = expected ∧ r.receiptEntry = expected := by
  obtain ⟨_,stable,_,_,_,hashes⟩ := (BrowserSubmission.admitted ..).mp yes
  rw [← ok.linked.localBytes] at hashes
  exact ⟨stable,hashes⟩

end SoraSwap.PayloadReceipt
