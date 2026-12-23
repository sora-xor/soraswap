/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TransactionReceipt
import SoraSwap.PayloadReceipt

/-! The external transaction identifier is computed on the encoded entry.
The inner signature is checked on the marked digest of the bare payload.
The only equality used to connect the two inputs is equality of bytes. -/
namespace SoraSwap.CarrierIdentity
open SigningFiles (Bytes)
open WireList (Capture Public capture item)
open RequestSigning.Projection (Network)
open PostedHistory (Batch)
open TransactionOnce (Book stamp)
open BrowserSubmission (Delivery Response)
open PayloadBinding (parts)
open CallPayload (bare entry transactionId)
open PayloadReceipt (reference)
open ArgumentHash (hex)

def key (v : Capture) := transactionId v.frame.payload

def read (body : Bytes) : Option Bytes :=
  ((BodyCodec.decode body "transaction_payload_b64").bind SignatureEncoding.decode).map transactionId

variable {m n k : Nat} {chain : UInt16} {net : Network} {pub alt : Public}
  {a : Batch m} {b : Batch n} {bs : List (Batch n)} {v u : Capture} {vs : List Capture}
  {used next : Book} {c : SignedCalls.Context} {d : Delivery c} {r : Response}

theorem marked (v : Capture) :
    (key v).length = 32 ∧ ∃ front b, front.length = 31 ∧
      PayloadHash.digest (entry v.frame.payload) = front ++ [b] ∧
      key v = front ++ [b ||| 1] ∧ (b ||| 1).toNat % 2 = 1 := by
  exact ⟨PayloadHash.signing_length _,PayloadHash.marked _⟩

theorem fromBody (ok : item chain net pub b v = true) :
    BodyCodec.decode v.body "transaction_payload_b64" = some (SignatureEncoding.encode v.frame.payload) ∧
    read v.body = some (key v) := by
  obtain ⟨_,_,_,body,checked⟩ := WireList.item_iff.mp ok
  obtain ⟨_,_,_,_,_,_,payload,_⟩ := of_decide_eq_true (WireCheck.accepted.mp checked).2.2.1
  rw [body] at payload
  exact ⟨payload,by simp only [read,payload,Option.bind_some,SignatureEncoding.round_trip,Option.map_some,key]⟩

theorem sameBody (left : item chain net pub a v = true)
    (right : item chain net alt b u = true) (same : v.body = u.body) : key v = key u := by
  exact congrArg transactionId (TransactionReceipt.fromBody left right same).2

theorem verified (pass : TransactionReceipt.admitReceipts chain net pub used bs vs = some next)
    (pos : vs[k]? = some v) :
    ∃ b i q sig, bs[k]? = some b ∧ b.tag = some (i,q) ∧ q.body = v.body ∧
      read q.body = some (key v) ∧
      stamp PayloadHash.digest v = (SignatureEncoding.encode (pub.key i).val,PayloadHash.signing v.frame.payload) ∧
      BodyCodec.decode q.body "signature_b64" = some sig ∧
      EdDelivery.Evidence (pub.key i) (PayloadHash.signing v.frame.payload) sig ∧
      EdDelivery.Evidence (pub.key i) (CanonicalRequest.signed (pub.sha i) q) v.frame.headers.signature := by
  obtain ⟨b,i,q,sig,slot,tag,body,evidence⟩ := TransactionReceipt.verified pass pos
  obtain ⟨_,_,ok⟩ := WireList.slot (TransactionReceipt.accepted.mp pass).1 pos
  exact ⟨b,i,q,sig,slot,tag,body,by rw [body]; exact (fromBody ok).2,evidence⟩

theorem admitted (yes : BrowserSubmission.checks d (reference d.exchange.localPayload) r = true) :
    let expected := hex (key (capture d))
    r.stable = d.prep.stable ∧ r.tx = expected ∧ r.entry = expected ∧
      r.receiptTx = expected ∧ r.receiptEntry = expected := by
  obtain ⟨_,stable,_,_,_,hashes⟩ := (BrowserSubmission.admitted ..).mp yes
  exact ⟨stable,hashes⟩

/-- A public capture can be matched by its exact body. The browser and
public decoder need agree only on the payload field of this request. -/
theorem delivered (ok : item chain net pub b v = true) (same : v.body = d.sent.req.body)
    (codec : BodyCodec.decode d.sent.req.body "transaction_payload_b64" =
      c.fields d.sent.req.body "transaction_payload_b64") :
    v.frame.payload = d.exchange.localPayload ∧ key v = key (capture d) := by
  obtain ⟨_,sent⟩ := d.sent.evidence
  have pay := (fromBody ok).1
  rw [same,codec,sent.payload,← sent.matchPayload] at pay
  have eq := SignatureEncoding.encode_injective (Option.some.inj pay.symm)
  exact ⟨eq,congrArg transactionId eq⟩

theorem approved {p : IdSyntax.Profile} {t : AssetIntent.Ticket} {values : AssetValues.Values}
    {sig : String} {image fee : Bytes} {args : Option Bytes}
    (signed : PayloadReceipt.Signed p chain d t values sig image args fee)
    (bytes : v.frame.payload = d.exchange.localPayload)
    (yes : BrowserSubmission.checks d (reference d.exchange.localPayload) r = true) :
    let raw := bare (parts d t image args fee)
    v.frame.payload = raw ∧ raw = d.exchange.draft.payload ∧ entry raw ≠ raw ∧
      key v = transactionId raw ∧ r.stable = d.prep.stable ∧ r.tx = hex (key v) ∧
      r.entry = hex (key v) ∧ r.receiptTx = hex (key v) ∧ r.receiptEntry = hex (key v) := by
  have raw := bytes.trans signed.linked.localBytes.symm
  have id := congrArg transactionId raw
  refine ⟨raw,signed.linked.submitted,(CallPayload.messages signed.linked.fits).2.2,id,?_⟩
  rw [key,id]
  exact PayloadReceipt.admitted signed yes

end SoraSwap.CarrierIdentity
