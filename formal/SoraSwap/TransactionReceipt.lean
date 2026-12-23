/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TransactionOnce
import SoraSwap.PayloadHash
import SoraSwap.WireProjection

/-! Bind every reservation to the inner signature on Iroha's marked
transaction digest. No uniqueness assumption about signatures or hashes. -/
namespace SoraSwap.TransactionReceipt
open SigningFiles (Bytes)
open WireList (Capture Public project verify item)
open TransactionOnce (Stamp Book reserve stamp)
open PostedHistory (Batch)
open DetachedSigning.Projection (digest)
open CanonicalRequest (Request)
open RequestSigning.Projection (Network)
open SignatureEncoding (encode)
open SignerTimeline (Population)

variable {n m : Nat} {chain : UInt16} {net : Network} {pub alt : Public}
  {b : Batch n} {a : Batch m} {bs cs : List (Batch n)} {v u : Capture}
  {vs us : List Capture} {i j k l : Nat} {q r : Request} {blake : Bytes → Bytes}
  {used next prior : Book}

def aligned (blake : Bytes → Bytes) (vs : List Capture) :=
  vs.all fun v => decide (digest blake v.frame.payload = PayloadHash.signing v.frame.payload)

def admitReceipts (chain : UInt16) (net : Network) (pub : Public)
    (used : Book) (bs : List (Batch n)) (vs : List Capture) : Option Book :=
  if verify chain net pub bs vs && aligned pub.blake vs then
    reserve PayloadHash.digest used vs
  else none

theorem exactDigest : aligned blake vs = true ↔
    ∀ v ∈ vs, digest blake v.frame.payload = PayloadHash.signing v.frame.payload := by
  simp only [aligned,List.all_eq_true,decide_eq_true_eq]

theorem fixed (vs : List Capture) : aligned PayloadHash.digest vs = true :=
  exactDigest.mpr fun _ _ => rfl

theorem accepted : admitReceipts chain net pub used bs vs = some next ↔
    verify chain net pub bs vs = true ∧ aligned pub.blake vs = true ∧
    reserve PayloadHash.digest used vs = some next := by
  simp only [admitReceipts,Bool.and_eq_true]
  split <;> simp_all

theorem verified (pass : admitReceipts chain net pub used bs vs = some next)
    (pos : vs[k]? = some v) :
    ∃ b i q sig, bs[k]? = some b ∧ b.tag = some (i,q) ∧ q.body = v.body ∧
      stamp PayloadHash.digest v = (encode (pub.key i).val,PayloadHash.signing v.frame.payload) ∧
      BodyCodec.decode q.body "signature_b64" = some sig ∧
      EdDelivery.Evidence (pub.key i) (PayloadHash.signing v.frame.payload) sig ∧
      EdDelivery.Evidence (pub.key i) (CanonicalRequest.signed (pub.sha i) q) v.frame.headers.signature := by
  obtain ⟨wire,matchDigest,_⟩ := accepted.mp pass
  obtain ⟨b,slot,checked⟩ := WireList.slot wire pos
  obtain ⟨i,q,tag,body,ok⟩ := WireList.item_iff.mp checked
  obtain ⟨_,identity,_,⟨sig,inner,good⟩,outer⟩ := WireCheck.accepted.mp ok
  obtain ⟨_,_,_,pk,_⟩ := of_decide_eq_true identity
  change EdDelivery.Evidence _ (digest _ _) _ at good
  rw [exactDigest.mp matchDigest v (List.mem_of_getElem? pos)] at good
  exact ⟨b,i,q,sig,slot,tag,body,Prod.ext pk rfl,inner,good,outer⟩

def Sized (used : Book) :=
  ∀ token ∈ used, token.1.length = 44 ∧ token.2.length = 32

theorem sized (pass : admitReceipts chain net pub used bs vs = some next)
    (before : Sized used) : Sized next := by
  intro token mem
  rcases (TransactionOnce.retained (accepted.mp pass).2.2 _).mp mem with old|⟨v,hit,rfl⟩
  · exact before token old
  obtain ⟨k,pos⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨_,i,_,_,_,_,_,eq,_⟩ := verified pass pos
  rw [eq]
  exact ⟨by rw [Prod.fst,(SignatureEncoding.shape _).1,(pub.key i).property],
    PayloadHash.signing_length _⟩

theorem fromBody (left : item chain net pub a v = true)
    (right : item chain net alt b u = true) (body : v.body = u.body) :
    v.frame.headers.publicKey = u.frame.headers.publicKey ∧ v.frame.payload = u.frame.payload := by
  obtain ⟨i,q,_,eq,ok⟩ := WireList.item_iff.mp left
  obtain ⟨j,r,_,same,pass⟩ := WireList.item_iff.mp right
  obtain ⟨_,one,route,_⟩ := WireCheck.accepted.mp ok
  obtain ⟨_,two,path,_⟩ := WireCheck.accepted.mp pass
  obtain ⟨_,_,id,key,_⟩ := of_decide_eq_true one
  obtain ⟨_,_,id',key',_⟩ := of_decide_eq_true two
  obtain ⟨_,_,_,_,_,_,pay,_⟩ := of_decide_eq_true route
  obtain ⟨_,_,_,_,_,_,pay',_⟩ := of_decide_eq_true path
  rw [eq.trans (body.trans same.symm)] at id pay
  have raw := congrArg (fun t => SigningKeys.Projection.decode t.toList) (Option.some.inj (id.symm.trans id'))
  simp only [String.toList_ofList,(SigningKeys.decode_digits false _).1,Option.some.injEq] at raw
  exact ⟨key.trans ((congrArg encode raw).trans key'.symm),
    SignatureEncoding.encode_injective (Option.some.inj (pay.symm.trans pay'))⟩

theorem sameBody (left : item chain net pub a v = true)
    (right : item chain net alt b u = true) (body : v.body = u.body) :
    stamp blake v = stamp blake u := by
  obtain ⟨key,payload⟩ := fromBody left right body
  exact Prod.ext key (congrArg (digest blake) payload)

end SoraSwap.TransactionReceipt
