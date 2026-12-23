/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WireList

/-! The public verifier reads request tags and captures. It never reads
the operations of a batch or a population's private signing inputs.
Authorization of the operations requires the separate history check. -/
namespace SoraSwap.WireProjection

open PostedHistory (Batch)
open WireList (Public Capture project item verify)
open RequestSigning.Projection (Network)
open SignerTimeline (Population)
open CanonicalRequest (Request)

variable {n m : Nat} {chain other : UInt16} {net next : Network}
  {pub alt : Public} {p t : Population} {b : Batch n} {a : Batch m}
  {bs : List (Batch n)} {cs : List (Batch m)} {v : Capture} {vs : List Capture}
  {i : Nat} {q : Request}

theorem item_eq (tag : b.tag = a.tag)
    (payload : pub.blake v.frame.payload = alt.blake v.frame.payload)
    (used : ∀ i q, b.tag = some (i,q) →
      pub.key i = alt.key i ∧ pub.sha i q.body = alt.sha i q.body) :
    item chain net pub b v = item chain net alt a v := by
  cases h : b.tag with
  | none => simp only [item,← tag,h,Option.any_none]
  | some pair =>
    obtain ⟨j,r⟩ := pair
    obtain ⟨key,body⟩ := used j r h
    simp only [item,← tag,h,Option.any_some,WireCheck.check,WireCheck.input,
      DetachedSigning.Projection.digest,CanonicalRequest.signed,key,body,payload]

theorem observed (tags : bs.map Batch.tag = cs.map Batch.tag)
    (payload : ∀ v ∈ vs, pub.blake v.frame.payload = alt.blake v.frame.payload)
    (used : ∀ i q, some (i,q) ∈ bs.map Batch.tag →
      pub.key i = alt.key i ∧ pub.sha i q.body = alt.sha i q.body) :
    verify chain net pub bs vs = verify chain net alt cs vs := by
  induction bs generalizing cs vs with
  | nil =>
    cases cs with
    | nil => cases vs <;> rfl
    | cons => contradiction
  | cons b bs ih =>
    cases cs with
    | nil => contradiction
    | cons a cs =>
      obtain ⟨tag,rest⟩ := List.cons.inj tags
      cases vs with
      | nil => rfl
      | cons v vs =>
        rw [verify,verify,item_eq tag (payload v List.mem_cons_self)
          (fun i q h => used i q (by rw [← h]; exact List.mem_cons_self)),
          ih rest (fun w hit => payload w (.tail _ hit))
            (fun i q hit => used i q (.tail _ hit))]

theorem tags (same : bs.map Batch.tag = cs.map Batch.tag) :
    verify chain net pub bs vs = verify chain net pub cs vs := by
  exact observed same (fun _ _ => rfl) (fun _ _ _ => ⟨rfl,rfl⟩)

theorem independent (payload : ∀ v ∈ vs, p.blake v.frame.payload = t.blake v.frame.payload)
    (used : ∀ i q, some (i,q) ∈ bs.map Batch.tag →
      p.verification i = t.verification i ∧ p.sha i q.body = t.sha i q.body) :
    verify chain net (project p) bs vs = verify chain net (project t) bs vs := by
  exact observed rfl payload used

theorem privateInputs (p data : Population) :
    verify chain net (project {p with secret := data.secret, json := data.json, fields := data.fields})
      bs vs = verify chain net (project p) bs vs := by
  rfl

theorem agreement (left : verify chain net (project p) bs vs = true)
    (right : verify other next (project t) bs vs = true)
    (hit : b ∈ bs) (tag : b.tag = some (i,q)) :
    p.verification i = t.verification i := by
  obtain ⟨k,v,pos,slot,one⟩ := WireList.member left hit
  obtain ⟨u,atSlot,two⟩ := WireList.atIndex right pos
  cases Option.some.inj (slot.symm.trans atSlot)
  have first := (WireCheck.accepted.mp ((WireList.tagged tag).mp one).2).2.1
  have second := (WireCheck.accepted.mp ((WireList.tagged tag).mp two).2).2.1
  obtain ⟨_,_,_,x,_⟩ := of_decide_eq_true first
  obtain ⟨_,_,_,y,_⟩ := of_decide_eq_true second
  exact Subtype.ext (SignatureEncoding.encode_injective (x.symm.trans y))

end SoraSwap.WireProjection
