/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WireMatch
import SoraSwap.PostedHistory

/-! Check the ordered list of HTTP observations against the actual
posted request tags. Require the full body to identify its batch. -/
namespace SoraSwap.WireList
open SigningBoundary (Seed)
open SigningFiles (Bytes)
open CanonicalRequest (Request Accepted signed)
open RequestSigning.Projection (Network Headers)
open Authority.Projection (authority)
open AccountHeader (identifier)
open I105Readings.Projection (decode resolve)
open SignerTimeline (Population)
open BrowserSubmission (Delivery)
open SignatureEncoding (encode)
open DetachedSigning.Projection (digest)
open WireCheck (View view check)
open PostedHistory (Batch)

structure Public where
  blake : Bytes → Bytes
  sha : Nat → Bytes → Bytes
  key : Nat → Seed

def project (p : Population) : Public := ⟨p.blake,p.sha,p.verification⟩

structure Capture where
  body : Bytes
  frame : View

def capture {c : SignedCalls.Context} (d : Delivery c) : Capture :=
  ⟨d.sent.wire.body,view d⟩

variable {n : Nat} {chain : UInt16} {net : Network} {pub : Public}
  {b a : Batch n} {bs cs : List (Batch n)} {v u : Capture} {vs us : List Capture}
  {i j k : Nat} {q r : Request}

def item (chain : UInt16) (net : Network) (pub : Public) (b : Batch n) (v : Capture) :=
  b.tag.any fun (i,q) => decide (q.body = v.body) &&
    check chain net pub.blake (pub.sha i) (pub.key i) q v.frame

def verify (chain : UInt16) (net : Network) (pub : Public) :
    List (Batch n) → List Capture → Bool
  | [],[] => true
  | b :: bs,v :: vs => item chain net pub b v && verify chain net pub bs vs
  | _,_ => false

theorem item_iff : item chain net pub b v = true ↔
    ∃ i q, b.tag = some (i,q) ∧ q.body = v.body ∧
      check chain net pub.blake (pub.sha i) (pub.key i) q v.frame = true := by
  simp only [item,Option.any_eq_true,Prod.exists,Bool.and_eq_true,decide_eq_true_eq]

theorem tagged (tag : b.tag = some (i,q)) :
    item chain net pub b v = true ↔ q.body = v.body ∧
      check chain net pub.blake (pub.sha i) (pub.key i) q v.frame = true := by
  simp only [item,tag,Option.any_some,Bool.and_eq_true,decide_eq_true_eq]

theorem length (ok : verify chain net pub bs vs = true) : bs.length = vs.length := by
  induction bs generalizing vs with
  | nil => cases vs <;> simp_all [verify]
  | cons b bs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs => exact congrArg Nat.succ (ih (Bool.and_eq_true_iff.mp ok).2)

theorem atIndex (ok : verify chain net pub bs vs = true) (hit : bs[k]? = some b) :
    ∃ v, vs[k]? = some v ∧ item chain net pub b v = true := by
  induction bs generalizing vs k with
  | nil => simp at hit
  | cons a bs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp ok
      cases k with
      | zero =>
        cases Option.some.inj hit
        exact ⟨v,rfl,one⟩
      | succ k => exact ih tail (k := k) hit

theorem member (ok : verify chain net pub bs vs = true) (hit : b ∈ bs) :
    ∃ k : Nat, ∃ v, bs[k]? = some b ∧ vs[k]? = some v ∧ item chain net pub b v = true := by
  obtain ⟨k,pos⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨v,slot,valid⟩ := atIndex ok pos
  exact ⟨k,v,pos,slot,valid⟩

theorem slot (ok : verify chain net pub bs vs = true) (hit : vs[k]? = some v) :
    ∃ b, bs[k]? = some b ∧ item chain net pub b v = true := by
  have shorter : k < bs.length := by rw [length ok]; exact List.getElem?_eq_some_iff.mp hit |>.choose
  obtain ⟨u,h,valid⟩ := atIndex ok (List.getElem?_eq_getElem shorter)
  cases Option.some.inj (hit.symm.trans h)
  exact ⟨_,List.getElem?_eq_getElem shorter,valid⟩

theorem joined (len : bs.length = vs.length) :
    verify chain net pub (bs ++ cs) (vs ++ us) =
      (verify chain net pub bs vs && verify chain net pub cs us) := by
  induction bs generalizing vs with
  | nil => cases vs <;> simp_all [verify]
  | cons b bs ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      rw [List.cons_append,List.cons_append,verify,verify,ih (Nat.succ.inj len),Bool.and_assoc]

/-- Recover the request from the full observed body, fixed endpoint,
network, nonce and the injective decimal encoding of its timestamp. -/
theorem recover (left : item chain net pub a v = true) (right : item chain net pub b u = true)
    (first : a.tag = some (i,q)) (second : b.tag = some (j,r))
    (body : v.body = u.body) (time : v.frame.headers.timestamp = u.frame.headers.timestamp)
    (nonce : v.frame.headers.nonce = u.frame.headers.nonce) :
    q = r ∧ pub.key i = pub.key j := by
  obtain ⟨qa,qok⟩ := (tagged first).mp left
  obtain ⟨rb,rok⟩ := (tagged second).mp right
  obtain ⟨qnet,_,qroute,_⟩ := WireCheck.accepted.mp qok
  obtain ⟨rnet,_,rroute,_⟩ := WireCheck.accepted.mp rok
  obtain ⟨qm,qp,qs,_,_,_,_,qt,qn⟩ := of_decide_eq_true qroute
  obtain ⟨rm,rp,rs,_,_,_,_,rt,rn⟩ := of_decide_eq_true rroute
  have same : q = r := by
    have network := (of_decide_eq_true qnet).1.trans (of_decide_eq_true rnet).1.symm
    have equal := qa.trans (body.trans rb.symm)
    have stamp := CanonicalRequest.decimal_inj _ _ (qt.symm.trans (time.trans rt))
    have fresh := qn.symm.trans (nonce.trans rn)
    cases q
    cases r
    simp_all only
  subst r
  have id := (WireCheck.accepted.mp qok).2.1
  have alt := (WireCheck.accepted.mp rok).2.1
  obtain ⟨_,_,pk,_,_⟩ := of_decide_eq_true id
  obtain ⟨_,_,key,_,_⟩ := of_decide_eq_true alt
  have raw := congrArg (fun t => SigningKeys.Projection.decode t.toList) (Option.some.inj (pk.symm.trans key))
  simp only [String.toList_ofList,(SigningKeys.decode_digits false _).1,Option.some.injEq] at raw
  exact ⟨rfl,Subtype.ext raw⟩

end SoraSwap.WireList
