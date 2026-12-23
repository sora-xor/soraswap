/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TransactionReceipt

namespace SoraSwap.TransactionBatch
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
open TransactionReceipt (aligned admitReceipts)

theorem joined (len : bs.length = vs.length) :
    admitReceipts chain net pub used (bs ++ cs) (vs ++ us) =
      (admitReceipts chain net pub used bs vs).bind
        (fun old => admitReceipts chain net pub old cs us) := by
  apply Option.ext
  intro book
  simp only [Option.bind_eq_some_iff,TransactionReceipt.accepted,WireList.joined len,aligned,
    List.all_append,Bool.and_eq_true,TransactionOnce.append]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,mid,first,last⟩
    exact ⟨mid,⟨a,c,first⟩,b,d,last⟩
  · rintro ⟨mid,⟨a,c,first⟩,b,d,last⟩
    exact ⟨⟨a,b⟩,⟨c,d⟩,mid,first,last⟩

theorem append (front : admitReceipts chain net pub used bs vs = some prior)
    (back : admitReceipts chain net pub prior cs us = some next) :
    admitReceipts chain net pub used (bs ++ cs) (vs ++ us) = some next := by
  rw [joined (WireList.length (TransactionReceipt.accepted.mp front).1),front]
  exact back

theorem empty (good : used.Nodup) :
    admitReceipts chain net pub used ([] : List (Batch n)) [] = some used :=
  TransactionReceipt.accepted.mpr ⟨rfl,rfl,TransactionOnce.empty good⟩

theorem stable (wire : verify chain net pub bs vs = true)
    (other : verify chain net pub bs us = true) :
    vs.map (stamp blake) = us.map (stamp blake) := by
  induction bs generalizing vs us with
  | nil => cases vs <;> cases us <;> simp_all [verify]
  | cons b bs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      cases us with
      | nil => contradiction
      | cons u us =>
        obtain ⟨ok,rest⟩ := Bool.and_eq_true_iff.mp wire
        obtain ⟨again,later⟩ := Bool.and_eq_true_iff.mp other
        obtain ⟨_,_,tag,body,_⟩ := WireList.item_iff.mp ok
        have same := body.symm.trans ((WireList.tagged tag).mp again).1
        rw [List.map_cons,List.map_cons,TransactionReceipt.sameBody ok again same,ih rest later]

theorem deterministic (first : admitReceipts chain net pub used bs vs = some next)
    (second : admitReceipts chain net pub used bs us = some prior) :
    next = prior := by
  obtain ⟨one,_,r⟩ := TransactionReceipt.accepted.mp first
  obtain ⟨two,_,s⟩ := TransactionReceipt.accepted.mp second
  rw [(TransactionOnce.accepted.mp r).1,(TransactionOnce.accepted.mp s).1,stable one two]

theorem unique (first : admitReceipts chain net pub used bs vs = some next)
    (second : verify chain net pub bs us = true)
    (pos : vs[k]? = some v) (slot : us[l]? = some u)
    (same : stamp PayloadHash.digest v = stamp PayloadHash.digest u) : k = l := by
  obtain ⟨one,_,r⟩ := TransactionReceipt.accepted.mp first
  have seen := (TransactionOnce.seen r).2.1
  have size := (List.getElem?_eq_some_iff.mp pos).choose
  apply (List.Nodup.getElem?_inj (by simpa only [List.length_map] using size) seen).mp
  rw [List.getElem?_map,pos,stable one second,List.getElem?_map,slot]
  exact congrArg some same

theorem sameBody (first : admitReceipts chain net pub used bs vs = some next)
    (second : verify chain net pub bs us = true)
    (pos : vs[k]? = some v) (slot : us[l]? = some u) (body : v.body = u.body) : k = l := by
  obtain ⟨_,_,ok⟩ := WireList.slot (TransactionReceipt.accepted.mp first).1 pos
  obtain ⟨_,_,again⟩ := WireList.slot second slot
  exact unique first second pos slot (TransactionReceipt.sameBody ok again body)

theorem independent (p other : Population) :
    admitReceipts chain net
      (project {p with secret := other.secret,json := other.json,fields := other.fields})
      used bs vs = admitReceipts chain net (project p) used bs vs := by
  rfl

theorem stale (hit : v ∈ vs) (old : stamp PayloadHash.digest v ∈ used) :
    admitReceipts chain net pub used bs vs = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro next pass
  have bad := (TransactionReceipt.accepted.mp pass).2.2
  rw [TransactionOnce.stale hit old] at bad
  contradiction

end SoraSwap.TransactionBatch
