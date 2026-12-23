/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NoticeWire
import SoraSwap.NoticePrefix

/-!
Checkpoint mixed-role receipts at any observation boundary. The prefix
keeps its original release context. The suffix consumes the remaining
captures from the intermediate book and may rely on earlier releases.
-/
namespace SoraSwap.NoticeWirePrefix

open NoticeWire (Passed bound)
open NoticeTrace (Entry steps notices)
open MultiSigner (events)
open PostedHistory (Batch)
open WireList (Capture project)
open RequestSigning.Projection (Network)
open SignerTimeline (Population)
open TransactionReceipt (admitReceipts)
open TransactionOnce (Book stamp)

variable {n m : Nat} {p q : Population} {env : SourceBatch.Inputs n}
  {ins : PrincipalAudit.Inputs p} {guard : SettlementPrivacy.Policy}
  {initial : Ledger.State n} {used mid next : Book} {chain : UInt16} {net : Network}
  {xs l r : List (Entry p n)} {vs us : List Capture} {b : Batch n} {v : Capture}

theorem cut (h : Passed chain net env ins guard initial used next xs vs) (loc : xs = l ++ r) :
    ∃ mid, Passed chain net env ins guard initial used mid l (vs.take (notices l).length) ∧
      admitReceipts chain net (project p) mid (notices r)
        (vs.drop (notices l).length) = some next := by
  have batches : notices xs = notices l ++ notices r := by simp [loc,notices]
  have observed : steps xs = steps l ++ steps r := by simp [loc,steps]
  have ev : events (steps xs) = events (steps l) ++ events (steps r) := by simp [observed,events]
  have len := WireList.length (TransactionReceipt.accepted.mp h.reserved).1
  rw [batches,List.length_append] at len
  have length : (notices l).length = (vs.take (notices l).length).length := by
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have receipts := h.reserved
  rw [batches,← List.take_append_drop (notices l).length vs,TransactionBatch.joined length,
    Option.bind_eq_some_iff] at receipts
  obtain ⟨point,first,second⟩ := receipts
  have status := h.status
  rw [loc,NoticeTrace.append,Bool.and_eq_true] at status
  have privacy := h.privacy
  rw [ev,SettlementPrivacy.append,Bool.and_eq_true] at privacy
  refine ⟨point,⟨h.network,status.1,?_,privacy.1,?_,?_,?_,first⟩,second⟩
  · intro before x after split
    exact h.timed before x (after ++ steps r) (by rw [observed,split,List.append_assoc,List.cons_append])
  · intro e seen
    exact h.clean _ (by rw [ev]; exact List.mem_append_left _ seen)
  · intro batch seen
    have sent := h.released batch (by rw [batches]; exact List.mem_append_left _ seen)
    cases tag : batch.tag with
    | none => simp [bound,tag] at sent
    | some pair =>
      obtain ⟨k,req⟩ := pair
      simp only [bound,tag,Option.any_some,ev,List.all_append,Bool.and_eq_true] at sent ⊢
      exact ⟨sent.1.1,sent.2.1⟩
  · apply h.shared.slice
    · simp only [observed,SignerAudit.inputs,List.filterMap_append]
      exact List.subset_append_left _ _
    · rw [batches]
      exact List.sublist_append_left _ _

theorem apart (h : Passed chain net env ins guard initial used next xs vs) (loc : xs = l ++ r)
    (seen : b ∈ notices l) :
    ∀ y ∈ notices r, SharedCheck.request p.verification b ≠ SharedCheck.request p.verification y ∧
      SharedCheck.message p.verification p.sha b ≠ SharedCheck.message p.verification p.sha y := by
  have split : notices xs = notices l ++ notices r := by simp [loc,notices]
  intro y later
  have req := h.shared.requests
  have msg := h.shared.messages
  rw [split,List.map_append,List.nodup_append] at req msg
  exact ⟨req.2.2 _ (List.mem_map_of_mem seen) _ (List.mem_map_of_mem later),
    msg.2.2 _ (List.mem_map_of_mem seen) _ (List.mem_map_of_mem later)⟩

/-- The second receipt list can have a different signer population,
    account space and role policy. Only the receipt book carries over. -/
theorem continued {bs : List (Batch m)}
    (first : Passed chain net env ins guard initial used mid xs vs)
    (second : admitReceipts chain net (project q) mid bs us = some next) (seen : v ∈ vs) :
    stamp PayloadHash.digest v ∈ next ∧
      ∀ u ∈ us, stamp PayloadHash.digest v ≠ stamp PayloadHash.digest u ∧ v.body ≠ u.body := by
  obtain ⟨front,_,saved⟩ := TransactionReceipt.accepted.mp first.reserved
  obtain ⟨back,_,added⟩ := TransactionReceipt.accepted.mp second
  have spent := TransactionOnce.spent saved seen
  refine ⟨(TransactionOnce.retained added _).mpr (.inl spent),?_⟩
  intro u later
  have diff : stamp PayloadHash.digest v ≠ stamp PayloadHash.digest u :=
    fun eq => (TransactionOnce.seen added).2.2 _ later (eq ▸ spent)
  obtain ⟨_,pos⟩ := List.mem_iff_getElem?.mp seen
  obtain ⟨_,other⟩ := List.mem_iff_getElem?.mp later
  obtain ⟨_,_,valid⟩ := WireList.slot front pos
  obtain ⟨_,_,checked⟩ := WireList.slot back other
  exact ⟨diff,fun eq => diff (TransactionReceipt.sameBody valid checked eq)⟩

theorem retained (h : Passed chain net env ins guard initial used next xs vs) (loc : xs = l ++ r)
    (seen : v ∈ vs.take (notices l).length) :
    stamp PayloadHash.digest v ∈ next ∧
      ∀ u ∈ vs.drop (notices l).length,
        stamp PayloadHash.digest v ≠ stamp PayloadHash.digest u ∧ v.body ≠ u.body := by
  obtain ⟨_,pre,post⟩ := cut h loc
  exact continued pre post seen

theorem across {other : SourceBatch.Inputs m} {inputs : PrincipalAudit.Inputs q}
    {policy : SettlementPrivacy.Policy} {opening : Ledger.State m} {ys : List (Entry q m)}
    (first : Passed chain net env ins guard initial used mid xs vs)
    (second : Passed chain net other inputs policy opening mid next ys us) (seen : v ∈ vs) :
    stamp PayloadHash.digest v ∈ next ∧
      ∀ u ∈ us, stamp PayloadHash.digest v ≠ stamp PayloadHash.digest u ∧ v.body ≠ u.body := by
  exact continued first second.reserved seen

end SoraSwap.NoticeWirePrefix
