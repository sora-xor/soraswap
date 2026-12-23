/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NoticeAudit

/-!
Split an audited stream at any observation boundary. Every committed
notice, including an empty payment, occupies one capture and consumes
one ticket. The suffix starts from the prefix checkpoint. Its signer
evidence can include earlier events from the prefix.
-/
namespace SoraSwap.NoticePrefix

open NoticeAudit (Passed allowed)
open NoticeTrace (Entry steps notices consistent)
open MultiSigner (events ledger)
open PostedHistory (Batch)
open PrincipalCheckpoint (Checkpoint)
open WireList (Capture project)
open RequestSigning.Projection (Network)
open SignerTimeline (Population)
open TransactionReceipt (admitReceipts)
open TransactionOnce (stamp)

variable {n : Nat} {p : Population} {env : SourceBatch.Inputs n}
  {ins : PrincipalAudit.Inputs p} {guard : SettlementPrivacy.Policy}
  {start mid last : Checkpoint n} {chain : UInt16} {net : Network}
  {xs l r : List (Entry p n)} {vs us : List Capture} {b : Batch n} {v : Capture}

theorem cut (h : Passed chain net env ins guard start last xs vs) (loc : xs = l ++ r) :
    ∃ mid, Passed chain net env ins guard start mid l (vs.take (notices l).length) ∧
      admitReceipts chain net (project p) mid.native.used (notices r)
        (vs.drop (notices l).length) = some last.native.used ∧
      PrincipalLimits.run p.verification mid.tickets (notices r) = some last.tickets := by
  have batches : notices xs = notices l ++ notices r := by simp [loc,notices]
  have observed : steps xs = steps l ++ steps r := by simp [loc,steps]
  have ev : events (steps xs) = events (steps l) ++ events (steps r) := by simp [observed,events]
  have len := WireList.length (TransactionReceipt.accepted.mp h.reserved).1
  rw [batches,List.length_append] at len
  have length : (notices l).length = (vs.take (notices l).length).length := by
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have wire := h.reserved
  rw [batches,← List.take_append_drop (notices l).length vs,TransactionBatch.joined length,
    Option.bind_eq_some_iff] at wire
  have book := h.limits
  rw [batches,TicketLedger.split] at book
  obtain ⟨used,head,tail⟩ := wire
  obtain ⟨unused,first,second⟩ := book
  have ok := h.status
  rw [loc,NoticeTrace.append,Bool.and_eq_true] at ok
  have privacy := h.privacy
  rw [ev,SettlementPrivacy.append,Bool.and_eq_true] at privacy
  refine ⟨⟨⟨ledger start.native.balances (steps l),used⟩,unused⟩,
    ⟨h.network,ok.1,?_,privacy.1,?_,?_,?_,rfl,head,first⟩,tail,second⟩
  · intro before x after split
    exact h.timed before x (after ++ steps r) (by rw [observed,split,List.append_assoc,List.cons_append])
  · intro e seen
    exact h.clean _ (by rw [ev]; exact List.mem_append_left _ seen)
  · intro batch seen
    have permit := h.approvals batch (by rw [batches]; exact List.mem_append_left _ seen)
    cases tag : batch.tag with
    | none => simp [allowed,tag] at permit
    | some pair =>
      obtain ⟨k,q⟩ := pair
      simp only [allowed,tag,Option.any_some,ev,List.all_append,Bool.and_eq_true] at permit ⊢
      exact ⟨⟨⟨permit.1.1.1.1,permit.1.1.2.1⟩,permit.1.2⟩,permit.2⟩
  · apply h.shared.slice
    · simp only [observed,SignerAudit.inputs,List.filterMap_append]
      exact List.subset_append_left _ _
    · rw [batches]
      exact List.sublist_append_left _ _

theorem suffix (h : Passed chain net env ins guard start last xs vs) (loc : xs = l ++ r)
    (pre : Passed chain net env ins guard start mid l us) :
    consistent mid.native.balances r = true ∧
    last.native.balances = ledger mid.native.balances (steps r) := by
  have status := h.status
  rw [loc,NoticeTrace.append,← pre.balances,Bool.and_eq_true] at status
  refine ⟨status.2,?_⟩
  rw [h.balances,loc,show steps (l ++ r) = steps l ++ steps r from List.map_append,
    SharedSeries.ledger_append,pre.balances]

/-- A different valid capture list for the same prefix cannot alter its
    closing balances, retained transaction stamps or remaining approvals. -/
theorem deterministic (first : Passed chain net env ins guard start mid l us)
    (second : Passed chain net env ins guard start last l vs) : mid = last := by
  obtain ⟨⟨a,b⟩,t⟩ := mid
  obtain ⟨⟨c,d⟩,u⟩ := last
  have balances : a = c := first.balances.trans second.balances.symm
  have used : b = d := TransactionBatch.deterministic first.reserved second.reserved
  have tickets : t = u := Option.some.inj (first.limits.symm.trans second.limits)
  rw [balances,used,tickets]

theorem remaining (h : Passed chain net env ins guard start last xs vs) (loc : xs = l ++ r)
    (pre : Passed chain net env ins guard start mid l us) :
    last.tickets = mid.tickets.filter (TicketLedger.available p.verification (notices r)) ∧
    last.native.used = mid.native.used ++
      (vs.drop (notices l).length).map (stamp PayloadHash.digest) := by
  obtain ⟨point,left,wire,book⟩ := cut h loc
  rw [deterministic pre left]
  exact ⟨TicketLedger.stable book,
    (TransactionOnce.accepted.mp (TransactionReceipt.accepted.mp wire).2.2).1⟩

/-- Even an empty commit consumes its full approval. Neither the same
    request nor its signing message can recur under the same public key. -/
theorem consumed (h : Passed chain net env ins guard start last xs vs) (loc : xs = l ++ r)
    (seen : b ∈ notices l) :
    ∃ t ∈ start.tickets, SharedCheck.request p.verification b = some (PrincipalLimits.identity t) ∧
      (∀ bucket, PrincipalLimits.cost bucket b.ops ≤ PrincipalLimits.limit t bucket) ∧
      (∀ other ∈ last.tickets, PrincipalLimits.identity other ≠ PrincipalLimits.identity t) ∧
      ∀ y ∈ notices r, SharedCheck.request p.verification b ≠ SharedCheck.request p.verification y ∧
        SharedCheck.message p.verification p.sha b ≠ SharedCheck.message p.verification p.sha y := by
  have split : notices xs = notices l ++ notices r := by simp [loc,notices]
  have member : b ∈ notices xs := by rw [split]; exact List.mem_append_left _ seen
  obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨i,v,t,receipt⟩ := NoticeAudit.reserve h slot
  refine ⟨t,receipt.initial,?_,receipt.covered,receipt.consumed,?_⟩
  · simp [SharedCheck.request,receipt.tag,PrincipalLimits.identity,receipt.signer]
  · intro y later
    have req := h.shared.requests
    have msg := h.shared.messages
    rw [split,List.map_append,List.nodup_append] at req msg
    exact ⟨req.2.2 _ (List.mem_map_of_mem seen) _ (List.mem_map_of_mem later),
      msg.2.2 _ (List.mem_map_of_mem seen) _ (List.mem_map_of_mem later)⟩

/-- Every prefix capture remains reserved at the end. Reusing the signed
    body later would also reuse the transaction stamp. -/
theorem retained (h : Passed chain net env ins guard start last xs vs) (loc : xs = l ++ r)
    (seen : v ∈ vs.take (notices l).length) :
    stamp PayloadHash.digest v ∈ last.native.used ∧
      ∀ u ∈ vs.drop (notices l).length,
        stamp PayloadHash.digest v ≠ stamp PayloadHash.digest u ∧ v.body ≠ u.body := by
  obtain ⟨_,pre,post,_⟩ := cut h loc
  obtain ⟨front,_,first⟩ := TransactionReceipt.accepted.mp pre.reserved
  obtain ⟨back,_,second⟩ := TransactionReceipt.accepted.mp post
  have spent := TransactionOnce.spent first seen
  refine ⟨(TransactionOnce.retained second _).mpr (.inl spent),?_⟩
  intro u later
  have apart : stamp PayloadHash.digest v ≠ stamp PayloadHash.digest u :=
    fun eq => (TransactionOnce.seen second).2.2 _ later (eq ▸ spent)
  obtain ⟨_,pos⟩ := List.mem_iff_getElem?.mp seen
  obtain ⟨_,other⟩ := List.mem_iff_getElem?.mp later
  obtain ⟨_,_,valid⟩ := WireList.slot front pos
  obtain ⟨_,_,checked⟩ := WireList.slot back other
  exact ⟨apart,fun eq => apart (TransactionReceipt.sameBody valid checked eq)⟩

end SoraSwap.NoticePrefix
