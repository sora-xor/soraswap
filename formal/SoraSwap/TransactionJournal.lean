/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TransactionBatch
import SoraSwap.AttemptRollback

/-! Group the application ledger and the used transaction list into a
single checkpoint. The first checkpoint must include any prior spends. -/
namespace SoraSwap.TransactionJournal
open MultiSigner (Step events ledger)
open SignerTimeline (Population)
open PostedHistory (Batch posted)
open WireList (Capture project verify)
open TransactionOnce (Book stamp)
open TransactionReceipt (Sized admitReceipts)
open RequestSigning.Projection (Network)

structure Checkpoint (n : Nat) where
  balances : Ledger.State n
  used : Book

variable {n : Nat} {p : Population} {chain : UInt16} {net : Network}
  {xs ys : List (Step p n)} {vs us : List Capture} {v u : Capture}
  {start mid last : Checkpoint n} {k l : Nat} {s : Ledger.State n}

def advance (chain : UInt16) (net : Network) (start : Checkpoint n)
    (xs : List (Step p n)) (vs : List Capture) :=
  (admitReceipts chain net (project p) start.used (posted start.balances xs) vs).map fun used =>
    Checkpoint.mk (ledger start.balances xs) used

theorem accepted : advance chain net start xs vs = some last ↔
    last.balances = ledger start.balances xs ∧
    admitReceipts chain net (project p) start.used (posted start.balances xs) vs = some last.used := by
  rw [advance,Option.map_eq_some_iff]
  constructor
  · rintro ⟨used,pass,rfl⟩
    exact ⟨rfl,pass⟩
  · rintro ⟨eq,pass⟩
    exact ⟨_,pass,by rw [← eq]⟩

theorem empty (valid : start.used.Nodup) :
    advance chain net start ([] : List (Step p n)) [] = some start :=
  accepted.mpr ⟨rfl,TransactionBatch.empty valid⟩

theorem stable (first : advance chain net start xs vs = some mid)
    (second : advance chain net start xs us = some last) : mid = last := by
  obtain ⟨left,a⟩ := accepted.mp first
  obtain ⟨right,b⟩ := accepted.mp second
  have same := TransactionBatch.deterministic a b
  cases mid
  cases last
  simp only [Checkpoint.mk.injEq] at *
  exact ⟨left.trans right.symm,same⟩

theorem normalized : advance chain net start (AttemptRollback.trim start.balances xs) vs =
    advance chain net start xs vs := by
  have same := AttemptRollback.preserved start.balances xs
  rw [advance,advance,← same.balances,← same.orders]

theorem append (first : advance chain net start xs vs = some mid)
    (second : advance chain net mid ys us = some last) :
    advance chain net start (xs ++ ys) (vs ++ us) = some last := by
  obtain ⟨left,a⟩ := accepted.mp first
  obtain ⟨right,b⟩ := accepted.mp second
  rw [accepted,SharedSeries.ledger_append,PostedHistory.append,← left]
  exact ⟨right,TransactionBatch.append a b⟩

theorem consumed (pass : advance chain net start xs vs = some last) :
    last.used = start.used ++ vs.map (stamp PayloadHash.digest) ∧ last.used.Nodup :=
  TransactionOnce.accepted.mp (TransactionReceipt.accepted.mp (accepted.mp pass).2).2.2

theorem checked (pass : advance chain net start xs vs = some last) :
    verify chain net (project p) (posted start.balances xs) vs = true :=
  (TransactionReceipt.accepted.mp (accepted.mp pass).2).1

theorem count (pass : advance chain net start xs vs = some last) :
    last.used.length = start.used.length + (posted start.balances xs).length := by
  rw [(consumed pass).1,List.length_append,List.length_map,WireList.length (checked pass)]

theorem preserves (pass : advance chain net start xs vs = some last)
    (good : Sized start.used) : Sized last.used :=
  TransactionReceipt.sized (accepted.mp pass).2 good

theorem refuse (hit : v ∈ vs) (old : stamp PayloadHash.digest v ∈ start.used) :
    advance chain net start xs vs = none := by
  rw [advance,TransactionBatch.stale hit old]
  rfl

theorem fresh (pass : advance chain net start xs vs = some last)
    (hit : v ∈ vs) :
    stamp PayloadHash.digest v ∉ start.used ∧ stamp PayloadHash.digest v ∈ last.used := by
  have add := (TransactionReceipt.accepted.mp (accepted.mp pass).2).2.2
  exact ⟨(TransactionOnce.seen add).2.2 _ hit,TransactionOnce.spent add hit⟩

theorem paidOnce (first : advance chain net start xs vs = some mid)
    (second : advance chain net mid ys us = some last)
    (one : v ∈ vs) (two : u ∈ us) :
    stamp PayloadHash.digest v ≠ stamp PayloadHash.digest u ∧ v.body ≠ u.body := by
  have disjoint : stamp PayloadHash.digest v ≠ stamp PayloadHash.digest u := by
    intro eq
    exact (fresh second two).1 (eq ▸ (fresh first one).2)
  obtain ⟨_,pos⟩ := List.mem_iff_getElem?.mp one
  obtain ⟨_,slot⟩ := List.mem_iff_getElem?.mp two
  obtain ⟨_,_,a⟩ := WireList.slot (checked first) pos
  obtain ⟨_,_,b⟩ := WireList.slot (checked second) slot
  exact ⟨disjoint,fun eq => disjoint (TransactionReceipt.sameBody a b eq)⟩

end SoraSwap.TransactionJournal
