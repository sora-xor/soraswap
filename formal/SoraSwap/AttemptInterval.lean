/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AttemptLift

namespace SoraSwap.AttemptInterval
open Ledger (State Op)
open MultiSigner (Step Call events ledger journal)
open SignerTimeline (Population Event)
open PostedHistory (Batch posted batch)

variable {n : Nat} {p : Population} {s t u : State n} {op : Op n}
  {xs ys left right : List (Step p n)} {a : Step p n} {c : Call n}
  {prior es : List (Event p)} {b : Batch n} {i k : Nat}

open FirstRejection (first At Invalid)
open AttemptRollback (Same trim)
open PostingWindow (collect)

/-- A caller can ask which receipts and which principal operations
belong to exactly these consecutive steps. Both ranges are half open. -/
def range {α : Type} (items : List α) (start count : Nat) :=
  (items.drop start).take count

theorem slice {mid : List (Step p n)} (split : xs = left ++ mid ++ right) (s : State n) :
    range (posted s xs) (posted s left).length (posted (ledger s left) mid).length =
      posted (ledger s left) mid ∧
    range ((posted s xs).flatMap Batch.ops) ((posted s left).flatMap Batch.ops).length
      ((posted (ledger s left) mid).flatMap Batch.ops).length =
      (posted (ledger s left) mid).flatMap Batch.ops ∧
    range (collect s prior xs) (posted s left).length (posted (ledger s left) mid).length =
      collect (ledger s left) (prior ++ events left) mid := by
  rw [split,List.append_assoc,PostedHistory.append,PostedHistory.append,
    PostingWindow.append,PostingWindow.append]
  refine ⟨by simp [range],by simp [range],?_⟩
  rw [range,← PostingWindow.count s prior left,List.drop_left,
    ← PostingWindow.count (ledger s left) (prior ++ events left) mid,List.take_left]

def emptyRange (s : State n) (left mid : List (Step p n)) :=
  posted s (left ++ mid) = posted s left ∧
  (posted s (left ++ mid)).flatMap Batch.ops = (posted s left).flatMap Batch.ops ∧
  ledger s (left ++ mid) = ledger s left ∧
  journal s (left ++ mid) = journal s left ∧
  ∀ es, collect s es (left ++ mid) = collect s es left

theorem silent (skip : Ledger.run c.inv.auth (ledger s left) c.inv.ops = none ∨ c.inv.ops = []) :
    emptyRange s left [.invoke c] ∧
    ∀ more : List (Step p n), Same s (left ++ .invoke c :: more) (left ++ more) := by
  have all : ∀ more : List (Step p n), Same s (left ++ .invoke c :: more) (left ++ more) :=
    fun _ => AttemptRollback.under (AttemptRollback.skipHead skip)
  have h := all []
  rw [List.append_nil] at h
  exact ⟨⟨h.orders,congrArg (List.flatMap Batch.ops) h.orders,h.balances,h.rows,h.timing⟩,all⟩

structure Rejected (s : State n) (left : List (Step p n)) (c : Call n)
    (i : Nat) (op : Op n) (u : State n) : Prop where
  firstError : first c.inv.auth (ledger s left) c.inv.ops = some ⟨i,op,u⟩
  prefixRan : Ledger.run c.inv.auth (ledger s left) (c.inv.ops.take i) = some u
  reason : c.inv.auth u op = false ∨ Invalid u op
  unique : ∀ j other v, At c.inv.auth (ledger s left) c.inv.ops j other v →
    i = j ∧ op = other ∧ u = v
  cutoff : ∀ j, Ledger.run c.inv.auth (ledger s left) (c.inv.ops.take j) = none ↔ i < j
  rollback : emptyRange s left [.invoke c]
  unchanged : ∀ more : List (Step p n), Same s (left ++ .invoke c :: more) (left ++ more)

theorem rejected :
    Ledger.run c.inv.auth (ledger s left) c.inv.ops = none ↔ ∃ i op u, Rejected s left c i op u := by
  constructor
  · intro bad
    obtain ⟨i,op,u,hit⟩ := FirstRejection.failure.mp bad
    obtain ⟨now,later⟩ := silent (.inl bad)
    exact ⟨i,op,u,FirstRejection.first_iff.mpr hit,hit.2.1,FirstRejection.cause hit,
      fun _ _ _ => FirstRejection.unique hit,FirstRejection.cutoff hit,now,later⟩
  · rintro ⟨i,op,u,proof⟩
    exact FirstRejection.failure.mpr ⟨i,op,u,FirstRejection.first_iff.mp proof.firstError⟩

theorem committed (done : Ledger.run c.inv.auth (ledger s left) c.inv.ops = some t)
    (active : c.inv.ops ≠ []) :
    posted s (left ++ [.invoke c]) = posted s left ++ [batch c] ∧
    (posted s (left ++ [.invoke c])).flatMap Batch.ops =
      (posted s left).flatMap Batch.ops ++ c.inv.ops ∧
    ledger s (left ++ [.invoke c]) = t ∧
    first c.inv.auth (ledger s left) c.inv.ops = none := by
  have path := PostedHistory.occurrence (r := []) rfl done active
  rw [show posted t ([] : List (Step p n)) = [] from rfl] at path
  refine ⟨path,?_,?_,FirstRejection.success.mpr ⟨t,done⟩⟩
  · rw [path,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]; rfl
  · rw [SharedSeries.ledger_append]
    change Ledger.commit _ _ _ = _
    rw [Ledger.commit,done]; rfl

end SoraSwap.AttemptInterval
