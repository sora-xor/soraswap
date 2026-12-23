/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PostingWindow

namespace SoraSwap.AttemptRollback
open Ledger (State Op)
open MultiSigner (Step Call events ledger journal)
open SignerTimeline (Population Event)
open PostedHistory (Batch posted batch)

variable {n : Nat} {p : Population} {s t u : State n} {op : Op n}
  {xs ys left right : List (Step p n)} {a : Step p n} {c : Call n}
  {prior es : List (Event p)} {b : Batch n} {i k : Nat}

open PostingWindow (collect)
open FirstRejection (At)

structure Same (s : State n) (xs ys : List (Step p n)) : Prop where
  balances : ledger s xs = ledger s ys
  rows : journal s xs = journal s ys
  visible : events xs = events ys
  orders : posted s xs = posted s ys
  timing : ∀ es, collect s es xs = collect s es ys

theorem empty (s : State n) (c : Call n) (noOps : c.inv.ops = []) :
    Ledger.run c.inv.auth s c.inv.ops = some s := by
  rw [noOps,Ledger.run]

theorem silent (skip : Ledger.run c.inv.auth s c.inv.ops = none ∨ c.inv.ops = []) :
    posted s ([.invoke c] : List (Step p n)) = [] ∧
      ledger s ([.invoke c] : List (Step p n)) = s := by
  rcases skip with bad|none
  · simp [posted,SignerAudit.inputs,SignerAudit.projectStep,EffectAudit.batches,
      ledger,MultiSigner.invocations,AssetTrace.execute,Ledger.commit,bad]
  · simp [posted,SignerAudit.inputs,SignerAudit.projectStep,EffectAudit.batches,
      ledger,MultiSigner.invocations,AssetTrace.execute,Ledger.commit,none,Ledger.run]

theorem skipHead (skip : Ledger.run c.inv.auth s c.inv.ops = none ∨ c.inv.ops = []) :
    Same s (.invoke c :: xs) xs := by
  obtain ⟨no,eq⟩ := silent (p := p) skip
  have split : ledger s (.invoke c :: xs) = ledger s xs := by
    rw [show Step.invoke c :: xs = [.invoke c] ++ xs from rfl,SharedSeries.ledger_append,eq]
  refine ⟨split,?_,rfl,?_,?_⟩
  · rcases skip with bad|none
    · rw [journal,bad]
    · simp [journal,none,Ledger.run]
  · rw [show Step.invoke c :: xs = [.invoke c] ++ xs from rfl,PostedHistory.append,no,eq,List.nil_append]
  · intro es
    rw [collect,no,eq,show events ([.invoke c] : List (Step p n)) = [] from rfl,List.append_nil]
    rfl

theorem cons (h : Same (ledger s [a]) xs ys) : Same s (a :: xs) (a :: ys) := by
  obtain ⟨balance,rows,seen,orders,timing⟩ := h
  rw [show a :: xs = [a] ++ xs from rfl,show a :: ys = [a] ++ ys from rfl]
  constructor
  · rw [SharedSeries.ledger_append,SharedSeries.ledger_append,balance]
  · cases a with
    | observe => exact rows
    | invoke c =>
      change journal (Ledger.commit c.inv.auth s c.inv.ops) xs =
        journal (Ledger.commit c.inv.auth s c.inv.ops) ys at rows
      cases ok : Ledger.run c.inv.auth s c.inv.ops <;>
        simp [journal,Ledger.commit,ok] at rows ⊢ <;> exact rows
  · unfold events at seen ⊢
    rw [List.filterMap_append,List.filterMap_append,seen]
  · rw [PostedHistory.append,PostedHistory.append,orders]
  · intro es
    rw [PostingWindow.append,PostingWindow.append,timing]

theorem under (h : Same (ledger s left) xs ys) : Same s (left ++ xs) (left ++ ys) := by
  induction left generalizing s with
  | nil => exact h
  | cons a left ih =>
    rw [show a :: left = [a] ++ left from rfl,SharedSeries.ledger_append] at h
    exact cons (ih h)

/-- Erase the invocation only. The attempted send, if any, stays visible
to all privacy checks. The continuation can contain arbitrary later calls. -/
theorem failed (reject : At c.inv.auth (ledger s left) c.inv.ops i op u) :
    Same s (left ++ .invoke c :: right) (left ++ right) := by
  exact under (skipHead (.inl (FirstRejection.failure.mpr ⟨_,_,_,reject⟩)))

theorem noOp (none : c.inv.ops = []) :
    Same s (left ++ .invoke c :: right) (left ++ right) := by
  exact under (skipHead (.inr none))

def trim : State n → List (Step p n) → List (Step p n)
  | _,[] => []
  | s,.observe e :: xs => .observe e :: trim s xs
  | s,.invoke c :: xs =>
    match Ledger.run c.inv.auth s c.inv.ops with
    | none => trim s xs
    | some t => if c.inv.ops.isEmpty then trim t xs else .invoke c :: trim t xs

theorem trans {zs : List (Step p n)} (one : Same s xs ys) (two : Same s ys zs) :
    Same s xs zs := by
  exact ⟨one.balances.trans two.balances,one.rows.trans two.rows,one.visible.trans two.visible,
    one.orders.trans two.orders,fun es => (one.timing es).trans (two.timing es)⟩

theorem preserved (s : State n) (xs : List (Step p n)) : Same s xs (trim s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl⟩
  | cons a xs ih =>
    cases a with
    | observe => exact cons (ih _)
    | invoke c =>
      rw [trim]
      cases ran : Ledger.run c.inv.auth s c.inv.ops with
      | none => exact trans (skipHead (.inl ran)) (ih _)
      | some t =>
        by_cases no : c.inv.ops = []
        · have eq := Option.some.inj ((empty s c no).symm.trans ran)
          subst t
          simp only [List.isEmpty_iff,no,ite_true]
          exact trans (skipHead (.inr no)) (ih _)
        · simp only [List.isEmpty_iff,no,ite_false]
          have state : ledger s ([.invoke c] : List (Step p n)) = t := by
            change Ledger.commit _ _ _ = _
            rw [Ledger.commit,ran]; rfl
          exact cons (state.symm ▸ ih t)

end SoraSwap.AttemptRollback
