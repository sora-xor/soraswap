/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AttemptRollback

/-! Recover original invocations from the history that retains all
observations and only successful, nonempty invocations. -/
namespace SoraSwap.AttemptLift
open Ledger (State)
open MultiSigner (Step Call ledger)
open SignerTimeline (Population)
open AttemptRollback (trim preserved)

variable {n : Nat} {p : Population} {s : State n}
  {xs left right : List (Step p n)} {c : Call n}

theorem cons (s : State n) (a : Step p n) (xs : List (Step p n)) :
    trim s (a :: xs) = trim s [a] ++ trim (ledger s [a]) xs := by
  cases a with
  | observe => rfl
  | invoke call =>
    change _ = _ ++ trim (Ledger.commit call.inv.auth s call.inv.ops) xs
    cases ran : Ledger.run call.inv.auth s call.inv.ops with
    | none => simp [trim,Ledger.commit,ran]
    | some t =>
      by_cases empty : call.inv.ops = [] <;> simp [trim,Ledger.commit,ran,empty,Ledger.run]

theorem single (s : State n) (a : Step p n) : trim s [a] = [] ∨ trim s [a] = [a] := by
  cases a with
  | observe => exact .inr rfl
  | invoke call =>
    cases ran : Ledger.run call.inv.auth s call.inv.ops with
    | none => exact .inl (by simp [trim,ran])
    | some t =>
      by_cases empty : call.inv.ops = [] <;> simp [trim,ran,empty,Ledger.run]

theorem trim_append (s : State n) (xs ys : List (Step p n)) :
    trim s (xs ++ ys) = trim s xs ++ trim (ledger s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    have after : ledger s (a :: xs) = ledger (ledger s [a]) xs :=
      SharedSeries.ledger_append s [a] xs
    rw [List.cons_append,cons s a (xs ++ ys),cons s a xs,ih,after,List.append_assoc]

theorem trim_idempotent (s : State n) (xs : List (Step p n)) :
    trim s (trim s xs) = trim s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [cons,trim_append,← (preserved s [a]).balances,ih]
    rcases single s a with empty|kept
    · rw [empty]; rfl
    · rw [kept,kept]

theorem kept (hit : trim s ([.invoke c] : List (Step p n)) = [.invoke c]) :
    ∃ t, Ledger.run c.inv.auth s c.inv.ops = some t ∧ c.inv.ops ≠ [] ∧
      ledger s ([.invoke c] : List (Step p n)) = t := by
  cases ran : Ledger.run c.inv.auth s c.inv.ops with
  | none => simp [trim,ran] at hit
  | some t =>
    refine ⟨t,rfl,?_,?_⟩
    · intro empty
      simp [trim,empty,Ledger.run] at hit
    · change Ledger.commit _ _ _ = _
      rw [Ledger.commit,ran]
      rfl

theorem occurrence (split : trim s xs = left ++ .invoke c :: right) :
    ∃ pre post t, xs = pre ++ .invoke c :: post ∧ trim s pre = left ∧
      Ledger.run c.inv.auth (ledger s pre) c.inv.ops = some t ∧ c.inv.ops ≠ [] ∧
      trim t post = right := by
  induction xs generalizing s left with
  | nil => simp [trim] at split
  | cons a xs ih =>
    rw [cons] at split
    by_cases head : left = [] ∧ a = .invoke c ∧ trim s [a] = [a]
    · obtain ⟨rfl,rfl,hit⟩ := head
      obtain ⟨t,ran,active,after⟩ := kept hit
      rw [hit,after,List.singleton_append,List.nil_append] at split
      exact ⟨[],xs,t,rfl,rfl,ran,active,(List.cons.inj split).2⟩
    obtain ⟨front,loc,tail⟩ : ∃ front, left = trim s [a] ++ front ∧
        trim (ledger s [a]) xs = front ++ .invoke c :: right := by
      rcases single s a with empty|keep
      · rw [empty,List.nil_append] at split
        exact ⟨left,by rw [empty,List.nil_append],split⟩
      rw [keep,List.singleton_append] at split
      cases left with
      | nil => exact False.elim (head ⟨rfl,(List.cons.inj split).1,keep⟩)
      | cons x front =>
        obtain ⟨rfl,tail⟩ := List.cons.inj split
        exact ⟨front,by rw [keep]; rfl,tail⟩
    obtain ⟨pre,post,t,inside,before,run,active,after⟩ := ih tail
    refine ⟨[a] ++ pre,post,t,by simp [inside],?_,?_,active,after⟩
    · rw [trim_append,before,loc]
    · rw [SharedSeries.ledger_append]
      exact run

theorem occurrence_iff :
    trim s xs = left ++ .invoke c :: right ↔
    ∃ pre post t, xs = pre ++ .invoke c :: post ∧ trim s pre = left ∧
      Ledger.run c.inv.auth (ledger s pre) c.inv.ops = some t ∧ c.inv.ops ≠ [] ∧
      trim t post = right := by
  refine ⟨occurrence,?_⟩
  rintro ⟨pre,post,t,rfl,rfl,ran,active,rfl⟩
  rw [trim_append,trim,ran]
  simp [active]

end SoraSwap.AttemptLift
