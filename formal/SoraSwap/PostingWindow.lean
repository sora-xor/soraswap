/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateCount
import SoraSwap.FirstRejection

namespace SoraSwap.PostingWindow
open Ledger (State Op)
open MultiSigner (Step Call events ledger journal)
open SignerTimeline (Population Event)
open PostedHistory (Batch posted batch)

variable {n : Nat} {p : Population} {s t u : State n} {op : Op n}
  {xs ys left right : List (Step p n)} {a : Step p n} {c : Call n}
  {prior es : List (Event p)} {b : Batch n} {i k : Nat}

/-- Pair each committed, nonempty batch with exactly the events preceding
the invocation. This internal history carries credentials and is private. -/
def collect : State n → List (Event p) → List (Step p n) → List (List (Event p) × Batch n)
  | _,_,[] => []
  | s,prior,a :: xs =>
    ((posted s [a]).map fun b => (prior,b)) ++
      collect (ledger s [a]) (prior ++ events [a]) xs

theorem append (s : State n) (prior : List (Event p)) (xs ys : List (Step p n)) :
    collect s prior (xs ++ ys) =
      collect s prior xs ++ collect (ledger s xs) (prior ++ events xs) ys := by
  induction xs generalizing s prior with
  | nil => simp [collect,events]; rfl
  | cons a xs ih =>
    have state : ledger s (a :: xs) = ledger (ledger s [a]) xs := SharedSeries.ledger_append s [a] xs
    have log : events (a :: xs) = events [a] ++ events xs := List.filterMap_append (l := [a]) (l' := xs)
    rw [List.cons_append,collect,collect,ih,state,log,List.append_assoc,List.append_assoc]

theorem batches (s : State n) (prior : List (Event p)) (xs : List (Step p n)) :
    (collect s prior xs).map Prod.snd = posted s xs := by
  induction xs generalizing s prior with
  | nil => rfl
  | cons a xs ih =>
    rw [collect,List.map_append,ih]
    simp only [List.map_map,Function.comp_def,List.map_id_fun']
    exact (PostedHistory.append s [a] xs).symm

theorem count (s : State n) (prior : List (Event p)) (xs : List (Step p n)) :
    (collect s prior xs).length = (posted s xs).length := by
  rw [← batches s prior xs,List.length_map]

theorem before (loc : xs = left ++ .invoke c :: right)
    (ran : Ledger.run c.inv.auth (ledger s left) c.inv.ops = some t) (nonempty : c.inv.ops ≠ []) :
    (collect s prior xs)[(posted s left).length]? = some (prior ++ events left,batch c) := by
  have head : posted (ledger s left) ([.invoke c] : List (Step p n)) = [batch c] := by
    simp [posted,SignerAudit.inputs,SignerAudit.projectStep,EffectAudit.batches,ran,nonempty]
  rw [loc,append,List.getElem?_append_right (Nat.le_of_eq (count s prior left)),count,Nat.sub_self,collect,head]
  rfl

theorem occurrence (pos : (collect s prior xs)[k]? = some (es,b)) :
    ∃ left c right t, xs = left ++ .invoke c :: right ∧
      Ledger.run c.inv.auth (ledger s left) c.inv.ops = some t ∧ c.inv.ops ≠ [] ∧
      b = batch c ∧ k = (posted s left).length ∧ es = prior ++ events left := by
  induction xs generalizing s prior k with
  | nil => simp [collect] at pos
  | cons a xs ih =>
    rw [collect,List.getElem?_append,List.length_map] at pos
    split at pos
    · rename_i bound
      rcases PrivateCount.single s a with none|⟨c,t,rfl,ran,nonempty,head⟩
      · simp [none] at bound
      rw [head] at bound pos
      have zero : k = 0 := by simpa using bound
      subst k
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pos)
      exact ⟨[],c,xs,t,rfl,ran,nonempty,rfl,rfl,(List.append_nil _).symm⟩
    · rename_i bound
      obtain ⟨front,c,rest,t,split,ran,nonempty,rfl,index,seen⟩ := ih pos
      refine ⟨[a] ++ front,c,rest,t,by simp [split],?_,nonempty,rfl,?_,?_⟩
      · rw [SharedSeries.ledger_append]; exact ran
      · rw [PostedHistory.append,List.length_append]
        omega
      · rw [seen,List.append_assoc,show events ([a] ++ front) = events [a] ++ events front by unfold events; rw [List.filterMap_append]]

end SoraSwap.PostingWindow
