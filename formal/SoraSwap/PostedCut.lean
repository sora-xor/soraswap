/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateCount
import SoraSwap.SharedSeries

/-!
Locate an indexed entry of a selected journal in the complete execution.
Retain the order of every selected batch on both sides of the call, even
when several batches have equal payloads. The surrounding journal can
contain other writers, observations, empty invocations and reverted calls.
-/
namespace SoraSwap.PostedCut
open PostedHistory (Batch batch posted)
open MultiSigner (Call Step ledger)
open SignerTimeline (Population)
open Ledger (State)

theorem split {α : Type} {xs ys : List α} {i : Nat} {a : α}
    (ordered : xs.Sublist ys) (hit : xs[i]? = some a) :
    ∃ l r, ys = l ++ a :: r ∧ (xs.take i).Sublist l ∧ (xs.drop (i+1)).Sublist r := by
  induction ordered generalizing i with
  | slnil => simp at hit
  | cons b _ ih =>
    obtain ⟨l,r,eq,pre,post⟩ := ih hit
    exact ⟨b::l,r,by rw [eq]; rfl,.cons b pre,post⟩
  | cons_cons b order ih =>
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨[],_,rfl,.slnil,order⟩
    | succ i =>
      obtain ⟨l,r,eq,pre,post⟩ := ih (i := i) hit
      exact ⟨b::l,r,by rw [eq]; rfl,.cons_cons b pre,post⟩

variable {n : Nat} {p : Population} {s t : State n} {xs l r : List (Step p n)}
    {x : Call n} {b : Batch n} {bs cs : List (Batch n)} {i : Nat}

theorem closing (ok : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t) :
    ledger s (l ++ [.invoke x]) = t := by
  rw [SharedSeries.ledger_append]
  change Ledger.commit x.inv.auth (ledger s l) x.inv.ops = t
  simp [Ledger.commit,ok]

theorem locate (eq : posted s xs = bs ++ b :: cs) :
    ∃ l x r t, xs = l ++ .invoke x :: r ∧ b = batch x ∧
      Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t ∧ x.inv.ops ≠ [] ∧
      posted s l = bs ∧ posted t r = cs := by
  induction xs generalizing s bs with
  | nil =>
    have empty : ([] : List (Batch n)) = bs ++ b :: cs := eq
    simp at empty
  | cons y ys ih =>
    rw [show y::ys = [y] ++ ys from rfl, PostedHistory.append] at eq
    have later (tail : List (Batch n)) (pre : bs = posted s [y] ++ tail)
        (follows : posted (ledger s [y]) ys = tail ++ b :: cs) :
        ∃ l x r t, y::ys = l ++ .invoke x :: r ∧ b = batch x ∧
          Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t ∧ x.inv.ops ≠ [] ∧
          posted s l = bs ∧ posted t r = cs := by
      obtain ⟨l,x,r,t,split,entry,ran,active,before,after⟩ := ih follows
      refine ⟨[y] ++ l,x,r,t,by simp [split],entry,?_,active,?_,after⟩
      · rw [SharedSeries.ledger_append]; exact ran
      · rw [PostedHistory.append,before,pre]
    rcases PrivateCount.single s y with none|⟨x,t,rfl,ran,active,one⟩
    · rw [none,List.nil_append] at eq
      exact later bs (by rw [none,List.nil_append]) eq
    rw [one,List.cons_append,List.nil_append] at eq
    cases bs with
    | nil =>
      obtain ⟨head,last⟩ := List.cons.inj eq
      have bank : ledger s [.invoke x] = t := closing (l := ([] : List (Step p n))) ran
      rw [bank] at last
      exact ⟨[],x,ys,t,rfl,head.symm,ran,active,rfl,last⟩
    | cons z zs =>
      obtain ⟨head,last⟩ := List.cons.inj eq
      exact later zs (by rw [one,head]; rfl) last

structure At (s : State n) (xs : List (Step p n)) (bs : List (Batch n)) (i : Nat)
    (b : Batch n) (l : List (Step p n)) (x : Call n) (r : List (Step p n)) (t : State n) : Prop where
  split : xs = l ++ .invoke x :: r
  entry : b = batch x
  commit : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t
  active : x.inv.ops ≠ []
  before : (bs.take i).Sublist (posted s l)
  after : (bs.drop (i+1)).Sublist (posted t r)
  closing : ledger s (l ++ [.invoke x]) = t

theorem selected (ordered : bs.Sublist (posted s xs)) (hit : bs[i]? = some b) :
    ∃ l x r t, At s xs bs i b l x r t := by
  obtain ⟨pre,post,eq,left,right⟩ := split ordered hit
  obtain ⟨l,x,r,t,whereAt,entry,ran,active,rfl,rfl⟩ := locate eq
  exact ⟨l,x,r,t,whereAt,entry,ran,active,left,right,closing ran⟩

end SoraSwap.PostedCut
