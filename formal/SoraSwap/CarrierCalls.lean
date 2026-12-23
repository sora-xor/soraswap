/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CarrierSources
import SoraSwap.AttemptInterval

namespace SoraSwap.CarrierCalls
open CarrierSources (Outcome Ticket payload)
open MultiSigner (Step Call events ledger invocations)
open SignerTimeline (Population Event)
open PostedHistory (Batch batch posted)
open WireList (Capture)

structure Claim (p : Population) (n : Nat) where
  prior : List (Event p)
  request : Batch n
  result : Outcome

variable {p : Population} {n k : Nat} {xs left right : List (Step p n)}
  {s : Ledger.State n} {c : Call n} {es : List (Event p)} {a : Claim p n}

def classify (s : Ledger.State n) (c : Call n) :=
  if (Ledger.run c.inv.auth s c.inv.ops).isSome then
    if c.inv.ops.isEmpty then Outcome.idle else Outcome.paid
  else Outcome.rejected

def claim (s : Ledger.State n) (es : List (Event p)) (c : Call n) : Claim p n :=
  ⟨es,batch c,classify s c⟩

def observe (s : Ledger.State n) (es : List (Event p)) : Step p n → Option (Claim p n)
  | .observe _ => none
  | .invoke c => some (claim s es c)

def collect : Ledger.State n → List (Event p) → List (Step p n) → List (Claim p n)
  | _,_,[] => []
  | s,es,x :: xs => (observe s es x).toList ++
      collect (ledger s [x]) (es ++ events [x]) xs

def includeTicket (pair : Claim p n × Option Capture) : Option Ticket :=
  pair.2.map (fun v => ⟨payload v,pair.1.result⟩)

def evidence (s : Ledger.State n) (xs : List (Step p n)) (marks : List (Option Capture)) :=
  ((collect s [] xs).zip marks).filterMap includeTicket

theorem denied : classify s c = .rejected ↔ Ledger.run c.inv.auth s c.inv.ops = none := by
  unfold classify
  cases Ledger.run c.inv.auth s c.inv.ops <;> simp
  split <;> simp

theorem credited : classify s c = .paid ↔
    (∃ t, Ledger.run c.inv.auth s c.inv.ops = some t) ∧ c.inv.ops ≠ [] := by
  unfold classify
  cases Ledger.run c.inv.auth s c.inv.ops <;> simp

theorem skipped (other : classify (ledger s left) c ≠ .paid) :
    AttemptInterval.emptyRange s left [.invoke c] := by
  apply (AttemptInterval.silent _).1
  rw [Ne,credited] at other
  cases eq : Ledger.run c.inv.auth (ledger s left) c.inv.ops with
  | none => exact Or.inl rfl
  | some t => exact Or.inr (Classical.byContradiction fun active => other ⟨⟨_,eq⟩,active⟩)

theorem append (s : Ledger.State n) (es : List (Event p)) (left right : List (Step p n)) :
    collect s es (left ++ right) = collect s es left ++
      collect (ledger s left) (es ++ events left) right := by
  induction left generalizing s es with
  | nil => simp [collect,events]; rfl
  | cons x xs ih =>
    have state : ledger s (x :: xs) = ledger (ledger s [x]) xs := SharedSeries.ledger_append s [x] xs
    have log : events (x :: xs) = events [x] ++ events xs := List.filterMap_append (l := [x]) (l' := xs)
    rw [List.cons_append,collect,collect,ih,state,log,List.append_assoc,List.append_assoc]

theorem length (s : Ledger.State n) (es : List (Event p)) (xs : List (Step p n)) :
    (collect s es xs).length = (invocations xs).length := by
  induction xs generalizing s es with
  | nil => rfl
  | cons x xs ih =>
    rw [collect,List.length_append,ih]
    cases x <;> simp [observe,invocations,Nat.add_comm]

theorem position (split : xs = left ++ .invoke c :: right) :
    (collect s [] xs)[(invocations left).length]? =
      some (claim (ledger s left) (events left) c) := by
  rw [split,append,List.getElem?_append_right (Nat.le_of_eq (length _ _ _)),length,
    Nat.sub_self,List.nil_append,collect,observe]
  rfl

theorem origin (hit : a ∈ collect s es xs) :
    ∃ l call r, xs = l ++ .invoke call :: r ∧
      a = claim (ledger s l) (es ++ events l) call := by
  induction xs generalizing s es with
  | nil => contradiction
  | cons x xs ih =>
    rw [collect,List.mem_append] at hit
    rcases hit with first|later
    · cases x with
      | observe => contradiction
      | invoke call =>
        simp [observe] at first
        exact ⟨[],call,xs,rfl,by simp [events,first]; rfl⟩
    · obtain ⟨l,call,r,eq,same⟩ := ih later
      refine ⟨x :: l,call,r,by rw [eq]; rfl,?_⟩
      rw [show ledger s (x :: l) = _ from SharedSeries.ledger_append s [x] l,
        show events (x :: l) = events [x] ++ events l from List.filterMap_append (l := [x]) (l' := l),
        ← List.append_assoc]
      exact same

end SoraSwap.CarrierCalls
