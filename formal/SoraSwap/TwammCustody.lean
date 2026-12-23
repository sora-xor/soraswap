/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Twamm
import SoraSwap.Accounting
import SoraSwap.Flows

/-!
All orders sharing the hook account, including closed orders with unpaid
proceeds. Each successful tick is expanded into its per-order events.
A failed tick contributes no events (atomic rollback). We assume the stored
owner, direction, schedule and order identity are stable, the nested router
acts for the custody account, and successful routes have Flows.route's trace.
No fees or unrelated transfers may change that account between events.
-/
namespace SoraSwap.TwammCustody

open Twamm
variable {n : Nat}

structure Venue (n : Nat) where
  custody : Fin n
  router : Fin n
  vault : Fin n
  separate : custody ≠ vault
  intermediate : custody ≠ router

structure Ticket (v : Venue n) where
  owner : Fin n
  order : Order
  bound : owner.val = order.owner
  outside : v.custody ≠ owner
  input : Ledger.Asset
  output : Ledger.Asset
  different : input ≠ output
  admitted : ∃ now wait active, Scheduled order now wait active

variable {v : Venue n}
abbrev Book (v : Venue n) := List (Ticket v × State)

def due (a : Ledger.Asset) (p : Ticket v × State) : Nat :=
  (if p.1.input = a then p.2.remaining else 0) +
  (if p.1.output = a then p.2.executedOut - p.2.claimed else 0)

def owed (a : Ledger.Asset) (book : Book v) := (book.map (due a)).sum

def fund (p : Ticket v) : List (Ledger.Op n) :=
  [⟨p.input, .transfer p.owner v.custody p.order.total⟩]

def movements (p : Ticket v) : Event → List (Ledger.Op n)
  | .routed _ amount paid => Flows.route p.input p.output v.custody v.router v.vault amount paid
  | .skipped .. => []
  | .refund _ _ amount _ => [⟨p.input, .transfer v.custody p.owner amount⟩]
  | .claim _ amount => [⟨p.output, .transfer v.custody p.owner amount⟩]

/-- A new slot takes its deposit. Subsequent operations replace exactly one
    row. The prefix and suffix can contain arbitrary directions and owners.
    Each ledger admission policy may differ. -/
inductive History (v : Venue n) (start : Ledger.State n) : Book v → Ledger.State n → Prop where
  | empty : History v start [] start
  | schedule {book before after auth} (p : Ticket v)
      (prior : History v start book before)
      (commit : Ledger.run auth before (fund p) = some after) :
      History v start ((p, initial p.order) :: book) after
  | update {left right : Book v} {p : Ticket v} {s t event before after auth}
      (prior : History v start (left ++ (p,s) :: right) before)
      (step : Step p.order s event t)
      (commit : Ledger.run auth before (movements p event) = some after) :
      History v start (left ++ (p,t) :: right) after

variable {start before after : Ledger.State n} {book : Book v} {p : Ticket v}
  {s t : State} {event : Event} {auth : Ledger.Admit n}

theorem order_history (history : History v start book after) :
    ∀ row ∈ book, Run row.1.order (initial row.1.order) row.2 := by
  induction history with
  | empty => simp
  | schedule p _ _ ih =>
    intro row h
    rcases List.mem_cons.mp h with rfl | rest
    · exact .refl _
    · exact ih _ rest
  | @update left right p s t _ _ _ _ _ step _ ih =>
    intro row h
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with inL | rfl | inR
    · exact ih _ (List.mem_append_left _ inL)
    · exact .next (ih (p,s) (by simp)) step
    · exact ih _ (List.mem_append_right _ (List.mem_cons_of_mem _ inR))

private theorem delta (a : Ledger.Asset) (sound : Sound p.order s)
    (step : Step p.order s event t)
    (h : Ledger.run auth before (movements p event) = some after) :
    after.balance a v.custody + due a (p,s) = before.balance a v.custody + due a (p,t) ∧
    after.supply a = before.supply a := by
  obtain ⟨bal, supply⟩ := Accounting.exact_batch a v.custody h
  have claims := sound.claims
  cases step with
  | routed _ _ slot _ _ r live _ _ _ _ _ =>
    have sub : amount p.order s ≤ s.remaining := Nat.min_le_left _ _
    simp [movements, Flows.route, Accounting.sumFor, Ledger.debit, Ledger.credit, Ledger.issued,
      Ledger.destroyed, v.separate, v.intermediate] at bal supply
    refine ⟨?_, supply⟩
    simp only [due, fill]
    split <;> split <;> simp_all only [ite_true, ite_false] <;> omega
  | skipped =>
    simp [movements, Ledger.run] at h
    subst after
    exact ⟨rfl,rfl⟩
  | close =>
    simp [movements, Accounting.sumFor, Ledger.debit, Ledger.credit, Ledger.issued,
      Ledger.destroyed, p.outside] at bal supply
    refine ⟨?_, supply⟩
    simp [due]
    omega
  | claim =>
    simp [movements, Accounting.sumFor, Ledger.debit, Ledger.credit, Ledger.issued,
      Ledger.destroyed, p.outside] at bal supply
    refine ⟨?_, supply⟩
    simp [due]
    omega

/-- For each asset separately, the hook holds its initial balance plus all
    outstanding input and all unclaimed output. No ordering or disjointness
    assumption is made about the different orders' assets. -/
theorem custody (history : History v start book after) (a : Ledger.Asset) :
    after.balance a v.custody = start.balance a v.custody + owed a book ∧
    after.supply a = start.supply a := by
  induction history with
  | empty => simp [owed]
  | schedule p _ commit ih =>
    obtain ⟨bal, supply⟩ := Accounting.exact_batch a v.custody commit
    simp [fund, Accounting.sumFor, Ledger.debit, Ledger.credit,
      Ledger.issued, Ledger.destroyed, p.outside] at bal supply
    simp [owed, due, initial, bal, supply, ih.1, ih.2, Nat.add_comm, Nat.add_assoc]
  | @update left right p s t event before after auth prior step commit ih =>
    obtain ⟨_, _, _, schedule⟩ := p.admitted
    have sound : Sound p.order s := (accounting schedule (order_history prior (p,s) (by simp))).1
    obtain ⟨bal, supply⟩ := delta a sound step commit
    refine ⟨?_, supply.trans ih.2⟩
    simp only [owed, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    omega

end SoraSwap.TwammCustody
