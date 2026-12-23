/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TickClauses
import SoraSwap.PoolChanges

/-!
Consequences of the linked tick postconditions. In particular the
balance limit is stated in terms of *observed* order maps. This proof
does not require an independently supplied schedule, quote or fill trace.
-/
namespace SoraSwap.TickPublic
open Ledger (Asset)
open PoolChanges (bounded)

variable {n m : Nat} {s t u : View n m} {actor : Fin n} {height : Int}

def View.due (s : View n m) (height : Int) :=
  s.initialized ≠ 0 ∧ s.withdrawal ≠ 1 ∧ s.enabled ≠ 0 ∧
  height = s.last + s.cadence ∧ s.active ≠ 0

def spent (s t : View n m) := total t.input - total s.input
def gained (s t : View n m) := total t.output - total s.output

def Fixed (s t : View n m) (key : Fin m) :=
  t.owner key = s.owner key ∧ t.side key = s.side key ∧
  t.minimum key = s.minimum key ∧ t.placed key = s.placed key ∧
  t.claimed key = s.claimed key

theorem Tick.fixed (h : Tick s t actor height) (key : Fin m) : Fixed s t key := by
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,present⟩,fallback⟩ := h.terms key
  refine ⟨?_,by omega,by omega,by omega,by omega⟩
  cases h₁ : t.owner key <;> cases h₂ : s.owner key <;>
    simp [h₁,h₂] at present fallback ⊢
  exact fallback

/-- A stale nonzero processed counter on an early return is harmless. -/
theorem Tick.trading (h : Tick s t actor height) :
    (0 < spent s t ↔ s.due height ∧ t.processed ≠ 0) ∧
    (0 < gained s t ↔ 0 < spent s t) := by
  have a := h.totals
  have b := Iff.of_eq h.progress.1
  have c := Iff.of_eq h.progress.2
  unfold spent gained View.due
  omega

/-- One row's custody movements, including the case of a partial execution. -/
structure Order (s t : View n m) (key : Fin m) : Prop where
  fixed : Fixed s t key
  forward : s.input key ≤ t.input key ∧ s.output key ≤ t.output key
  principal : t.remaining key + t.input key = s.remaining key + s.input key
  exchange : s.input key < t.input key ↔ s.output key < t.output key
  complete : s.input key < t.input key → t.remaining key = 0 → s.minimum key ≤ t.output key

theorem Tick.order (h : Tick s t actor height) (key : Fin m) : Order s t key := by
  have terms := h.fixed key
  have a := h.orders key
  have b := Iff.of_eq a.2
  have c := h.filled key
  unfold Fixed at terms
  exact ⟨h.fixed key,by omega,by omega,by omega,by omega⟩

theorem Tick.limit (h : Tick s t actor height) (coin : Asset) (who : Fin n) :
    bounded (spent s t) (gained s t) (t.balance coin who - s.balance coin who) :=
  h.bound who coin

theorem Tick.moved (h : Tick s t actor height) (coin : Asset) (who : Fin n)
    (move : t.balance coin who ≠ s.balance coin who) :
    s.due height ∧ t.processed ≠ 0 ∧ 0 < spent s t ∧ 0 < gained s t := by
  have bound := h.limit coin who
  have trade := h.trading
  have pos : 0 ≤ spent s t ∧ 0 ≤ gained s t := h.totals.1
  unfold bounded at bound
  have input : 0 < spent s t := by omega
  exact ⟨(trade.1.mp input).1,(trade.1.mp input).2,input,trade.2.mpr input⟩

theorem Order.trans {key : Fin m} (x : Order s t key) (y : Order t u key) :
    Order s u key := by
  obtain ⟨⟨a,b,c,d,e⟩,f,g,h,i⟩ := x
  obtain ⟨⟨j,k,l,p,q⟩,r,w,moved,done⟩ := y
  refine ⟨⟨j.trans a,k.trans b,l.trans c,p.trans d,q.trans e⟩,by omega,
    by omega,by omega,?_⟩
  intro grew filled
  by_cases step : t.input key < u.input key
  · have final := done step filled
    omega
  have final := i (by omega) (by omega)
  omega

/-- No user call, order replacement or unrelated ledger edit is
    inserted between these ticks. Each tick can have a different actor. -/
inductive History : View n m → View n m → Prop where
  | stay {s : View n m} : History s s
  | next {s t u : View n m} {actor : Fin n} {height : Int}
      (prior : History s t) (step : Tick t u actor height) : History s u

structure Report (s t : View n m) : Prop where
  orders : ∀ key, Order s t key
  supply : ∀ coin, t.supply coin = s.supply coin
  totals : 0 ≤ spent s t ∧ 0 ≤ gained s t ∧
    spent s t = total s.remaining - total t.remaining
  exchange : 0 < spent s t ↔ 0 < gained s t
  limit : ∀ coin who, bounded (spent s t) (gained s t) (t.balance coin who - s.balance coin who)

theorem History.report (h : History s t) : Report s t := by
  induction h with
  | stay =>
    constructor
    · intro key
      constructor <;> simp [Fixed]
    all_goals simp [bounded,spent,gained]
  | next _ step ih =>
    refine ⟨fun key => (ih.orders key).trans (step.order key),
      fun coin => (step.supplies coin).trans (ih.supply coin),?_,?_,?_⟩
    · have a := ih.totals
      have b := step.totals
      unfold spent gained at *
      omega
    · have a := ih.totals
      have b := step.totals
      have c := ih.exchange
      have d := step.trading.2
      unfold spent gained at *
      omega
    · intro coin who
      have a := ih.limit coin who
      have b := step.limit coin who
      unfold bounded spent gained at *
      omega

private theorem increase {f g : Fin m → Int} (rise : total f < total g) :
    ∃ key, f key < g key := by
  have aux (ids : List (Fin m)) (pos : (ids.map f).sum < (ids.map g).sum) :
      ∃ key, f key < g key := by
    induction ids with
    | nil => simp at pos
    | cons key ids ih =>
      simp only [List.map_cons,List.sum_cons] at pos
      by_cases h : f key < g key
      · exact ⟨key,h⟩
      exact ih (by omega)
  exact aux _ rise

/-- A change in any balance has an order witness in the actual maps.
    Executed output need not yet have been claimed by its owner. -/
theorem History.origin (h : History s t) (coin : Asset) (who : Fin n)
    (move : t.balance coin who ≠ s.balance coin who) :
    ∃ key, t.remaining key < s.remaining key ∧ s.input key < t.input key ∧
      s.output key < t.output key ∧ t.owner key = s.owner key ∧
      (t.remaining key = 0 → s.minimum key ≤ t.output key) := by
  have limit := h.report.limit coin who
  unfold bounded at limit
  have eq := h.report.exchange
  have pos : 0 < spent s t := by omega
  obtain ⟨key,grew⟩ := increase (f := s.input) (g := t.input) (by unfold spent at pos; omega)
  have order := h.report.orders key
  have principal := order.principal
  exact ⟨key,by omega,grew,order.exchange.mp grew,order.fixed.1,order.complete grew⟩

end SoraSwap.TickPublic
