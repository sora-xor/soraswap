/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TickCredits

/-!
Finite witnesses for the postconditions alone. One of two orders is
partially filled in the first tick, a repeated height is inert and the
last tick finishes that order. No particular pool price is asserted.
-/
namespace SoraSwap.TickPublicExamples
open TickPublic
open Ledger (Asset)

def balances (x y : Int) (coin : Asset) (who : Fin 3) : Int :=
  if coin = 0 then
    if who = 0 then 12 - x else if who = 1 then x else 0
  else if coin = 1 then
    if who = 0 then y else if who = 1 then 10 - y else 0
  else 0

def opening : View 3 2 where
  initialized := 1
  withdrawal := 0
  enabled := 1
  last := 0
  cadence := 1
  active := 2
  processed := 0
  input := fun _ => 0
  output := fun _ => 0
  remaining := fun i => if i = 0 then 9 else 3
  minimum := fun i => if i = 0 then 8 else 2
  placed := fun i => if i = 0 then 9 else 3
  claimed := fun _ => 0
  side := fun _ => 1
  owner := fun i => if i = 0 then some 2 else some 1
  balance := balances 0 0
  supply := fun coin => if coin = 0 then 12 else if coin = 1 then 10 else 0

def first : View 3 2 :=
  { opening with
    last := 1
    active := 1
    processed := 2
    input := fun i => if i = 0 then 5 else 3
    output := fun i => if i = 0 then 4 else 2
    remaining := fun i => if i = 0 then 4 else 0
    balance := balances 8 6 }

def finalBook : View 3 2 :=
  { first with
    last := 2
    active := 0
    processed := 1
    input := opening.placed
    output := opening.minimum
    remaining := fun _ => 0
    balance := balances 12 10 }

theorem partial_fill : Tick opening first 0 1 where
  slot := by decide
  count := by decide
  supplies := fun _ => rfl
  quiet := by intro impossible; exact False.elim ((by decide : ¬ _) impossible)
  early := by decide
  empty := by decide
  totals := by decide
  bound := by
    rw [forall_comm]
    intro coin
    by_cases a : coin = 0
    · subst coin; decide
    by_cases b : coin = 1
    · subst coin; decide
    intro who
    simp only [first,opening,balances,a,b,↓reduceIte]
    decide
  orders := by decide
  filled := by decide
  progress := by decide
  terms := by decide

theorem early_tick : Tick first first 1 1 where
  slot := by decide
  count := by decide
  supplies := fun _ => rfl
  quiet := fun _ _ _ => rfl
  early := by decide
  empty := by decide
  totals := by decide
  bound := by
    intro who coin; rw [Int.sub_self]; decide
  orders := by decide
  filled := by decide
  progress := by decide
  terms := by decide

theorem last_fill : Tick first finalBook 1 2 where
  slot := by decide
  count := by decide
  supplies := fun _ => rfl
  quiet := by intro impossible; exact False.elim ((by decide : ¬ _) impossible)
  early := by decide
  empty := by decide
  totals := by decide
  bound := by
    rw [forall_comm]
    intro coin
    by_cases a : coin = 0
    · subst coin; decide
    by_cases b : coin = 1
    · subst coin; decide
    intro who
    simp only [finalBook,first,opening,balances,a,b,↓reduceIte]
    decide
  orders := by decide
  filled := by decide
  progress := by decide
  terms := by decide

theorem example_history :
    History opening finalBook ∧ spent opening finalBook = 12 ∧ gained opening finalBook = 10 ∧
    finalBook.output 0 = 8 ∧ first.processed ≠ 0 :=
  ⟨.next (.next (.next .stay partial_fill) early_tick) last_fill,rfl,rfl,rfl,by decide⟩

theorem opening_accounted : Accounted opening := by
  constructor <;> decide

theorem booked_owner :
    ∃ k person, opening.owner k = some person ∧ finalBook.owner k = some person ∧
      opening.input k < finalBook.input k ∧ finalBook.input k ≤ opening.placed k ∧
      opening.unclaimed k < finalBook.unclaimed k ∧
      opening.credit person (opening.side k) < finalBook.credit person (opening.side k) ∧
      (finalBook.remaining k = 0 → opening.minimum k ≤ finalBook.output k) := by
  exact example_history.1.beneficiary opening_accounted (by decide) 0 0 (by decide)

theorem owner_credits :
    first.credit 2 1 = 4 ∧ finalBook.credit 2 1 = 8 ∧ finalBook.credit 1 1 = 2 ∧
    finalBook.credit 2 0 = 0 ∧ finalBook.credit 0 1 = 0 := by
  decide

theorem no_double_count : ¬ History opening { finalBook with claimed := fun _ => 1 } := by
  intro ok
  have kept := (ok.report.orders 0).fixed.2.2.2.2
  contradiction

def short : View 3 2 :=
  { finalBook with
    output := fun i => if i = 0 then 7 else 2
    balance := balances 12 9 }

theorem rejects_short : ¬ History opening short := by
  intro ok
  have limit := (ok.report.orders 0).complete (by decide) (by decide)
  exact (by decide : ¬ opening.minimum 0 ≤ short.output 0) limit

theorem rejects_reassignment :
    ¬ History opening { finalBook with owner := fun _ => some 0 } := by
  intro ok
  have kept := (ok.report.orders 0).fixed.1
  contradiction

end SoraSwap.TickPublicExamples
