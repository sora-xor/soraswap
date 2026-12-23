/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammPayments
import SoraSwap.TickPublicExamples

/-!
Witnesses for the direct payment clauses, using the existing two-order tick.
Index 0 holds custody, 1 trades and 2 owns order 0. Its nine units of base
fund a five-unit fill and a four-unit refund. The owner separately receives
four units of quote, leaving two in custody for order 1.
-/
namespace SoraSwap.TwammPaymentsExamples
open TwammPayments TickPublic
open TickPublicExamples (opening first partial_fill)

def booked : Book 3 2 where
  toView := opening
  status := fun _ => 1
  skips := fun _ => 0
  maxSkips := 2
  custody := 0
  base := 0
  quote := 1

def initial : Book 3 2 :=
  { booked with
    active := 1
    status := fun i => if i = 0 then 0 else 1
    owner := fun i => if i = 0 then none else some 1
    side := fun i => if i = 0 then 0 else 1
    remaining := fun i => if i = 0 then 0 else 3
    placed := fun i => if i = 0 then 0 else 3
    minimum := fun i => if i = 0 then 0 else 2
    balance := fun coin who =>
      if coin = 0 then (if who = 0 then 3 else if who = 1 then 0 else 9)
      else opening.balance coin who }

def traded : Book 3 2 :=
  { booked with toView := first, status := fun i => if i = 0 then 1 else 3 }

/-- A separate stale-order witness. The partial fill alone gives no skip evidence. -/
def skipped : Book 3 2 :=
  { traded with skips := fun i => if i = 0 then 3 else 0 }

def refunded (code : Int) : Book 3 2 :=
  { traded with
    status := fun i => if i = 0 then code else 3
    skips := if code = 5 then skipped.skips else traded.skips
    active := 0
    remaining := fun _ => 0
    balance := fun coin who =>
      if coin = 0 then (if who = 0 then 0 else if who = 1 then 8 else 4)
      else first.balance coin who }

def paid (code : Int) : Book 3 2 :=
  { refunded code with
    claimed := fun i => if i = 0 then 4 else 0
    balance := fun coin who =>
      if coin = 1 then (if who = 0 then 2 else 4)
      else (refunded code).balance coin who }

theorem schedule : Schedule initial booked 0 2 9 1 8 where
  live := rfl
  funded := rfl
  balances := by
    rw [forall_comm]
    intro coin
    by_cases h : coin = 0
    · subst coin; decide
    · simp [booked,initial,h]
  supplies := fun _ => rfl
  sender := rfl
  fresh := by decide
  escrow := by decide
  direction := by decide
  placed := by decide
  reset := by decide
  config := by decide
  others := by decide

theorem cancel : Cancel traded (refunded 4) 0 2 4 where
  live := rfl
  closed := rfl
  refund := rfl
  cleared := rfl
  supplies := fun _ => rfl
  condition := rfl
  count := rfl
  balances := by
    rw [forall_comm]
    intro coin
    by_cases h : coin = 0
    · subst coin; decide
    · simp [refunded,traded,booked,first,opening,h]
  owner := by decide
  config := by decide
  recorded := by decide
  direction := by decide
  distinct := by decide
  amount := by decide
  kept := rfl
  others := by decide

theorem stale : Stale skipped (refunded 5) 0 4 where
  live := cancel.live
  closed := rfl
  refund := cancel.refund
  cleared := cancel.cleared
  supplies := cancel.supplies
  condition := by decide
  count := cancel.count
  balances := cancel.balances
  owner := cancel.owner
  config := cancel.config
  recorded := cancel.recorded
  direction := cancel.direction
  distinct := cancel.distinct
  amount := cancel.amount
  kept := cancel.kept
  others := by decide

theorem claim (code : Int) (terminal : code = 4 ∨ code = 5) :
    Claim (refunded code) (paid code) 0 2 4 where
  positive := by decide
  due := rfl
  balances := by
    rw [forall_comm]
    intro coin
    by_cases h : coin = 1
    · subst coin
      rcases terminal with rfl | rfl <;> decide
    · simp [paid,refunded,traded,booked,first,opening,h]
  supplies := fun _ => rfl
  paid := rfl
  owner := by rcases terminal with rfl | rfl <;> decide
  config := by rcases terminal with rfl | rfl <;> decide
  recorded := by rcases terminal with rfl | rfl <;> decide
  direction := by rcases terminal with rfl | rfl <;> decide
  distinct := by rcases terminal with rfl | rfl <;> decide
  sender := rfl
  terminal := by rcases terminal with rfl | rfl <;> decide
  remaining := rfl
  others := by rcases terminal with rfl | rfl <;> decide

theorem partial_cancel_claim :
    Schedule initial booked 0 2 9 1 8 ∧ History booked.toView traded.toView ∧
    traded.input 0 = 5 ∧ traded.remaining 0 = 4 ∧
    Cancel traded (refunded 4) 0 2 4 ∧ Claim (refunded 4) (paid 4) 0 2 4 ∧
    (paid 4).balance 0 2 = 4 ∧ (paid 4).balance 1 2 = 4 ∧
    (paid 4).balance 1 0 = 2 ∧ (paid 4).unclaimed 1 = 2 := by
  exact ⟨schedule, .next .stay partial_fill, rfl, rfl, cancel,
    claim 4 (.inl rfl), rfl, rfl, rfl, rfl⟩

theorem closed_order :
    Settled initial booked traded (refunded 4) (paid 4) 0 2 9 1 8 4 4 := by
  exact (lifecycle schedule partial_cancel_claim.2.1 (.inr (.cancel 2 cancel))
    (claim 4 (.inl rfl))).2

theorem paid_accounted : Accounted (paid 4).toView := by
  constructor <;> decide

theorem later_ticks {z : Book 3 2} (ticks : History (paid 4).toView z.toView)
    (valid : ∀ k, 0 ≤ z.remaining k) :
    Accounted z.toView ∧ z.placed 0 - z.input 0 = 4 ∧ z.input 0 = 5 ∧
    z.output 0 = 4 ∧ z.claimed 0 = 4 ∧ z.input 1 ≤ 3 := by
  have retained := closed_order.retained ticks (valid 0)
  have second : z.input 1 ≤ 3 := (ticks.no_overfill .stay paid_accounted valid 1).2
  exact ⟨ticks.accounted paid_accounted, by omega⟩

theorem stale_claim :
    Stale skipped (refunded 5) 0 4 ∧ Claim (refunded 5) (paid 5) 0 2 4 := by
  exact ⟨stale, claim 5 (.inr rfl)⟩

theorem rejects_unfunded :
    ¬ Schedule initial { booked with balance := initial.balance } 0 2 9 1 8 := by
  intro h
  have wrong : (9 : Int) = 0 := h.balances 2 0
  contradiction

/-- The base deposit is unchanged, but the quote asset has been replaced. -/
theorem rejects_changed_quote :
    ¬ Schedule initial { booked with quote := 2 } 0 2 9 1 8 := by
  intro h
  have wrong : (2 : Ledger.Asset) = 1 := h.config.2
  contradiction

/-- Closing order 0 cannot transfer ownership of order 1. -/
theorem rejects_other_owner :
    ¬ Cancel traded { refunded 4 with owner := fun _ => some 2 } 0 2 4 := by
  intro h
  have untouched := h.others 1 (by decide)
  revert untouched
  decide

/-- The payout for order 0 cannot consume the two units still owed on order 1. -/
theorem rejects_other_claimed :
    ¬ Claim (refunded 4) { paid 4 with claimed := fun k => if k = 0 then 4 else 2 } 0 2 4 := by
  intro h
  have untouched := h.others 1 (by decide)
  revert untouched
  decide

theorem rejects_early_stale (t : Book 3 2) (amount : Int) : ¬ Stale traded t 0 amount := by
  intro h
  exact (by decide : ¬ traded.skips 0 > traded.maxSkips) h.condition

theorem rejects_wrong_owner (t : Book 3 2) (amount : Int) : ¬ Cancel traded t 0 1 amount := by
  intro h
  have wrong : (2 : Fin 3) = 1 := h.owner.2.symm.trans h.condition
  contradiction

/-- The quote supply and custody debit still match, but the trader takes the payout. -/
def diverted : Book 3 2 :=
  { paid 4 with balance := fun coin who =>
      if coin = 1 then (if who = 0 then 2 else if who = 1 then 8 else 0)
      else (paid 4).balance coin who }

theorem rejects_diversion : ¬ Claim (refunded 4) diverted 0 2 4 := by
  intro h
  have wrong : (0 : Int) = 4 := h.balances 2 1
  contradiction

theorem rejects_double_claim (t : Book 3 2) (actor : Fin 3) (amount : Int) :
    ¬ Claim (paid 4) t 0 actor amount := by
  intro h
  have due : amount = 4 - 4 := h.due
  have positive := h.positive
  omega

end SoraSwap.TwammPaymentsExamples
