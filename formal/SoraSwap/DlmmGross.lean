/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmPayment

/-! Gross principal flows over the actual operations of the eleven DLMM
writers. In one invocation each wallet outside the forwarding role can
only send or receive a given asset. Net balance limits therefore apply to
the whole debit, without cancellation against a credit. -/
namespace SoraSwap.DlmmGross
open LiquidityPosted (Manager State)
open PostedHistory (Policy)
open DlmmReturn (Notice)
open DlmmPayment (Paid)
open Ledger (Op Asset)
open MultiSigner (Call)
open FundingLedger (change)

variable {n : Nat} {c : Manager n} {s z : State n} {d : Policy n} {x : Call n}
  {row : Notice n} {w : Fin n}

def OneWay (w : Fin n) (xs : List (Op n)) :=
  ∀ a, FundingPlan.paid (change (.balance a w)) xs = 0 ∨
    FundingPlan.received (change (.balance a w)) xs = 0

private theorem debit (a b : Asset) (src dst : Fin n) (q : Nat) :
    (change (.balance a w) ⟨b,.transfer src dst q⟩).need =
      (if a = b then if w = src then q else 0 else 0) := by
  by_cases same : a = b <;> simp [change,Ledger.debit,FundingPlan.empty,same]

private theorem credit (a b : Asset) (src dst : Fin n) (q : Nat) :
    (change (.balance a w) ⟨b,.transfer src dst q⟩).left =
      (if a = b then if w = dst then q else 0 else 0) := by
  by_cases same : a = b <;> simp [change,Ledger.credit,FundingPlan.empty,same]

private theorem liquidity {src dst : Fin n} (outside : src ≠ dst)
    (m : SwapHistory.Market n) (u v : Nat) :
    OneWay w (LiquidityPosted.legs m src dst u v) := by
  intro a
  by_cases source : w = src
  · right
    subst w
    by_cases first : 0 < u <;> by_cases second : 0 < v <;>
      simp [LiquidityPosted.legs,Liquidity.Projection.pair,AuctionSettlement.Projection.leg,
        first,second,FundingPlan.received,credit,outside]
  · left
    by_cases first : 0 < u <;> by_cases second : 0 < v <;>
      simp [LiquidityPosted.legs,Liquidity.Projection.pair,AuctionSettlement.Projection.leg,
        first,second,FundingPlan.paid,debit,source]

private theorem trade {v : SwapIntent.Venue n} {r : SwapIntent.Route} {q : SwapIntent.Quote n}
    (outside : q.trader ≠ v.vault) (direct : r.via = true → w ≠ v.router) :
    OneWay w (SwapIntent.instructions v r q) := by
  intro a
  by_cases input : a = v.input
  · subst a
    by_cases trader : w = q.trader
    · right
      have vault : w ≠ v.vault := trader.symm ▸ outside
      unfold SwapIntent.instructions
      split
      · rename_i via
        simp [Flows.route,FundingPlan.received,credit,v.different,vault,direct via]
      · simp [IndexedSwap.transfers,FundingPlan.received,credit,v.different,vault]
    · left
      unfold SwapIntent.instructions
      split
      · rename_i via
        simp [Flows.route,FundingPlan.paid,debit,v.different,trader,direct via]
      · simp [IndexedSwap.transfers,FundingPlan.paid,debit,v.different,trader]
  · by_cases trader : w = q.trader
    · left
      have vault : w ≠ v.vault := trader.symm ▸ outside
      unfold SwapIntent.instructions
      split
      · rename_i via
        simp [Flows.route,FundingPlan.paid,debit,input,vault,direct via]
      · simp [IndexedSwap.transfers,FundingPlan.paid,debit,input,vault]
    · right
      unfold SwapIntent.instructions
      split
      · rename_i via
        simp [Flows.route,FundingPlan.received,credit,input,trader,direct via]
      · simp [IndexedSwap.transfers,FundingPlan.received,credit,input,trader]

def routed (row : Notice n) :=
  (SwapIntent.route row.ticket.signature.root).any SwapIntent.Route.via

theorem oneWay (paid : Paid d c s z x row)
    (outside : w ≠ c.pool.router ∨ w = row.actor ∨ w = c.pool.market.vault ∨ routed row = false) :
    OneWay w x.inv.ops := by
  have stable := LiquidityHistory.preserved paid.prior.2
  cases paid.basis with
  | @edit _ _ _ _ _ _ _ p order _ =>
    cases order.effect with
    | add _ _ _ _ movement _ =>
      rw [movement]
      exact liquidity p.outside _ _ _
    | remove _ _ _ movement _ | collect _ _ movement _ =>
      rw [movement]
      exact liquidity p.outside.symm _ _ _
  | @swap u a r q _ fixed quote =>
    let v := c.pool.snapshot a.ticket
    have router : v.router = c.pool.router := fixed.2.1
    have vault : v.vault = c.pool.market.vault := quote.fresh.market.vault.trans stable.vault
    have order : SwapIntent.instructions v r q = x.inv.ops := quote.ordered
    rw [← order]
    refine trade quote.priced.outside ?_
    intro via
    obtain ⟨distinct,other⟩ := quote.priced.middle via
    rcases outside with notRouter|actor|pool|direct
    · exact router.symm ▸ notRouter
    · exact actor.symm ▸ distinct.symm
    · rw [pool,← vault]; exact other.symm
    · have same : a.ticket.signature.root = r.name := quote.entry.trans quote.name
      simp [routed,same,SwapIntent.named,via] at direct

/-- Exact gross amounts for each asset. This also covers a trader or
vault with the router's identity when the call does not forward. -/
theorem gross (paid : Paid d c s z x row)
    (outside : w ≠ c.pool.router ∨ w = row.actor ∨ w = c.pool.market.vault ∨ routed row = false) (a : Asset) :
    FundingPlan.paid (change (.balance a w)) x.inv.ops = s.ledger.balance a w - z.ledger.balance a w ∧
    FundingPlan.received (change (.balance a w)) x.inv.ops = z.ledger.balance a w - s.ledger.balance a w := by
  have eq := paid.funding.journal.balance (.balance a w)
  simp only [FundingLedger.amount] at eq
  have exclusive := oneWay paid outside a
  omega

theorem bystander (paid : Paid d c s z x row) (vault : w ≠ c.pool.market.vault)
    (router : w ≠ c.pool.router) (other : w ≠ row.actor) (a : Asset) :
    FundingPlan.paid (change (.balance a w)) x.inv.ops = 0 ∧
    FundingPlan.received (change (.balance a w)) x.inv.ops = 0 := by
  have eq := gross paid (.inl router) a
  simpa only [paid.cash.bystander w other vault a,Nat.sub_self] using eq

theorem actor (paid : Paid d c s z x row) (side : Bool) :
    FundingPlan.paid (change (.balance (c.pool.market.asset side) row.actor)) x.inv.ops ≤
      row.terms.cap side ∧ row.terms.floor side ≤
    FundingPlan.received (change (.balance (c.pool.market.asset side) row.actor)) x.inv.ops := by
  obtain ⟨debits,credits⟩ := gross paid (.inr (.inl rfl)) (c.pool.market.asset side)
  rw [debits,credits]
  exact DlmmCash.bounds paid.cash side

theorem bounded (paid : Paid d c s z x row) (vault : w ≠ c.pool.market.vault)
    (router : w ≠ c.pool.router) (side : Bool) :
    FundingPlan.paid (change (.balance (c.pool.market.asset side) w)) x.inv.ops ≤
      (if w = row.actor then row.terms.cap side else 0) ∧
    (if w = row.actor then row.terms.floor side else 0) ≤
      FundingPlan.received (change (.balance (c.pool.market.asset side) w)) x.inv.ops := by
  by_cases same : w = row.actor
  · subst w
    simpa only [ite_true] using actor paid side
  · simp [same,(bystander paid vault router same (c.pool.market.asset side)).1]

/-- Gross forwarded amount for either pool asset, and zero for every
other asset. A routed trade must fill the entire signed input. -/
def forwarded (asset : Bool → Asset) (row : Notice n) (a : Asset) :=
  match row.terms with
  | .swap side amount _ _ =>
    if a = asset side then amount else if a = asset (!side) then row.result else 0
  | _ => 0

theorem router (paid : Paid d c s z x row) (via : routed row = true) (a : Asset) :
    FundingPlan.paid (change (.balance a c.pool.router)) x.inv.ops =
      forwarded c.pool.market.asset row a ∧
    FundingPlan.received (change (.balance a c.pool.router)) x.inv.ops =
      forwarded c.pool.market.asset row a := by
  have stable := LiquidityHistory.preserved paid.prior.2
  cases paid.basis with
  | @edit _ approval r _ _ _ _ _ order _ =>
    obtain ⟨_,_,_,root,_⟩ := order.approved
    have same : approval.ticket.signature.root = r.name := root.trans order.entry
    have no : SwapIntent.route r.name = none := by cases r <;> decide +kernel
    simp [routed,same,no] at via
  | @swap _ approval r q _ fixed quote =>
    let v := c.pool.snapshot approval.ticket
    have assets : v.asset = c.pool.market.asset := quote.fresh.market.assets.trans stable.asset
    have middle : v.router = c.pool.router := fixed.2.1
    have order : SwapIntent.instructions v r q = x.inv.ops := quote.ordered
    have name : approval.ticket.signature.root = r.name := quote.entry.trans quote.name
    have enabled : r.via = true := by simpa [routed,name,SwapIntent.named] using via
    have full : r.full = true := by cases r <;> first | rfl | contradiction
    have entire : q.used = q.amount := quote.priced.debit.2.2 full
    have other : v.router ≠ q.trader ∧ v.router ≠ v.vault := quote.priced.middle enabled
    rw [← order,← assets,← middle,SwapIntent.instructions,ite_eq_left enabled]
    change _ = (if a = v.input then q.amount else if a = v.output then q.paid else 0) ∧
      _ = (if a = v.input then q.amount else if a = v.output then q.paid else 0)
    by_cases hit : a = v.input
    · subst a
      simp [Flows.route,FundingPlan.paid,FundingPlan.received,debit,credit,entire,
        other.1,other.2,v.different]
    · simp [Flows.route,FundingPlan.paid,FundingPlan.received,debit,credit,entire,
        other.1,other.2,hit]

theorem unrelated (paid : Paid d c s z x row) (a : Asset)
    (base : a ≠ c.pool.market.asset true) (quote : a ≠ c.pool.market.asset false) :
    FundingPlan.paid (change (.balance a w)) x.inv.ops = 0 ∧
    FundingPlan.received (change (.balance a w)) x.inv.ops = 0 := by
  by_cases special : w = c.pool.router ∧ routed row = true
  · obtain ⟨rfl,via⟩ := special
    have zero : forwarded c.pool.market.asset row a = 0 := by
      cases h : row.terms with
      | swap side _ _ _ => cases side <;> simp [forwarded,h,base,quote]
      | _ => simp [forwarded,h]
    simpa only [zero] using router paid via a
  · have outside : w ≠ c.pool.router ∨ w = row.actor ∨ w = c.pool.market.vault ∨ routed row = false := by
      by_cases eq : w = c.pool.router
      · exact .inr (.inr (.inr (Bool.eq_false_iff.mpr fun h => special ⟨eq,h⟩)))
      · exact .inl eq
    simpa only [paid.cash.other a base quote,Nat.sub_self] using gross paid outside a

end SoraSwap.DlmmGross
