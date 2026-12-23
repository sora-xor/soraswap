/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmGross

/-! A routed swap has four principal transfers. The router holds the
trader's input after the first and the vault's output after the third.
Neither pass requires any opening principal at the router. -/
namespace SoraSwap.DlmmForwarding
open LiquidityPosted (Manager State)
open PostedHistory (Policy)
open DlmmReturn (Notice)
open DlmmPayment (Paid)
open DlmmGross (routed)
open Ledger (Asset)
open MultiSigner (Call)
open FundingLedger (book change)
open FundingPlan (total)

variable {n : Nat} {c : Manager n} {s z : State n} {d : Policy n} {x : Call n}
  {row : Notice n}

/-- Tie the four executed legs to the deployment, signed quantities,
trader and actual fill. -/
structure Route (c : Manager n) (x : Call n) (row : Notice n)
    (side : Bool) (amount minimum : Nat) : Prop where
  address : row.ticket.address = c.pool.routerAddress
  terms : row.terms = .swap side amount minimum true
  input : row.ticket.args.lookup "amount_in" = some (AssetNumber.magnitude amount)
  limit : row.ticket.args.lookup "min_out" = some (AssetNumber.magnitude minimum)
  positive : 0 < amount
  output : 0 < row.result ∧ minimum ≤ row.result
  distinct : c.pool.market.asset side ≠ c.pool.market.asset (!side)
  outside : row.actor ≠ c.pool.market.vault
  trader : c.pool.router ≠ row.actor
  vault : c.pool.router ≠ c.pool.market.vault
  ordered : x.inv.ops = Flows.route (c.pool.market.asset side) (c.pool.market.asset (!side))
    row.actor c.pool.router c.pool.market.vault amount row.result

theorem ordered (paid : Paid d c s z x row) (via : routed row = true) :
    ∃ side amount minimum, Route c x row side amount minimum := by
  have stable := LiquidityHistory.preserved paid.prior.2
  have outside := paid.cash.outside
  cases paid.basis with
  | @edit _ approval r _ _ _ _ _ order _ =>
    obtain ⟨_,_,_,root,_⟩ := order.approved
    have same : approval.ticket.signature.root = r.name := root.trans order.entry
    have no : SwapIntent.route r.name = none := by cases r <;> decide +kernel
    simp [routed,same,no] at via
  | @swap _ approval r q _ fixed quote =>
    let v := c.pool.snapshot approval.ticket
    have assets : v.asset = c.pool.market.asset := quote.fresh.market.assets.trans stable.asset
    have router : v.router = c.pool.router := fixed.2.1
    have vault : v.vault = c.pool.market.vault := quote.fresh.market.vault.trans stable.vault
    have name : approval.ticket.signature.root = r.name := quote.entry.trans quote.name
    have enabled : r.via = true := by simpa [routed,name,SwapIntent.named] using via
    have full : r.full = true := by cases r <;> first | rfl | contradiction
    have entire : q.used = q.amount := quote.priced.debit.2.2 full
    have other : v.router ≠ q.trader ∧ v.router ≠ v.vault := quote.priced.middle enabled
    have ops : SwapIntent.instructions v r q = x.inv.ops := quote.ordered
    refine ⟨v.base,q.amount,q.minimum,?_,?_,quote.priced.input,quote.priced.limit,
      entire ▸ quote.priced.debit.1,quote.priced.credit,?_,outside,?_,?_,?_⟩
    · simpa only [enabled,ite_true,LiquidityPosted.pool] using fixed.1
    · simp only [full]; rfl
    · rw [← assets]
      exact v.different
    · rw [← router]
      exact other.1
    · rw [← router,← vault]
      exact other.2
    · rw [← ops,SwapIntent.instructions,ite_eq_left enabled,entire,← assets,← router,← vault]
      rfl

def inFlight (asset : Bool → Asset) (row : Notice n) (a : Asset) (i : Nat) :=
  match row.terms with
  | .swap side amount _ _ =>
    if i = 1 ∧ a = asset side then amount else
    if i = 3 ∧ a = asset (!side) then row.result else 0
  | _ => 0

private theorem through {trader router vault : Fin n} {u v : Asset}
    (person : router ≠ trader) (pool : router ≠ vault) (q p : Nat) (a : Asset) (i : Nat) :
    total (change (.balance a router)) ((Flows.route u v trader router vault q p).take i) =
      ⟨0,if i = 1 ∧ a = u then q else if i = 3 ∧ a = v then p else 0⟩ := by
  obtain _ | _ | _ | _ | i := i <;>
    by_cases first : a = u <;> by_cases second : a = v <;>
    simp_all [Flows.route,total,FundingPlan.join,FundingPlan.empty,change,Ledger.debit,Ledger.credit]

theorem summary (paid : Paid d c s z x row) (via : routed row = true) (a : Asset) (i : Nat) :
    total (change (.balance a c.pool.router)) (x.inv.ops.take i) =
      ⟨0,inFlight c.pool.market.asset row a i⟩ := by
  obtain ⟨side,amount,minimum,route⟩ := ordered paid via
  rw [route.ordered,inFlight,route.terms]
  exact through route.trader route.vault _ _ _ _

theorem balance (paid : Paid d c s z x row) (via : routed row = true) (a : Asset) (i : Nat) :
    (book s.ledger (x.inv.ops.take i)).balance a c.pool.router =
      s.ledger.balance a c.pool.router + inFlight c.pool.market.asset row a i := by
  simp only [book,summary paid via,FundingPlan.close,Nat.sub_zero]

theorem required (paid : Paid d c s z x row) (via : routed row = true) (a : Asset) (i : Nat) :
    FundingLedger.required (x.inv.ops.take i) (.balance a c.pool.router) = 0 := by
  rw [FundingLedger.required,summary paid via]

/-- For each side, the router's balance exceeds its opening amount at
only the cut between that side's incoming and outgoing transfers. -/
theorem byAsset (paid : Paid d c s z x row) (via : routed row = true) :
    ∃ side amount minimum, Route c x row side amount minimum ∧ ∀ i : Nat,
      (book s.ledger (x.inv.ops.take i)).balance (c.pool.market.asset side) c.pool.router =
        s.ledger.balance (c.pool.market.asset side) c.pool.router + (if i = 1 then amount else 0) ∧
      (book s.ledger (x.inv.ops.take i)).balance (c.pool.market.asset (!side)) c.pool.router =
        s.ledger.balance (c.pool.market.asset (!side)) c.pool.router + (if i = 3 then row.result else 0) := by
  obtain ⟨side,amount,minimum,route⟩ := ordered paid via
  refine ⟨side,amount,minimum,route,fun i => ?_⟩
  simp [balance paid via,inFlight,route.terms,route.distinct,route.distinct.symm]

theorem returned (paid : Paid d c s z x row) (via : routed row = true) (a : Asset) :
    z.ledger.balance a c.pool.router = s.ledger.balance a c.pool.router := by
  obtain ⟨_,_,_,route⟩ := ordered paid via
  exact paid.cash.bystander _ route.trader route.vault a

theorem bounded (paid : Paid d c s z x row) (via : routed row = true) (a : Asset) (i : Nat) :
    inFlight c.pool.market.asset row a i ≤ DlmmGross.forwarded c.pool.market.asset row a := by
  obtain ⟨side,amount,minimum,route⟩ := ordered paid via
  rw [inFlight,DlmmGross.forwarded,route.terms]
  by_cases first : a = c.pool.market.asset side
  · subst a
    simp [route.distinct]
    split <;> simp
  · simp only [first,and_false,ite_false]
    split <;> simp_all

/-- The gross forwarded amount is attained at a real cut of this call. -/
theorem peak (paid : Paid d c s z x row) (via : routed row = true) (a : Asset) :
    ∃ i ≤ x.inv.ops.length,
      (book s.ledger (x.inv.ops.take i)).balance a c.pool.router =
        s.ledger.balance a c.pool.router + DlmmGross.forwarded c.pool.market.asset row a := by
  obtain ⟨side,amount,minimum,route⟩ := ordered paid via
  refine ⟨if a = c.pool.market.asset side then 1 else 3,?_,?_⟩
  · rw [route.ordered]
    simp only [Flows.route,List.length_cons,List.length_nil]
    split <;> decide
  · rw [balance paid via,inFlight,DlmmGross.forwarded,route.terms]
    by_cases input : a = c.pool.market.asset side <;> simp [input]

end SoraSwap.DlmmForwarding
