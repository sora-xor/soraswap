/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammDispatch
import SoraSwap.SaleInventory
import SoraSwap.Liquidation

/-!
Endpoint equations for the seven principal entrypoints with delegated writes.
An intermediate account disappears only to the extent that its receipts and
onward payments match in the admitted trace. Account and asset identifiers
may coincide. The ordered calls, host admission, and atomic publication come
from the respective execution models.
-/
namespace SoraSwap.DelegatedBalances
open Ledger
variable {n : Nat}

abbrev Amount (n : Nat) := Asset → Fin n → Nat

def atAccount (asset : Asset) (who : Fin n) (amount : Nat) : Amount n :=
  fun a i => if a = asset ∧ i = who then amount else 0

def plus (x y : Amount n) : Amount n := fun a i => x a i + y a i

/-- Endpoint amounts, without subtracting in truncated natural arithmetic.
    A transfer-only transaction preserves issuance rules as well as supply. -/
structure Net (s t : State n) (outgoing incoming : Amount n) : Prop where
  balances : ∀ a i, t.balance a i + outgoing a i = s.balance a i + incoming a i
  supply : t.supply = s.supply
  policy : t.policy = s.policy

variable {s u t : State n} {auth : Admit n} {x y z w : Amount n}

theorem Net.chain (first : Net s u x y) (last : Net u t y z) : Net s t x z := by
  refine ⟨fun a i => ?_, last.supply.trans first.supply, last.policy.trans first.policy⟩
  have h := first.balances a i
  have k := last.balances a i
  omega

theorem Net.combine (first : Net s u x y) (last : Net u t z w) :
    Net s t (plus x z) (plus y w) := by
  refine ⟨fun a i => ?_, last.supply.trans first.supply, last.policy.trans first.policy⟩
  have h := first.balances a i
  have k := last.balances a i
  unfold plus
  omega

theorem Net.unchanged (ok : Net s t x y) (a : Asset) (i : Fin n) :
    t.balance a i = s.balance a i ↔ x a i = y a i := by
  have h := ok.balances a i
  omega

/-- Once the endpoint amounts are fixed, there is no room to change an
    unrelated balance or issuance policy while preserving the equations. -/
theorem Net.unique (first : Net s t x y) (other : Net s u x y) : t = u := by
  have policy := first.policy.trans other.policy.symm
  have supply := first.supply.trans other.supply.symm
  have balances : t.balance = u.balance := by
    funext a i
    exact Nat.add_right_cancel ((first.balances a i).trans (other.balances a i).symm)
  cases t
  cases u
  congr

private theorem transfer {a : Asset} {src dst : Fin n} {q : Nat}
    (ok : step auth s ⟨a, .transfer src dst q⟩ = some t) :
    Net s t (atAccount a src q) (atAccount a dst q) := by
  obtain ⟨_, bal, supply⟩ := exact_step ok
  constructor
  · intro coin i
    by_cases h : coin = a
    · subst coin
      simpa [atAccount, debit, credit] using (bal i).2
    · simp [atAccount, h, (frame ok coin h).2.2]
  · funext coin
    by_cases h : coin = a
    · subst coin
      simpa [issued, destroyed] using supply
    · exact (frame ok coin h).2.1
  · funext coin
    by_cases h : coin = a
    · subst coin
      exact transfer_policy ok
    · exact (frame ok coin h).1

/-- The router's two incoming and two outgoing legs cancel exactly. This also
    accounts for a router which is itself one of the payment endpoints. -/
theorem route {a b : Asset} {user router vault : Fin n} {input paid : Nat}
    (ok : run auth s (Flows.route a b user router vault input paid) = some t) :
    Net s t (plus (atAccount a user input) (atAccount b vault paid))
            (plus (atAccount a vault input) (atAccount b user paid)) := by
  simp only [Flows.route, run, Option.bind_eq_some_iff] at ok
  obtain ⟨_,h₁,_,h₂,_,h₃,_,h₄,endState⟩ := ok
  cases Option.some.inj endState
  exact ((transfer h₁).chain (transfer h₂)).combine ((transfer h₃).chain (transfer h₄))

section Tick
open TwammReplay (Host Entry)
open TwammOnline (effects)

/-- Count paid replies to routes only. A successful price quote contributes
    no principal, even if the quoted quantity equals a subsequent payment. -/
def slice (h : Host n) (outgoing : Bool) : Entry → Amount n
  | (.route d input _, some (.amount paid)) =>
    let user := h.venue.custody
    let vault := h.venue.vault
    plus (atAccount (h.market.asset d) (if outgoing then user else vault) input)
      (atAccount (h.market.asset (!d)) (if outgoing then vault else user) paid)
  | _ => fun _ _ => 0

def total (h : Host n) (outgoing : Bool) : List Entry → Amount n
  | [] => fun _ _ => 0
  | e :: es => plus (slice h outgoing e) (total h outgoing es)

/-- A directional dispatch with a matching pool snapshot and full-fill
    quote has both the output bound and the exact endpoint equations. -/
theorem dispatched {h : Host n} {a z : SwapHistory.State n} {pool : SwapExecution.Pool}
    {d : Bool} {input paid minimum : Nat}
    (source : TwammReplay.Source h a d pool)
    (priced : SwapExecution.execute pool input 0 true = some (input, paid))
    (ok : TwammReplay.dispatch h a (.route d input minimum) = some (z, .amount paid)) :
    let e : Entry := (.route d input minimum, some (.amount paid))
    minimum ≤ paid ∧ Net a.ledger z.ledger (slice h true e) (slice h false e) := by
  obtain ⟨bound,_,admitted,rfl⟩ := (TwammReplay.route_iff source priced).mp ok
  exact ⟨bound, route admitted⟩

private theorem entry {h : Host n} {e : Entry}
    (ok : run auth s (effects h e) = some t) : Net s t (slice h true e) (slice h false e) := by
  rcases e with ⟨(_ | ⟨_,_,_⟩ | ⟨_,_,_⟩), (_ | (⟨_⟩ | ⟨_⟩))⟩
  all_goals first
    | exact route ok
    | simp [effects, run] at ok; subst t; exact ⟨fun _ _ => rfl, rfl, rfl⟩

theorem routes {h : Host n} {es : List Entry}
    (ok : run auth s (es.flatMap (effects h)) = some t) :
    Net s t (total h true es) (total h false es) := by
  induction es generalizing s with
  | nil =>
    simp [run] at ok
    subst t
    exact ⟨fun _ _ => rfl, rfl, rfl⟩
  | cons e es ih =>
    rw [List.flatMap_cons] at ok
    obtain ⟨_, paid, rest⟩ := Liquidation.two_batches ok
    exact (entry paid).combine (ih rest)

theorem tick (h : Host n) (allow : TwammOnline.Gate n) (rule : TwammDispatch.Policy n)
    (book : TwammTick.Projection.Book) (now previous : Nat) (side : Nat → Bool)
    (a : SwapHistory.State n) :
    let outcome := TwammDispatch.tick h allow rule book now previous side a
    if outcome.status = .committed then
      Net a.ledger outcome.published.pool.ledger
        (total h true outcome.entries) (total h false outcome.entries)
    else outcome.published.pool.ledger = a.ledger := by
  dsimp only
  split
  · rename_i ok
    obtain ⟨_,_,_,_,_,_,admitted,published⟩ := TwammDispatch.success ok
    rw [published]
    exact routes admitted
  · rename_i failed
    rw [TwammDispatch.rollback failed]
    rfl
end Tick

section Launch
open SaleActivation.Projection (Route Result activate proceeds)
open SaleInventory.Projection (addClaims prepare deposit finalize)
open SaleLifecycle.Projection (Book closeAt finish request)
open SaleCustody.Projection (Factory record)
open AuctionSettlement.Projection (leg)
open Liquidity.Projection (pair)

variable {e : Route n} {r : Liquidity.Request} {b q : Liquidity.Side}
  {terms : SaleIssuance.Terms n} {sale : Launchpad.Sale} {result : Result n}
  {execAuth poolAuth saleAuth : Admit n} {amount id now shares : Nat}
  {book sales : Book} {f : Factory n} {caller : Fin n}

private theorem payment {a : Asset} {src dst : Fin n}
    (ok : run auth s (leg src dst a amount) = some t) :
    Net s t (atAccount a src amount) (atAccount a dst amount) := by
  unfold leg at ok
  split at ok
  · simp only [run, Option.bind_eq_some_iff] at ok
    obtain ⟨_,paid,done⟩ := ok
    cases Option.some.inj done
    exact transfer paid
  · rename_i zero
    have : amount = 0 := by omega
    simp [run] at ok
    subst t
    exact ⟨fun _ _ => by simp [atAccount, this], rfl, rfl⟩

def seed (e : Route n) (r : Liquidity.Request) (who : Fin n) :=
  plus (atAccount e.base who r.base) (atAccount e.quote who r.quote)

private theorem funding {src dst : Fin n}
    (ok : run auth s (pair src dst e.base e.quote r.base r.quote) = some t) :
    Net s t (seed e r src) (seed e r dst) := by
  obtain ⟨_,left,right⟩ := Liquidation.two_batches ok
  exact (payment left).combine (payment right)

/-- Liquidity executor and nested pool. Each hop may have its own grant. -/
theorem executor
    (first : run execAuth s (pair terms.factory e.executor e.base e.quote r.base r.quote) = some u)
    (second : run poolAuth u (pair e.executor e.vault e.base e.quote r.base r.quote) = some t) :
    Net s t (seed e r terms.factory) (seed e r e.vault) :=
  (funding first).chain (funding second)

def raisedAndSeed (e : Route n) (r : Liquidity.Request) (raised : Nat) (who : Fin n) :=
  plus (atAccount e.base who raised) (atAccount e.quote who r.quote)

def distribution (e : Route n) (r : Liquidity.Request) (raised : Nat) (treasury : Fin n) :=
  plus (seed e r e.vault) (atAccount e.base treasury (raised - r.base))

/-- Factory seeding consumes the raised payment and the seed quantity.
    Only the part of the payment outside the seed goes to treasury. -/
theorem activation
    (ok : activate terms sale e r b q s execAuth poolAuth saleAuth = some result) :
    Net s result.ledger (raisedAndSeed e r sale.raised terms.factory)
      (distribution e r sale.raised terms.treasury) := by
  have h := SaleActivation.legs ok
  have enough := (SaleActivation.guards h.permission).2.2.2.2.2.2.2.1
  have pool := executor h.funded h.added
  have paid := h.released
  simp only [pair, leg, Nat.lt_irrefl, ite_false, List.append_nil] at paid
  have proceedsPaid := payment (a := e.base) (amount := proceeds sale r) paid
  have net := pool.combine proceedsPaid
  refine ⟨fun a i => ?_, net.supply, net.policy⟩
  have eq := net.balances a i
  simp only [raisedAndSeed, distribution, plus, seed, atAccount, proceeds] at eq ⊢
  by_cases h : a = e.base ∧ i = terms.factory <;> simp [h] at eq ⊢ <;> omega

private theorem closing (ok : prepare f book id caller now = some sales) :
    (sales.sale id).raised = (book.sale id).raised := by
  unfold prepare at ok
  split at ok
  · split at ok
    · simp only [request, ite_true] at ok
      split at ok
      · cases ok
        simp only [closeAt]
        split
        · rename_i same
          simp [finish, ← same]
        · rfl
      · contradiction
    · cases ok; rfl
  · contradiction

private theorem claims (ok : addClaims f s book id auth caller amount = some (u, sales)) :
    (sales.sale id).raised = (book.sale id).raised ∧
    Net s u (atAccount (f.terms id).token caller amount)
      (atAccount (f.terms id).token (f.terms id).factory amount) := by
  unfold addClaims at ok
  split at ok
  · obtain ⟨⟨_,_⟩,funded,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    unfold deposit at funded
    split at funded
    · obtain ⟨_,paid,eq⟩ := Option.map_eq_some_iff.mp funded
      cases eq
      exact ⟨by simp [record], transfer paid⟩
    · contradiction
  · rename_i zero
    have : amount = 0 := by omega
    cases ok
    exact ⟨rfl, fun _ _ => by simp [atAccount, this], rfl, rfl⟩

/-- Finalization includes the optional deposit of claim inventory *before*
    seeding. All amounts are expressed using the original book and request. -/
theorem finalize_sale
    (ok : finalize f s book id e r b q amount execAuth poolAuth saleAuth = some (t,sales,shares)) :
    let c := f.terms id
    let raised := (book.sale id).raised
    Net s t
      (plus (atAccount c.token e.caller amount) (raisedAndSeed e r raised c.factory))
      (plus (atAccount c.token c.factory amount) (distribution e r raised c.treasury)) := by
  simp only [finalize, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨_,closed,⟨_,_⟩,added,_,active,rfl,rfl,rfl⟩ := ok
  obtain ⟨same,funded⟩ := claims added
  have net := funded.combine (activation active)
  rw [same, closing closed] at net
  exact net
end Launch

end SoraSwap.DelegatedBalances
