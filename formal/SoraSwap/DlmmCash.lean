/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmTerms

/-!
Balance effects of the eleven methods for one deployment, with the
router's two intermediate balances cancelled at the invocation boundary.
Both the position owner and the trader come from the approved authority.
-/
namespace SoraSwap.DlmmCash
open DlmmTerms (Terms terms edit)
open LiquidityPosted (Manager Ready Applied State)
open PostedHistory (Policy batch Approved)
open Ledger (Asset)
open MultiSigner (Call)
open AssetPermit (Approval)
open SwapIntent (Venue Quote Route)

variable {n : Nat} {d : Policy n} {c : Manager n} {x : Call n} {s z : State n}
  {actor vault : Fin n} {asset : Bool → Asset} {u v : Ledger.State n} {i : Terms}

/-- Exact cash constraints on the authority. The other clauses below
    also protect the router and other users through the same transfers. -/
def Settled (asset : Bool → Asset) (u v : Ledger.State n) (actor : Fin n) : Terms → Prop
  | .swap side amount minimum full =>
    ∃ used paid, 0 < used ∧ used ≤ amount ∧ (full = true → used = amount) ∧
      0 < paid ∧ minimum ≤ paid ∧
      v.balance (asset side) actor + used = u.balance (asset side) actor ∧
      v.balance (asset (!side)) actor = u.balance (asset (!side)) actor + paid
  | .deposit base quote =>
    v.balance (asset true) actor + base = u.balance (asset true) actor ∧
    v.balance (asset false) actor + quote = u.balance (asset false) actor
  | .payout => ∀ side, u.balance (asset side) actor ≤ v.balance (asset side) actor

structure Cash (asset : Bool → Asset) (vault : Fin n) (u v : Ledger.State n)
    (actor : Fin n) (i : Terms) : Prop where
  outside : actor ≠ vault
  settled : Settled asset u v actor i
  bystander : ∀ w, w ≠ actor → w ≠ vault → ∀ a, v.balance a w = u.balance a w
  other : ∀ a, a ≠ asset true → a ≠ asset false → v.balance a = u.balance a

private theorem legs {base quote : Nat} {src dst : Fin n}
    (b : AuctionSettlement.Paid u v src dst (asset true) base)
    (q : AuctionSettlement.Paid u v src dst (asset false) quote)
    (frame : AuctionSettlement.Frame u v (asset true) (asset false))
    (w : Fin n) (left : w ≠ src) (right : w ≠ dst) (a : Asset) :
    v.balance a w = u.balance a w := by
  by_cases same : a = asset true
  · exact same.symm ▸ b.2.2 w left right
  by_cases coin : a = asset false
  · exact coin.symm ▸ q.2.2 w left right
  rw [frame.2 a same coin]

theorem liquidity {raw : String} {change : LiquidityPosted.Change}
    {p : LiquidityPosted.Pick c s actor raw change} {ops : List (Ledger.Op n)}
    (effect : LiquidityPosted.Effect p ops z) :
    Cash s.market.asset s.market.vault s.ledger z.ledger actor (edit change) := by
  cases effect with
  | add kind _ _ _ order run =>
    rw [congrArg edit kind]
    rw [order] at run
    obtain ⟨b,q,frame⟩ := AuctionSettlement.legs p.outside s.market.distinct run
    exact ⟨p.outside,⟨b.1,q.1⟩,legs b q frame,frame.2⟩
  | remove kind _ _ order run | collect kind _ order run =>
    subst change
    rw [order] at run
    obtain ⟨b,q,frame⟩ := AuctionSettlement.legs p.outside.symm s.market.distinct run
    refine ⟨p.outside,?_,fun w left right => legs b q frame w right left,frame.2⟩
    change ∀ side, _ ≤ _
    intro side
    cases side
    · exact q.2.1.symm ▸ Nat.le_add_right _ _
    · exact b.2.1.symm ▸ Nat.le_add_right _ _

theorem swap {venue : Venue n} {r : Route} {q : Quote n} {t : AssetIntent.Ticket}
    {users : MultiSigner.Directory} {ρ : AssetInstruction.Resolution n}
    (priced : SwapIntent.Priced venue r users ρ t q)
    (paid : SwapIntent.Settlement venue r q u v) :
    Cash venue.asset venue.vault u v q.trader (.swap venue.base q.amount q.minimum r.full) := by
  refine ⟨priced.outside,⟨q.used,q.paid,priced.debit.1,priced.debit.2.1,priced.debit.2.2,
    priced.credit.1,priced.credit.2,paid.traderPaid,paid.traderReceived⟩,?_,?_⟩
  · intro w first second a
    by_cases left : a = venue.input
    · rw [left]; simpa only [ite_eq_right first,ite_eq_right second,Nat.add_zero] using paid.input w
    by_cases right : a = venue.output
    · rw [right]; simpa only [ite_eq_right first,ite_eq_right second,Nat.add_zero] using paid.output w
    rw [paid.other a left right]
  intro a left right
  apply paid.other <;> simp only [Venue.input,Venue.output] <;> cases venue.base <;> assumption

theorem checked (ready : Ready c s) (app : Applied d c s x z) :
    ∃ a actor i, Approved d (batch x) a ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      terms d.resolve c (WriterBody.input a.ticket) = some i ∧
      Cash c.pool.market.asset c.pool.market.vault s.ledger z.ledger actor i := by
  have stable := LiquidityHistory.preserved ready.2
  cases app with
  | @edit w a r actor raw change p e =>
    have who := e.authority
    have addr := e.address
    obtain ⟨_,_,_,root,issued⟩ := e.approved
    rw [issued.valid.authority] at who
    rw [issued.valid.address] at addr
    have cash := liquidity e.effect
    rw [stable.asset,stable.vault] at cash
    exact ⟨a,actor,edit change,e.approved,who,DlmmTerms.liquidity (d := d)
      (root.trans e.entry) (Option.some.inj addr) e.parsed,cash⟩
  | @swap w a r q approved fixed price =>
    let venue := c.pool.snapshot a.ticket
    have assets : venue.asset = c.pool.market.asset := price.fresh.market.assets.trans stable.asset
    have vaults : venue.vault = c.pool.market.vault := price.fresh.market.vault.trans stable.vault
    have cash : Cash venue.asset venue.vault s.ledger w.ledger _ _ := swap price.priced price.settled
    rw [assets,vaults] at cash
    exact ⟨a,q.trader,_,approved,price.priced.trader,DlmmTerms.trade (d := d)
      (price.entry.trans price.name) fixed.1 assets price.quote,cash⟩

theorem bounds (cash : Cash asset vault u v actor i) (side : Bool) :
    u.balance (asset side) actor - v.balance (asset side) actor ≤ i.cap side ∧
    i.floor side ≤ v.balance (asset side) actor - u.balance (asset side) actor := by
  have eq := cash.settled
  cases i with
  | swap base amount minimum full =>
    obtain ⟨_,_,_,_,_,_,_,_,_⟩ := eq
    cases base <;> cases side <;> simp [Terms.cap,Terms.floor] at * <;> omega
  | deposit a b =>
    obtain ⟨_,_⟩ := eq
    cases side <;> simp [Terms.cap,Terms.floor] <;> omega
  | payout =>
    have := eq side
    simp [Terms.cap,Terms.floor,this]

end SoraSwap.DlmmCash
