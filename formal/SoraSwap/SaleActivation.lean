/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SalePayout
import SoraSwap.Liquidity

/-!
Composition of one committed launchpad activation across the factory,
executor and DLMM. Assume pinned targets, caller propagation, faithful
configuration reads and atomic rollback, including the treasury payment.
The bin and position checks outside the liquidity calculation are inputs.
-/
namespace SoraSwap.SaleActivation
open SalePayout
open Liquidity.Projection (pair accept deposit route)
open SaleCustody.Projection (Factory record)
variable {n : Nat}

namespace Projection

structure Route (n : Nat) where
  caller : Fin n
  executor : Fin n
  allowedFactory : Fin n
  allowedExecutor : Fin n
  vault : Fin n
  base : Ledger.Asset
  quote : Ledger.Asset
  initial : Int
  now : Nat
  plan : Bool
  paused : Bool

def permit (c : SaleIssuance.Terms n) (s : Launchpad.Sale) (e : Route n)
    (r : Liquidity.Request) : Bool :=
  match s.phase with
  | .ready deadline => decide (e.caller = c.owner ∧ e.now ≤ deadline ∧ e.plan ∧
      c.payment = e.base ∧ c.token = e.quote ∧ r.base > 0 ∧ r.quote > 0 ∧
      s.raised ≥ r.base ∧ s.seed ≥ r.quote ∧ s.inventory ≥ s.sold ∧
      !e.paused ∧ c.factory = e.allowedFactory ∧
      route true true e.executor e.allowedExecutor e.initial r)
  | _ => false

def seeded (s : Launchpad.Sale) (r : Liquidity.Request) :=
  { s with phase := .seeded, seed := s.seed - r.quote }

def proceeds (s : Launchpad.Sale) (r : Liquidity.Request) := s.raised - r.base

structure Result (n : Nat) where
  funded : Ledger.State n
  deposited : Ledger.State n
  ledger : Ledger.State n
  terms : Liquidity.Terms

def activate (c : SaleIssuance.Terms n) (s : Launchpad.Sale) (e : Route n)
    (r : Liquidity.Request) (b q : Liquidity.Side) (l : Ledger.State n)
    (execAuth poolAuth saleAuth : Ledger.Admit n) : Option (Result n) :=
  if permit c s e r then do
    let funded ← Ledger.run execAuth l (pair c.factory e.executor e.base e.quote r.base r.quote)
    let terms ← accept r b.reserve q.reserve b.total
    let added ← Ledger.run poolAuth funded (pair e.executor e.vault e.base e.quote r.base r.quote)
    if terms.minted > 0 then do
      let paid ← Ledger.run saleAuth added
        (AuctionSettlement.Projection.leg c.factory c.treasury c.payment (proceeds s r))
      some ⟨funded, added, paid, terms⟩
    else none
  else none

def commit (s : Launchpad.Sale) (l : Ledger.State n) (r : Liquidity.Request) :
    Option (Result n) → Launchpad.Sale × Ledger.State n × Nat
  | none => (s,l,0)
  | some z => (seeded s r, z.ledger, z.terms.minted)

end Projection
open Projection
variable {c : SaleIssuance.Terms n} {s : Launchpad.Sale} {e : Route n} {r : Liquidity.Request}
  {b q : Liquidity.Side} {l : Ledger.State n} {execAuth poolAuth saleAuth : Ledger.Admit n}
  {z : Result n}

structure Legs (c : SaleIssuance.Terms n) (s : Launchpad.Sale) (e : Route n)
    (r : Liquidity.Request) (b q : Liquidity.Side) (l : Ledger.State n)
    (execAuth poolAuth saleAuth : Ledger.Admit n) (z : Result n) : Prop where
  permission : permit c s e r
  funded : Ledger.run execAuth l (pair c.factory e.executor e.base e.quote r.base r.quote) =
    some z.funded
  terms : accept r b.reserve q.reserve b.total = some z.terms
  added : Ledger.run poolAuth z.funded (pair e.executor e.vault e.base e.quote r.base r.quote) =
    some z.deposited
  released : Ledger.run saleAuth z.deposited
    (pair c.factory c.treasury e.base e.quote (proceeds s r) 0) = some z.ledger

theorem guards (h : permit c s e r) :
    e.caller = c.owner ∧ c.payment = e.base ∧ c.token = e.quote ∧
    c.factory = e.allowedFactory ∧ e.executor = e.allowedExecutor ∧ r.bin = e.initial ∧
    r.minimum = 0 ∧ r.base ≤ s.raised ∧
    Launchpad.Step c.hard s (seeded s r) 0 (r.base + proceeds s r) 0 r.quote := by
  unfold permit at h
  split at h
  · rename_i deadline ready
    simp only [decide_eq_true_eq, route, ↓reduceIte] at h
    obtain ⟨who, time, _, pay, token, _, _, base, quote, full, _, sender, localAuth⟩ := h
    obtain ⟨executor, _, bin, _, _, minimum⟩ := localAuth
    exact ⟨who, pay, token, sender, executor, bin, minimum, base,
      .activate deadline e.now r.base r.quote ready time base quote full⟩
  · cases h

theorem legs (ok : activate c s e r b q l execAuth poolAuth saleAuth = some z) :
    Legs c s e r b q l execAuth poolAuth saleAuth z := by
  unfold activate at ok
  split at ok
  · rename_i allow
    simp only [bind, Option.bind_eq_some_iff] at ok
    obtain ⟨funded, first, terms, math, added, second, rest⟩ := ok
    split at rest
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
      obtain ⟨paid, third, rfl⟩ := rest
      refine ⟨allow, first, math, second, ?_⟩
      rw [(guards allow).2.1] at third
      simpa [pair, AuctionSettlement.Projection.leg] using third
    · cases rest
  · cases ok

theorem failed_final_transfer
    (first : Ledger.run execAuth l (pair c.factory e.executor e.base e.quote r.base r.quote) = some z.funded)
    (second : Ledger.run poolAuth z.funded (pair e.executor e.vault e.base e.quote r.base r.quote) =
      some z.deposited)
    (denied : Ledger.run saleAuth z.deposited
      (AuctionSettlement.Projection.leg c.factory c.treasury c.payment (proceeds s r)) = none) :
    commit s l r (activate c s e r b q l execAuth poolAuth saleAuth) = (s,l,0) := by
  unfold activate
  split
  · simp only [first, bind, Option.bind, second]
    cases accept r b.reserve q.reserve b.total <;> simp [denied, commit] <;>
      split <;> rfl
  · rfl

/-- The configured pool assets are the executor's assets. The factory
    and the pool use distinct balance accounts. -/
structure Bound (c : SaleIssuance.Terms n) (e : Route n) : Prop where
  distinct : e.base ≠ e.quote
  first : c.factory ≠ e.executor
  second : e.executor ≠ e.vault
  isolated : c.factory ≠ e.vault
  proceeds : c.factory ≠ c.treasury

structure Effects (c : SaleIssuance.Terms n) (s : Launchpad.Sale) (e : Route n)
    (r : Liquidity.Request) (l : Ledger.State n) (z : Result n) : Prop where
  baseIn : AuctionSettlement.Paid l z.funded c.factory e.executor e.base r.base
  quoteIn : AuctionSettlement.Paid l z.funded c.factory e.executor e.quote r.quote
  baseOut : AuctionSettlement.Paid z.funded z.deposited e.executor e.vault e.base r.base
  quoteOut : AuctionSettlement.Paid z.funded z.deposited e.executor e.vault e.quote r.quote
  treasury : AuctionSettlement.Paid z.deposited z.ledger c.factory c.treasury e.base (proceeds s r)
  quoteSame : AuctionSettlement.Paid z.deposited z.ledger c.factory c.treasury e.quote 0
  before : AuctionSettlement.Frame l z.funded e.base e.quote
  during : AuctionSettlement.Frame z.funded z.deposited e.base e.quote
  after : AuctionSettlement.Frame z.deposited z.ledger e.base e.quote

theorem Legs.effects (h : Legs c s e r b q l execAuth poolAuth saleAuth z)
    (cfg : Bound c e) : Effects c s e r l z := by
  obtain ⟨bi, qi, first⟩ := AuctionSettlement.legs cfg.first cfg.distinct h.funded
  obtain ⟨bo, qo, second⟩ := AuctionSettlement.legs cfg.second cfg.distinct h.added
  obtain ⟨bp, qp, third⟩ := AuctionSettlement.legs cfg.proceeds cfg.distinct h.released
  exact ⟨bi, qi, bo, qo, bp, qp, first, second, third⟩

theorem Effects.executor (h : Effects c s e r l z) (a : Nat) :
    z.deposited.balance a e.executor = l.balance a e.executor ∧ z.ledger.supply a = l.supply a := by
  refine ⟨?_, by rw [h.after.1, h.during.1, h.before.1]⟩
  by_cases base : a = e.base
  · rw [base]
    exact Nat.add_right_cancel (h.baseOut.1.trans h.baseIn.2.1)
  by_cases quote : a = e.quote
  · rw [quote]
    exact Nat.add_right_cancel (h.quoteOut.1.trans h.quoteIn.2.1)
  rw [h.during.2 a base quote, h.before.2 a base quote]

def spent (e : Route n) (s : Launchpad.Sale) (r : Liquidity.Request) (a : Nat) :=
  (if a = e.base then s.raised else 0) + (if a = e.quote then r.quote else 0)

theorem Effects.factory (h : Effects c s e r l z) (cfg : Bound c e)
    (covered : r.base ≤ s.raised) (a : Nat) :
    z.ledger.balance a c.factory + spent e s r a = l.balance a c.factory := by
  by_cases base : a = e.base
  · subst a
    have atExec := h.baseOut.2.2 _ cfg.first cfg.isolated
    have atSale := h.treasury.1
    have initial := h.baseIn.1
    unfold proceeds at atSale
    simp only [spent, ite_true, ite_eq_right cfg.distinct, Nat.add_zero]
    omega
  by_cases quote : a = e.quote
  · subst a
    have atExec := h.quoteOut.2.2 _ cfg.first cfg.isolated
    have atSale := h.quoteSame.1
    have initial := h.quoteIn.1
    simp only [spent, ite_true, ite_eq_right cfg.distinct.symm, Nat.zero_add]
    omega
  simp [spent, base, quote, h.after.2 a base quote, h.during.2 a base quote, h.before.2 a base quote]

private theorem runs {before after : Ledger.State n} {auth : Ledger.Admit n} {ops : List (Ledger.Op n)}
    (backed : Ledger.Backed before) (ok : Ledger.run auth before ops = some after) :
    Ledger.Backed after := by
  simpa [Ledger.commit, ok] using Ledger.batch_preserves auth ops backed

variable {f : Factory n} {origin : Ledger.State n} {names : List Nat}
  {book : SaleLifecycle.Projection.Book} {id : Nat}

theorem custody (pool : Pool f origin l names book) (known : id ∈ names)
    (cfg : Bound (f.terms id) e)
    (ok : activate (f.terms id) (book.sale id) e r b q l execAuth poolAuth saleAuth = some z) :
    Pool f origin z.ledger names (record book id (seeded (book.sale id) r)) := by
  have h := legs ok
  obtain ⟨factory, valid⟩ := pool.rows id known
  obtain ⟨_, pay, token, _, _, _, _, covered, op⟩ := guards h.permission
  obtain ⟨post, money, tokens⟩ := Launchpad.preserves valid op
  apply pool.reduce known post (runs (runs (runs pool.backed h.funded) h.added) h.released)
    (spent e (book.sale id) r)
  · rw [← factory]
    exact (h.effects cfg).factory cfg covered
  · intro a
    have price : r.base + proceeds (book.sale id) r = (book.sale id).raised :=
      Nat.add_sub_of_le covered
    rw [price, Nat.add_zero] at money
    rw [Nat.add_zero] at tokens
    simp only [allocated, spent, pay, token]
    grind

/-- A treasury may itself be the DLMM vault. The payment is then
    unallocated surplus, not part of this bin's reserves or fee growth. -/
def surplus (c : SaleIssuance.Terms n) (s : Launchpad.Sale) (e : Route n)
    (r : Liquidity.Request) := if e.vault = c.treasury then proceeds s r else 0

theorem liquidity {otherB otherQ : Nat} (cfg : Bound c e) (market : Liquidity.Market r)
    (pool : Liquidity.Backed b q l e.vault e.base e.quote otherB otherQ)
    (ok : activate c s e r b q l execAuth poolAuth saleAuth = some z) :
    let base := deposit b r.base z.terms.fb z.terms.minted
    let quote := deposit q r.quote z.terms.fq z.terms.minted
    Liquidity.Backed base quote z.ledger e.vault e.base e.quote
      (otherB + surplus c s e r) otherQ ∧
    r.bin = r.active ∧ 0 < z.terms.minted ∧
    base.current.shares = b.current.shares + z.terms.minted := by
  have h := legs ok
  have x := h.effects cfg
  have a := Liquidity.admission h.terms
  have funded : Liquidity.Backed b q z.funded e.vault e.base e.quote otherB otherQ :=
    ⟨pool.toConsistent,
      (x.baseIn.2.2 e.vault cfg.isolated.symm cfg.second.symm).trans pool.cashBase,
      (x.quoteIn.2.2 e.vault cfg.isolated.symm cfg.second.symm).trans pool.cashQuote⟩
  obtain ⟨posted, _, shares, _⟩ := Liquidity.added funded market cfg.second cfg.distinct h.terms h.added
  refine ⟨⟨posted.toConsistent, ?_, ?_⟩, ?_, a.positive, shares⟩
  · have deposited := posted.cashBase
    unfold surplus
    by_cases eq : e.vault = c.treasury
    · rw [ite_eq_left eq, eq, x.treasury.2.1, ← eq, deposited, Nat.add_right_comm]
    · rw [ite_eq_right eq, Nat.add_zero, x.treasury.2.2 _ cfg.isolated.symm eq, deposited]
  · by_cases eq : e.vault = c.treasury
    · rw [eq, x.quoteSame.2.1, Nat.add_zero, ← eq, posted.cashQuote]
    · rw [x.quoteSame.2.2 _ cfg.isolated.symm eq, posted.cashQuote]
  · have allow := h.permission
    unfold permit at allow
    split at allow
    · simp only [decide_eq_true_eq] at allow
      have above := a.baseSide
      have below := a.quoteSide
      omega
    · cases allow

end SoraSwap.SaleActivation
