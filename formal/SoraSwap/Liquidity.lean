/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BinLedger
import SoraSwap.AuctionSettlement

/-!
DLMM liquidity in two assets. All quantities, including shares and price,
are in 10⁻²⁸ units. The two sides represent the same bin, owner and position
under projection to one asset. Assume correct lookup and index updates, a
stable price and precision, representable arithmetic and an atomic ledger.
-/
namespace SoraSwap.Liquidity
open BinFees BinLedger Pricing

structure Request where
  base : Nat
  quote : Nat
  baseTick : Nat
  quoteTick : Nat
  price : Nat
  pips : Nat
  cap : Nat
  minimum : Nat
  bin : Int
  active : Int

structure Terms where
  minted : Nat
  fb : Nat
  fq : Nat

structure Side where
  reserve : Nat
  pot : Nat
  growth : Nat
  total : Nat
  left : Book
  current : Position
  right : Book

def Side.bin (b : Side) : BinLedger.Bin :=
  ⟨b.reserve, b.pot, b.growth, b.total, b.left ++ b.current :: b.right⟩

namespace Projection

def terms (r : Request) (rb rq shares : Nat) : Terms :=
  let contribution := value r.base r.quote r.price
  if shares > 0 then
    let before := value rb rq r.price
    let initial := shares * contribution / before
    let cb := down ((rb + r.base) * initial) (shares + initial) r.baseTick
    let cq := down ((rq + r.quote) * initial) (shares + initial) r.quoteTick
    let fq := if cb > r.base then composition r.quote cq r.pips r.quoteTick else 0
    let fb := if cb > r.base then 0 else
      if cq > r.quote then composition r.base cb r.pips r.baseTick else 0
    let minted := if fb > 0 ∨ fq > 0 then
      shares * value (r.base - fb) (r.quote - fq) r.price / before else initial
    ⟨minted, fb, fq⟩
  else ⟨contribution / scale, 0, 0⟩

def accept (r : Request) (rb rq shares : Nat) : Option Terms :=
  let t := terms r rb rq shares
  if (r.base = 0 ∨ r.bin ≥ r.active) ∧ (r.quote = 0 ∨ r.bin ≤ r.active) ∧
      down r.base 1 r.baseTick = r.base ∧ down r.quote 1 r.quoteTick = r.quote ∧
      (shares = 0 ∨ value rb rq r.price > 0) ∧ t.minted > 0 ∧
      (r.cap = 0 ∨ (rb + (r.base - t.fb) ≤ r.cap ∧ rq + (r.quote - t.fq) ≤ r.cap)) ∧
      t.minted ≥ r.minimum then some t else none

def deposit (b : Side) (amount fee minted : Nat) : Side :=
  let growth := b.growth + fee * scale / b.total
  { b with
    reserve := b.reserve + (amount - fee), pot := b.pot + fee, growth := growth,
    total := Updates.issue b.total minted,
    current := replace growth b.current (Updates.increase b.current.shares minted) 0 }

def remove (b : Side) (shares tick : Nat) : Side × Nat :=
  let paid := down (b.reserve * shares) b.total tick
  let dust := if shares = b.total then b.reserve - paid else 0
  ({ b with
     reserve := if shares = b.total then 0 else b.reserve - paid,
     pot := b.pot + dust, total := Updates.retire b.total shares,
     current := replace b.growth b.current (Updates.decrease b.current.shares shares) dust }, paid)

def claim (b : Side) (tick : Nat) : Side × Nat :=
  let paid := payout b.growth tick b.current
  ({ b with pot := b.pot - paid, current := collect b.growth tick b.current }, paid)

def pair {n : Nat} (src dst : Fin n) (base quote : Ledger.Asset) (x y : Nat) :=
  AuctionSettlement.Projection.leg src dst base x ++ AuctionSettlement.Projection.leg src dst quote y

def route {n : Nat} (launch reserved : Bool) (caller executor : Fin n)
    (initial : Int) (r : Request) : Bool :=
  if launch then decide (caller = executor ∧ reserved ∧ r.bin = initial ∧
    r.base > 0 ∧ r.quote > 0 ∧ r.minimum = 0)
  else !reserved

/-- A position holds no shares or at least 10¹⁶ share ticks. -/
def sized (shares : Nat) : Bool := decide (shares = 0 ∨ shares ≥ 10^16)

def withdraw (b q : Side) (shares tb tq : Nat) : Option ((Side × Nat) × (Side × Nat)) :=
  let x := remove b shares tb
  let y := remove q shares tq
  if shares > 0 ∧ shares ≤ b.current.shares ∧ shares ≤ b.total ∧ (x.2 > 0 ∨ y.2 > 0) ∧
      sized (b.current.shares - shares)
    then some (x,y) else none

def collectPair (b q : Side) (tb tq : Nat) : (Side × Nat) × (Side × Nat) :=
  let x := claim b tb
  let y := claim q tq
  if x.2 = 0 ∧ y.2 = 0 then ((b,0),(q,0)) else (x,y)

end Projection

open Projection
variable {r : Request} {rb rq shares : Nat} {t : Terms}

structure Market (r : Request) : Prop where
  positive : 0 < r.price
  tb : 0 < r.baseTick
  tq : 0 < r.quoteTick
  fee : r.pips < 1000000

structure Admitted (r : Request) (rb rq shares : Nat) (t : Terms) : Prop where
  exactTerms : t = terms r rb rq shares
  baseSide : r.base = 0 ∨ r.bin ≥ r.active
  quoteSide : r.quote = 0 ∨ r.bin ≤ r.active
  alignedBase : r.baseTick ∣ r.base
  alignedQuote : r.quoteTick ∣ r.quote
  priced : shares = 0 ∨ value rb rq r.price > 0
  positive : 0 < t.minted
  capacity : r.cap = 0 ∨ (rb + (r.base - t.fb) ≤ r.cap ∧ rq + (r.quote - t.fq) ≤ r.cap)
  minimum : r.minimum ≤ t.minted

theorem admission (ok : accept r rb rq shares = some t) : Admitted r rb rq shares t := by
  unfold accept at ok
  dsimp only at ok
  split at ok
  · rename_i guard
    obtain ⟨base, quote, hb, hq, price, pos, cap, out⟩ := guard
    cases ok
    refine ⟨rfl, base, quote, ?_, ?_, price, pos, cap, out⟩
    · rw [← hb]
      exact Nat.dvd_mul_left _ _
    · rw [← hq]
      exact Nat.dvd_mul_left _ _
  · contradiction

/-- The deposit cannot charge both sides, or charge an initial LP.
    The effective mint is exactly the floor on the after-fee contribution. -/
theorem charges (m : Market r) (h : Admitted r rb rq shares t) :
    t.fb ≤ r.base ∧ t.fq ≤ r.quote ∧ r.baseTick ∣ t.fb ∧ r.quoteTick ∣ t.fq ∧
    (t.fb = 0 ∨ t.fq = 0) ∧
    (shares = 0 → t.fb = 0 ∧ t.fq = 0 ∧ t.minted = value r.base r.quote r.price / scale) ∧
    (0 < shares → t.minted =
      shares * value (r.base - t.fb) (r.quote - t.fq) r.price / value rb rq r.price) := by
  have base := fun c => composition_exact r.base c r.pips r.baseTick m.fee m.tb h.alignedBase
  have quote := fun c => composition_exact r.quote c r.pips r.quoteTick m.fee m.tq h.alignedQuote
  rw [h.exactTerms]
  unfold terms
  split
  · rename_i live
    dsimp only
    generalize down ((rb + r.base) * _) _ _ = cb
    generalize down ((rq + r.quote) * _) _ _ = cq
    obtain ⟨bl, bd, _⟩ := base cb
    obtain ⟨ql, qd, _⟩ := quote cq
    have nz := Nat.ne_of_gt live
    by_cases high : cb > r.base
    · by_cases zero : composition r.quote cq r.pips r.quoteTick = 0
      · simp [high, zero, nz]
      · simp [high, nz, ql, qd, Nat.pos_of_ne_zero zero]
    · by_cases other : cq > r.quote
      · by_cases zero : composition r.base cb r.pips r.baseTick = 0
        · simp [high, other, zero, nz]
        · simp [high, other, nz, bl, bd, Nat.pos_of_ne_zero zero]
      · simp [high, other, nz]
  · rename_i first
    simp [first]

/-- The combined reserve value backs every old and new share at the
    old exchange rate. At most a strict fraction of a share is rounded
    away. The bound also covers the initial mint at the unit rate. -/
theorem issue_price (m : Market r) (h : Admitted r rb rq shares t) :
    let net := value (r.base - t.fb) (r.quote - t.fq) r.price
    let before := value rb rq r.price
    let after := value (rb + (r.base - t.fb)) (rq + (r.quote - t.fq)) r.price
    net + value t.fb t.fq r.price = value r.base r.quote r.price ∧
    if shares = 0 then t.minted * scale ≤ net ∧ net < (t.minted + 1) * scale
    else before * (shares + t.minted) ≤ after * shares ∧
      after * shares < before * (shares + t.minted + 1) ∧
      t.minted ≤ shares * value r.base r.quote r.price / before := by
  obtain ⟨bl, ql, _, _, _, first, next⟩ := charges m h
  dsimp only
  split
  · rename_i empty
    obtain ⟨b, q, mint⟩ := first empty
    have rate : 0 < scale := by rw [scale_value]; decide
    have bound := floor_spec (value r.base r.quote r.price) scale 1 rate (by decide)
    simpa [b, q, mint, down, value] using And.intro bound.1 bound.2.1
  · rename_i live
    rw [next (Nat.pos_of_ne_zero live)]
    exact proportional_mint rb rq r.base r.quote t.fb t.fq r.price shares
      (h.priced.resolve_left live) bl ql

variable {b q : Side} {amount fee minted tick : Nat}

/-- Composition fee growth uses the old share supply even on a top-up.
    The preliminary entitlement uses the enlarged supply. Empty bins pay no fee. -/
theorem deposited (safe : Valid b.bin) (enough : fee ≤ amount)
    (initial : b.total = 0 → fee = 0) (positive : 0 < minted) :
    let c := deposit b amount fee minted
    Valid c.bin ∧ held c.bin = held b.bin + amount ∧
    c.total = b.total + minted ∧ c.current.shares = b.current.shares + minted ∧
    c.current.debt = b.growth + fee * scale / b.total ∧
    c.current.credit = (BinFees.settle c.current.debt b.current).credit := by
  let g := b.growth + fee * scale / b.total
  let mid : BinLedger.Bin :=
    ⟨b.reserve, b.pot + fee, g, b.total, b.left ++ b.current :: b.right⟩
  have valid : Valid mid := by
    by_cases live : 0 < b.total
    · exact (edit safe (.fee b.bin fee live)).1
    · have zero := initial (by omega)
      simpa [mid, g, zero, Side.bin] using safe
  have add := edit valid (.add _ _ _ _ b.left b.current b.right (amount - fee) minted positive)
  refine ⟨add.1, ?_, rfl, rfl, rfl, rfl⟩
  simp only [held, Side.bin, deposit]
  omega

/-- Final redemption moves the full remainder to the same LP's fee
    credit. Nothing is left in reserves for the next bin incarnation. -/
theorem removed (safe : Valid b.bin) (pos : 0 < shares) (own : shares ≤ b.current.shares)
    (unit : 0 < tick) :
    let (c, paid) := remove b shares tick
    Valid c.bin ∧ held c.bin + paid = held b.bin ∧
    c.total + shares = b.total ∧ c.current.shares + shares = b.current.shares ∧
    tick ∣ paid ∧ paid ≤ b.reserve ∧
    paid * b.total ≤ b.reserve * shares ∧ b.reserve * shares < (paid + tick) * b.total ∧
    (shares = b.total → c.reserve = 0 ∧ b.reserve - paid < tick ∧
      c.current.credit + paid = (BinFees.settle b.growth b.current).credit + b.reserve) := by
  have issued := safe.issued
  simp [Side.bin, supply] at issued
  have live : 0 < b.total := by omega
  have bound : shares ≤ b.total := by omega
  have red := edit safe (.remove _ _ _ _ b.left b.current b.right shares tick pos own unit)
  obtain ⟨le, aligned, last⟩ := withdrawal b.reserve shares b.total tick live bound unit
  obtain ⟨lo, hi, _⟩ := floor_spec (b.reserve * shares) b.total tick live unit
  refine ⟨red.1, red.2, Nat.sub_add_cancel bound, Nat.sub_add_cancel own, aligned, le, lo, hi, ?_⟩
  intro all
  have dust := last all
  simp only [ite_eq_left all, replace, true_and]
  omega

theorem claimed (safe : Valid b.bin) (unit : 0 < tick) :
    let (c, paid) := claim b tick
    Valid c.bin ∧ held c.bin + paid = held b.bin ∧ tick ∣ paid ∧
    c.current.credit + paid = (BinFees.settle b.growth b.current).credit ∧
    c.current.credit < tick ∧ (claim c tick).2 = 0 := by
  have withdraw := edit safe (.claim _ _ _ _ b.left b.current b.right tick unit)
  obtain ⟨le, aligned, rest, once⟩ := payable b.growth tick b.current unit
  exact ⟨withdraw.1, withdraw.2, aligned, Nat.sub_add_cancel le, rest, once⟩

structure Consistent (b q : Side) : Prop where
  baseValid : Valid b.bin
  quoteValid : Valid q.bin
  sharesEqual : b.total = q.total
  position : b.current.shares = q.current.shares

/-- The two books and the ledger keep separate balances for each asset.
    The other bins' balances can include any untouched vault surplus. -/
structure Backed {n : Nat} (b q : Side) (s : Ledger.State n) (v : Fin n)
    (base quote : Ledger.Asset) (otherB otherQ : Nat) : Prop extends Consistent b q where
  cashBase : s.balance base v = otherB + held b.bin
  cashQuote : s.balance quote v = otherQ + held q.bin

variable {n : Nat} {s u : Ledger.State n} {auth : Ledger.Admit n} {vault owner caller : Fin n}
  {base quote : Ledger.Asset} {otherB otherQ : Nat}

/-- All three routes reconcile both balances on a successful deposit.
    Fee growth is credited before the position's shares increase. -/
theorem added (safe : Backed b q s vault base quote otherB otherQ) (m : Market r)
    (separate : owner ≠ vault) (different : base ≠ quote)
    (ok : accept r b.reserve q.reserve b.total = some t)
    (ran : Ledger.run auth s (pair owner vault base quote r.base r.quote) = some u) :
    let a := deposit b r.base t.fb t.minted
    let d := deposit q r.quote t.fq t.minted
    Backed a d u vault base quote otherB otherQ ∧
    t.minted ≥ r.minimum ∧ a.current.shares = b.current.shares + t.minted ∧
    AuctionSettlement.Paid s u owner vault base r.base ∧
    AuctionSettlement.Paid s u owner vault quote r.quote ∧ AuctionSettlement.Frame s u base quote := by
  have h := admission ok
  obtain ⟨bl, ql, _, _, _, first, _⟩ := charges m h
  obtain ⟨bc, qc, frame⟩ := AuctionSettlement.legs separate different ran
  obtain ⟨validB, hb, tb, sb, _⟩ := deposited safe.baseValid bl (fun z => (first z).1) h.positive
  obtain ⟨validQ, hq, tq, sq, _⟩ := deposited safe.quoteValid ql
    (fun z => (first (safe.sharesEqual.trans z)).2.1) h.positive
  refine ⟨⟨⟨validB, validQ, ?_, ?_⟩, ?_, ?_⟩, h.minimum, sb, bc, qc, frame⟩
  · rw [tb, tq, safe.sharesEqual]
  · rw [sb, sq, safe.position]
  · rw [bc.2.1, safe.cashBase, hb, Nat.add_assoc]
  · rw [qc.2.1, safe.cashQuote, hq, Nat.add_assoc]

variable {x y : Side × Nat} {tb tq : Nat}

def PaidOut (b q : Side) (x y : Side × Nat) (s u : Ledger.State n)
    (vault owner : Fin n) (base quote : Ledger.Asset) (otherB otherQ : Nat) : Prop :=
  Backed x.1 y.1 u vault base quote otherB otherQ ∧
  held x.1.bin + x.2 = held b.bin ∧ held y.1.bin + y.2 = held q.bin ∧
  AuctionSettlement.Paid s u vault owner base x.2 ∧
  AuctionSettlement.Paid s u vault owner quote y.2 ∧ AuctionSettlement.Frame s u base quote

private theorem outgoing (safe : Backed b q s vault base quote otherB otherQ)
    (separate : vault ≠ owner) (different : base ≠ quote)
    (valid : Consistent x.1 y.1)
    (hb : held x.1.bin + x.2 = held b.bin) (hq : held y.1.bin + y.2 = held q.bin)
    (ran : Ledger.run auth s (pair vault owner base quote x.2 y.2) = some u) :
    PaidOut b q x y s u vault owner base quote otherB otherQ := by
  obtain ⟨bc, qc, frame⟩ := AuctionSettlement.legs separate different ran
  refine ⟨⟨valid, ?_, ?_⟩, hb, hq, bc, qc, frame⟩
  · apply Nat.add_right_cancel (m := x.2)
    rw [bc.1, safe.cashBase, Nat.add_assoc, hb]
  · apply Nat.add_right_cancel (m := y.2)
    rw [qc.1, safe.cashQuote, Nat.add_assoc, hq]

theorem withdrawn (safe : Backed b q s vault base quote otherB otherQ)
    (separate : vault ≠ owner) (different : base ≠ quote) (ub : 0 < tb) (uq : 0 < tq)
    (ok : withdraw b q shares tb tq = some (x,y))
    (ran : Ledger.run auth s (pair vault owner base quote x.2 y.2) = some u) :
    PaidOut b q x y s u vault owner base quote otherB otherQ ∧
    0 < x.2 + y.2 ∧ tb ∣ x.2 ∧ tq ∣ y.2 ∧
    x.1.total + shares = b.total ∧ x.1.current.shares + shares = b.current.shares ∧
    (shares = b.total → x.1.reserve = 0 ∧ y.1.reserve = 0 ∧
      x.1.current.credit + x.2 = (BinFees.settle b.growth b.current).credit + b.reserve ∧
      y.1.current.credit + y.2 = (BinFees.settle q.growth q.current).credit + q.reserve) := by
  unfold withdraw at ok
  dsimp only at ok
  split at ok
  · rename_i guards
    obtain ⟨pos, own, _, nonzero, _⟩ := guards
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    obtain ⟨vb, hb, sb, pb, ab, _, _, _, lastB⟩ := removed safe.baseValid pos own ub
    obtain ⟨vq, hq, sq, pq, aq, _, _, _, lastQ⟩ :=
      removed safe.quoteValid pos (safe.position ▸ own) uq
    refine ⟨outgoing safe separate different ⟨vb, vq, ?_, ?_⟩ hb hq ran,
      ?_, ab, aq, sb, pb, ?_⟩
    · exact Nat.add_right_cancel (sb.trans (safe.sharesEqual.trans sq.symm))
    · exact Nat.add_right_cancel (pb.trans (safe.position.trans pq.symm))
    · omega
    · intro all
      have lb := lastB all
      have lq := lastQ (all.trans safe.sharesEqual)
      exact ⟨lb.1, lq.1, lb.2.2, lq.2.2⟩
  · contradiction

/-- Collecting twice with unchanged growth cannot pay again. If neither
    leg is payable the contract leaves even the old checkpoints intact. -/
theorem collected (safe : Backed b q s vault base quote otherB otherQ)
    (separate : vault ≠ owner) (different : base ≠ quote) (ub : 0 < tb) (uq : 0 < tq)
    (ok : collectPair b q tb tq = (x,y))
    (ran : Ledger.run auth s (pair vault owner base quote x.2 y.2) = some u) :
    PaidOut b q x y s u vault owner base quote otherB otherQ ∧ tb ∣ x.2 ∧ tq ∣ y.2 ∧
    collectPair x.1 y.1 tb tq = ((x.1,0),(y.1,0)) ∧
    (x.2 = 0 → y.2 = 0 → x.1 = b ∧ y.1 = q) := by
  unfold collectPair at ok
  dsimp only at ok
  split at ok
  · rename_i idle
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ok
    refine ⟨outgoing safe separate different safe.toConsistent rfl rfl ran,
      Nat.dvd_zero _, Nat.dvd_zero _, ?_, by simp⟩
    exact ite_eq_left idle
  · rename_i paid
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ok
    obtain ⟨vb, hb, ab, _, _, onceB⟩ := claimed safe.baseValid ub
    obtain ⟨vq, hq, aq, _, _, onceQ⟩ := claimed safe.quoteValid uq
    refine ⟨outgoing safe separate different ⟨vb, vq, safe.sharesEqual, safe.position⟩ hb hq ran,
      ab, aq, ?_, ?_⟩
    · exact ite_eq_left ⟨onceB, onceQ⟩
    · exact fun l r => False.elim (paid ⟨l, r⟩)

/-- A launchpad deposit is always made by the bound executor in the
    reserved position. The ordinary routes cannot use this position. -/
theorem routing {launch reserved : Bool} {initial : Int} {executor : Fin n}
    (ok : route launch reserved caller executor initial r = true) :
    launch = reserved ∧ (launch = true → caller = executor ∧ r.bin = initial ∧
      0 < r.base ∧ 0 < r.quote ∧ r.minimum = 0) := by
  cases launch <;> cases reserved <;> simp [route] at ok ⊢ <;> exact ok

end SoraSwap.Liquidity
