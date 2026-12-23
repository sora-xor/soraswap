/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Clearing
import SoraSwap.Accounting

/-!
EpochAuction.settle_order for an existing bid (side 1) or ask (side 2).
Amounts in the book and receipt count indivisible ticks of the relevant
asset. Transfers and the returned quantity use Ledger's 10⁻²⁸ units. Assume
aligned positive deposits, stable asset precisions, representable rounding,
and correct retrieval of this order, owner and its current or archived epoch.
The prefix is the ordered list of slots encountered before the target on a
successful bounded lookup (same epoch, target found within 64 slots).
Assume atomic admitted ledger transfers. The clearing grid and storage invariants
are separate. The arithmetic proofs need only matched ≤ each side total.
-/
namespace SoraSwap.AuctionSettlement
open Ledger Accounting

structure Slot where
  bid : Bool
  amount : Nat
  limit : Nat
  status : Nat

structure Epoch where
  status : Nat
  tick : Nat
  matched : Nat
  bids : Nat
  asks : Nat
  baseScale : Option (Fin 29)
  quoteScale : Option (Fin 29)

structure Receipt where
  status : Nat
  baseOut : Nat
  quoteOut : Nat
  baseRefund : Nat
  quoteRefund : Nat

namespace Projection

def unit (scale : Option (Fin 29)) := 10 ^ (28 - (scale.getD 28).val)
def numerator (e : Epoch) := unit e.baseScale * max 1 e.tick
def denominator (e : Epoch) := unit e.quoteScale * 1000000

def lot (e : Epoch) :=
  let size := Pricing.up (denominator e) (numerator e)
  if size ≤ 1 then 0 else size

def whole (amount size : Nat) := if size = 0 then amount else amount / size * size

def capacity (e : Epoch) (o : Slot) :=
  let raw := if o.bid then o.amount * denominator e / numerator e else o.amount
  whole raw (lot e)

def crosses (e : Epoch) (o : Slot) :=
  if o.bid then decide (o.limit ≥ e.tick) else decide (o.limit ≤ e.tick)

def prior (e : Epoch) (bid : Bool) (slots : List Slot) :=
  (slots.map fun o =>
    if o.status ≠ 2 ∧ o.bid = bid ∧ crosses e o then capacity e o else 0).sum

def total (e : Epoch) (o : Slot) := if o.bid then e.bids else e.asks

def skipped (e : Epoch) (o : Slot) :=
  decide (e.tick = 0 ∨ e.matched = 0 ∨ crosses e o = false)

def portion (e : Epoch) (sideTotal cap : Nat) :=
  whole (cap * e.matched / sideTotal) (lot e)

def cost (e : Epoch) (base : Nat) := base * numerator e / denominator e

def fill (e : Epoch) (o : Slot) (pre : List Slot) : Nat × Nat :=
  if skipped e o then (0, 0) else
    let i := prior e o.bid pre
    let before := portion e (total e o) i
    let after := portion e (total e o) (i + capacity e o)
    (after - before, cost e after - cost e before)

def receipt (o : Slot) (f : Nat × Nat) : Receipt :=
  if o.bid then ⟨3, f.1, 0, 0, o.amount - f.2⟩
  else ⟨3, f.1, f.2, o.amount - f.1, 0⟩

def affordableCheck (e : Epoch) (o : Slot) (pre : List Slot) :=
  let f := fill e o pre
  decide ((skipped e o = true ∨ 0 < total e o) ∧ o.amount ≥ (if o.bid then f.2 else f.1))

def leg {n : Nat} (vault owner : Fin n) (asset : Asset) (amount : Nat) : List (Op n) :=
  if amount > 0 then [⟨asset, .transfer vault owner amount⟩] else []

def transfers {n : Nat} (e : Epoch) (o : Slot) (r : Receipt)
    (vault owner : Fin n) (base quote : Asset) :=
  if o.bid then
    leg vault owner base (r.baseOut * unit e.baseScale) ++
    leg vault owner quote (r.quoteRefund * unit e.quoteScale)
  else
    leg vault owner quote (r.quoteOut * unit e.quoteScale) ++
    leg vault owner base (r.baseRefund * unit e.baseScale)

def returned (e : Epoch) (o : Slot) (r : Receipt) :=
  if o.bid then r.baseOut * unit e.baseScale else r.quoteOut * unit e.quoteScale

def settle {n : Nat} (auth : Admit n) (s : State n) (e : Epoch) (o : Slot) (pre : List Slot)
    (caller owner vault : Fin n) (base quote : Asset) : Option (Receipt × State n) :=
  if e.status = 2 ∧ owner = caller ∧ o.status = 1 ∧ affordableCheck e o pre = true then
    let r := receipt o (fill e o pre)
    let ops := transfers e o r vault caller base quote
    if vault ≠ caller ∨ ops.isEmpty then (run auth s ops).map (fun t => (r,t))
    else none
  else none

end Projection

open Projection

private theorem prices (e : Epoch) : 0 < numerator e ∧ 0 < denominator e := by
  have pos (s : Option (Fin 29)) : 0 < unit s := Nat.pow_pos (by decide)
  exact ⟨Nat.mul_pos (pos _) (by omega), Nat.mul_pos (pos _) (by decide)⟩

private theorem positiveLot (e : Epoch) : 0 < Pricing.up (denominator e) (numerator e) := by
  have l := (Pricing.ceil_iff (denominator e) _ 0 (prices e).1)
  have d := (prices e).2
  rw [Nat.zero_mul] at l
  omega

/-- At tick zero only the full-refund path runs. At every executable tick
the numerator uses the actual tick, in millionths of a quote per base. -/
def market (e : Epoch) : Auction.Market :=
  ⟨Pricing.up (denominator e) (numerator e), numerator e, denominator e,
    positiveLot e, prices e⟩

theorem lot_exact (e : Epoch) (h : 0 < e.tick) :
    (market e).num = unit e.baseScale * e.tick ∧
    (market e).den = unit e.quoteScale * 1000000 ∧
    (market e).lot = Pricing.up (market e).den (market e).num := by
  exact ⟨by simp [market, numerator, Nat.max_eq_right h], rfl, rfl⟩

theorem whole_exact (e : Epoch) (amount : Nat) :
    whole amount (lot e) = amount / (market e).lot * (market e).lot := by
  have h := positiveLot e
  unfold lot
  dsimp only
  split
  · rename_i small
    have one : (market e).lot = 1 := by change Pricing.up _ _ = _; omega
    simp [whole, one]
  · simp [whole, market, Nat.ne_of_gt h]

/-- Settling any earlier active slot cannot change the allocation of
this order. Status 3 is counted, unlike cancelled status 2. -/
theorem stable_prefix (e : Epoch) (o z : Slot) (l r : List Slot) (active : z.status = 1) :
    fill e o (l ++ { z with status := 3 } :: r) = fill e o (l ++ z :: r) := by
  simp [fill, prior, active, crosses, capacity]

theorem skipped_refund (e : Epoch) (o : Slot) (pre : List Slot) (none : skipped e o = true) :
    let r := receipt o (fill e o pre)
    r.baseOut = 0 ∧ r.quoteOut = 0 ∧
    r.baseRefund = (if o.bid then 0 else o.amount) ∧
    r.quoteRefund = (if o.bid then o.amount else 0) := by
  cases side : o.bid <;> simp [receipt, fill, none, side]

def Bounded (e : Epoch) := e.matched ≤ e.bids ∧ e.matched ≤ e.asks

/-- The bound holds for the volume of every crossing book, regardless
of how the winning tick was chosen. -/
theorem volume_bound (e : Epoch) (b : Clearing.Book)
    (matchEq : e.matched = Clearing.volume b) (bids : e.bids = b.bids.sum)
    (asks : e.asks = b.asks.sum) : Bounded e := by
  rw [Bounded, matchEq, Clearing.volume, bids, asks]
  exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

theorem crossing (e : Epoch) (o : Slot) (pre : List Slot) (active : skipped e o = false) :
    let m := market e
    let i := prior e o.bid pre
    let x := Auction.baseAt m e.matched (total e o)
    let y := Auction.quoteAt m e.matched (total e o)
    let j := i + capacity e o
    fill e o pre = (x j - x i, y j - y i) := by
  simp only [fill, active, Bool.false_eq_true, ite_false, portion, whole_exact]
  rfl

private theorem indexed (f : Nat → Nat) (start cap : Nat) (l r : List Nat) :
    (Auction.fills f start (l ++ cap :: r))[l.length]? =
      some (f (start + l.sum + cap) - f (start + l.sum)) := by
  induction l generalizing start with
  | nil => simp [Auction.fills]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, Auction.fills,
      List.getElem?_cons_succ, ih, List.sum_cons, Nat.add_assoc]

/-- Give every slot a place in the immutable side book, inserting zero
for a cancelled, noncrossing or opposite-side slot. A crossing order at
the given index receives exactly the two increments on which the auction
telescoping proof operates. Later orders have no effect on this claim. -/
theorem slot_share (e : Epoch) (o : Slot) (pre : List Slot) (suffix : List Nat)
    (active : skipped e o = false) :
    let l := pre.map fun z =>
      if z.status ≠ 2 ∧ z.bid = o.bid ∧ crosses e z then capacity e z else 0
    let book := l ++ capacity e o :: suffix
    (Auction.fills (Auction.baseAt (market e) e.matched (total e o)) 0 book)[pre.length]? =
      some (fill e o pre).1 ∧
    (Auction.fills (Auction.quoteAt (market e) e.matched (total e o)) 0 book)[pre.length]? =
      some (fill e o pre).2 := by
  let l := pre.map fun z =>
    if z.status ≠ 2 ∧ z.bid = o.bid ∧ crosses e z then capacity e z else 0
  have atIndex (f : Nat → Nat) := indexed f 0 (capacity e o) l suffix
  simp only [l, List.length_map, Nat.zero_add] at atIndex
  simp only [crossing _ _ _ active, prior, atIndex, and_self]

theorem affordable (e : Epoch) (o : Slot) (pre : List Slot) (bound : Bounded e) :
    affordableCheck e o pre = true := by
  by_cases skip : skipped e o = true
  · simp [affordableCheck, fill, skip]
  have m : e.matched ≤ total e o := by
    unfold total
    split
    · exact bound.1
    · exact bound.2
  have pos : 0 < total e o := by
    simp [skipped] at skip
    omega
  have lots : (market e).lot ∣ capacity e o := by
    rw [capacity, whole_exact]
    exact Nat.dvd_mul_left _ _
  have cap : capacity e o ≤ (if o.bid then o.amount * denominator e / numerator e else o.amount) := by
    rw [capacity, whole_exact]
    exact Nat.div_mul_le_self _ _
  simp only [affordableCheck, decide_eq_true_eq, crossing e o pre (Bool.eq_false_iff.mpr skip)]
  refine ⟨.inr pos, ?_⟩
  split
  · rename_i side
    rw [ite_eq_left side] at cap
    exact (Auction.bid_refund (market e) _ _ _ _ _ pos m lots cap).1
  · rename_i side
    rw [ite_eq_right side] at cap
    have := Auction.order_bounds (market e) _ _ (prior e o.bid pre) _ pos m lots
    omega

/-- A nonzero fill debits a nonzero number of units on both sides.
This uses the contract's least payable lot, including its zero sentinel. -/
theorem no_free_fill (e : Epoch) (o : Slot) (pre : List Slot) :
    0 < (fill e o pre).1 ↔ 0 < (fill e o pre).2 := by
  cases skip : skipped e o with
  | true => simp [fill, skip]
  | false =>
    rw [crossing e o pre skip]
    have pos (x y : Nat) : 0 < x - y ↔ y < x := by omega
    simp only [pos]
    constructor
    · exact Clearing.lot_payment (market e) rfl _ _ _ _
    · intro h
      apply Nat.lt_of_not_ge
      intro bad
      exact Nat.not_le_of_lt h (Nat.div_le_div_right (Nat.mul_le_mul_right _ bad))

variable {n : Nat} {auth : Admit n} {s t : State n} {vault owner caller : Fin n}
  {base quote : Asset} {e : Epoch} {o : Slot} {pre : List Slot} {r : Receipt}

def Paid (s t : State n) (vault owner : Fin n) (asset : Asset) (amount : Nat) :=
  t.balance asset vault + amount = s.balance asset vault ∧
  t.balance asset owner = s.balance asset owner + amount ∧
  ∀ user, user ≠ vault → user ≠ owner → t.balance asset user = s.balance asset user

def Frame (s t : State n) (base quote : Asset) :=
  (∀ a, t.supply a = s.supply a) ∧
  ∀ a, a ≠ base → a ≠ quote → t.balance a = s.balance a

/-- A failure of either transfer leaves both the pre-settlement slot
and the ledger unchanged under atomic commit. This includes failures
in the refund after an admitted nonzero first payout. -/
def commit (auth : Admit n) (s : State n) (e : Epoch) (o : Slot) (pre : List Slot)
    (caller owner vault : Fin n) (base quote : Asset) : Slot × State n :=
  match settle auth s e o pre caller owner vault base quote with
  | none => (o,s)
  | some (r,t) => ({ o with status := r.status }, t)

theorem rejected (failure :
    e.status ≠ 2 ∨ owner ≠ caller ∨ o.status ≠ 1 ∨ affordableCheck e o pre = false ∨
      run auth s (transfers e o (receipt o (fill e o pre)) vault caller base quote) = none) :
    settle auth s e o pre caller owner vault base quote = none ∧
    commit auth s e o pre caller owner vault base quote = (o,s) := by
  have h : settle auth s e o pre caller owner vault base quote = none := by
    unfold settle
    split
    · rename_i gate
      have no := failure.resolve_left (not_not_intro gate.1)
      have no := no.resolve_left (not_not_intro gate.2.1)
      have no := no.resolve_left (not_not_intro gate.2.2.1)
      rw [gate.2.2.2] at no
      simp at no
      simp [no]
    · rfl
  exact ⟨h, by simp [commit, h]⟩

theorem legs {x y : Nat} (distinct : vault ≠ owner) (different : base ≠ quote)
    (ok : run auth s (leg vault owner base x ++ leg vault owner quote y) = some t) :
    Paid s t vault owner base x ∧ Paid s t vault owner quote y ∧ Frame s t base quote := by
  have eq := fun a i => (exact_batch a i ok).1
  have supply := fun a => (exact_batch a vault ok).2
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩
  · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simpa [leg, sumFor, Nat.pos_iff_ne_zero, hx, hy, different.symm, distinct, debit, credit] using eq base vault
  · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simpa [leg, sumFor, Nat.pos_iff_ne_zero, hx, hy, different.symm, distinct.symm, debit, credit] using eq base owner
  · intro i away other
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simpa [leg, sumFor, Nat.pos_iff_ne_zero, hx, hy, away, other, debit, credit] using eq base i
  · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simpa [leg, sumFor, Nat.pos_iff_ne_zero, hx, hy, different, distinct, debit, credit] using eq quote vault
  · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simpa [leg, sumFor, Nat.pos_iff_ne_zero, hx, hy, different, distinct.symm, debit, credit] using eq quote owner
  · intro i away other
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simpa [leg, sumFor, Nat.pos_iff_ne_zero, hx, hy, away, other, debit, credit] using eq quote i
  · intro a
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simpa [leg, sumFor, Nat.pos_iff_ne_zero, hx, hy, issued, destroyed] using supply a
  · intro a notBase notQuote
    funext i
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simpa [leg, sumFor, Nat.pos_iff_ne_zero, hx, hy, notBase.symm, notQuote.symm] using eq a i

/-- Even with a full fill and no refund, a positive deposit implies that
at least one leg of the settlement must transfer positive principal. -/
theorem payment_required (e : Epoch) (o : Slot) (pre : List Slot) (positive : 0 < o.amount)
    (vault owner : Fin n) (base quote : Asset) :
    (transfers e o (receipt o (fill e o pre)) vault owner base quote).isEmpty = false := by
  have paid := no_free_fill e o pre
  have pos (s : Option (Fin 29)) : 0 < unit s := Nat.pow_pos (by decide)
  cases bid : o.bid <;> simp [transfers, receipt, bid, leg, pos] <;> omega

def Effects (s t : State n) (vault owner : Fin n) (base quote : Asset)
    (e : Epoch) (o : Slot) (pre : List Slot) (r : Receipt) : Prop :=
  let f := fill e o pre
  let baseUnit := unit e.baseScale
  let quoteUnit := unit e.quoteScale
  Frame s t base quote ∧ r.baseOut = f.1 ∧
  if o.bid then
    r.quoteOut = 0 ∧ r.baseRefund = 0 ∧ r.quoteRefund + f.2 = o.amount ∧
    returned e o r = f.1 * baseUnit ∧
    Paid s t vault owner base (f.1 * baseUnit) ∧
    Paid s t vault owner quote (r.quoteRefund * quoteUnit)
  else
    r.quoteOut = f.2 ∧ r.quoteRefund = 0 ∧ r.baseRefund + f.1 = o.amount ∧
    returned e o r = f.2 * quoteUnit ∧
    Paid s t vault owner quote (f.2 * quoteUnit) ∧
    Paid s t vault owner base (r.baseRefund * baseUnit)

/-- Concrete transfers for every admitted result, even without a premise
about the quality of the chosen clearing tick. Deposits, refunds and sales
are quantities in the input asset. On an ask baseOut records the amount
sold, whereas the first actual transfer and the return value are quote. -/
theorem settlement (positive : 0 < o.amount) (different : base ≠ quote)
    (ok : settle auth s e o pre caller owner vault base quote = some (r,t)) :
    e.status = 2 ∧ owner = caller ∧ vault ≠ owner ∧ o.status = 1 ∧ r.status = 3 ∧
    Effects s t vault owner base quote e o pre r ∧
    (∀ auth' e' pre' caller',
      settle auth' t e' {o with status := r.status} pre' caller' owner vault base quote = none) := by
  unfold settle at ok
  split at ok
  · rename_i checks
    obtain ⟨closed,rfl,active,guard⟩ := checks
    have leg := payment_required e o pre positive vault owner base quote
    simp only [leg, Bool.false_eq_true, or_false] at ok
    split at ok
    case isFalse => contradiction
    rename_i distinct
    obtain ⟨_,ran,pair⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    have done : (receipt o (fill e o pre)).status = 3 := by simp [receipt]; split <;> rfl
    refine ⟨closed,rfl,distinct,active,done,?_,?_⟩
    · have budget := (of_decide_eq_true guard).2
      cases bid : o.bid with
      | true =>
        simp only [bid, ite_true] at budget
        rw [transfers, ite_eq_left bid] at ran
        obtain ⟨payout,refund,frame⟩ := legs distinct different ran
        simp only [Effects, returned, receipt, bid, ite_true, Nat.sub_add_cancel budget]
        exact ⟨frame,trivial,trivial,trivial,trivial,trivial,
          by simpa [receipt, bid] using payout, by simpa [receipt, bid] using refund⟩
      | false =>
        simp only [bid, Bool.false_eq_true, ite_false] at budget
        simp only [transfers, bid, Bool.false_eq_true, ite_false] at ran
        obtain ⟨payout,refund,frame⟩ := legs distinct different.symm ran
        have reverse : Frame _ _ base quote := ⟨frame.1, fun a b q => frame.2 a q b⟩
        simp only [Effects, returned, receipt, bid, Bool.false_eq_true, ite_false, Nat.sub_add_cancel budget]
        exact ⟨reverse,trivial,trivial,trivial,trivial,trivial,
          by simpa [receipt, bid] using payout, by simpa [receipt, bid] using refund⟩
    · simp [settle, done]
  · contradiction

end SoraSwap.AuctionSettlement
