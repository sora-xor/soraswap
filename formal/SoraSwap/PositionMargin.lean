/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Liquidation

/-!
PerpsEngine position changes and collateral. Whole-unit amounts, positive
mark and leverage, a fixed market snapshot and representable signed arithmetic.
Assume admission by the role, risk, oracle and open-interest checks, correct
record lookup and a fresh key on opening. All ledger effects commit atomically.
-/
namespace SoraSwap.PositionMargin

open Reserves PerpsFunding PerpsFunding.Projection
open Liquidation.Projection (maintenance)

structure Adjustment where
  pool : Pool
  margin : Nat
  profit : Nat
  deposit : Nat
  withdrawal : Nat

namespace Projection

def initial (size : Int) (mark leverage : Nat) :=
  let notional := (size.natAbs * mark + 10000 - 1) / 10000
  (notional * 10000 + leverage - 1) / leverage

def fund (s : Pool) (q : Nat) := { s with cash := s.cash + q }

def take (s : Pool) (owed q : Nat) : Option Pool :=
  if q > 0 ∧ q ≤ surplus s - owed then some { s with cash := s.cash - q } else none

def lock (s : Pool) (q : Nat) := { fund s q with reserved := s.reserved + q }

def start (s : Pool) (size : Int) (margin mark leverage : Nat) (index : Int) :
    Option (Pool × Position) :=
  if size ≠ 0 ∧ margin > 0 ∧ leverage > 0 ∧ margin ≥ initial size mark leverage then
    some (lock s margin, ⟨size, mark, index, margin, 0⟩)
  else none

def topUp (s : Pool) (p : Position) (index : Int) (q : Nat) :=
  settle (lock s q) (p.margin + q) (pending p index)

def change (p : Position) (size : Int) : Int := (size.natAbs : Int) - p.size.natAbs

def realized (p : Position) (size : Int) (mark : Nat) :=
  if change p size < 0 then gain ((p.size - size) * ((mark : Int) - p.entry)) else 0

def entryPrice (p : Position) (size : Int) (mark : Nat) : Nat :=
  if change p size > 0 then
    let weighted := p.size.natAbs * p.entry.toNat + (change p size).toNat * mark
    let price := weighted / size.natAbs
    if size > 0 ∧ price * size.natAbs < weighted then price + 1 else price
  else p.entry.toNat

def adjust (x : Accrual) (profit delta : Int) : Adjustment :=
  let loss := (-profit).toNat
  let paid := min profit.toNat (surplus x.pool)
  let incoming := delta.toNat
  let withdrawn := (-delta).toNat
  let cash := x.pool.cash - paid + incoming - withdrawn
  let reserved := x.pool.reserved - loss + incoming - withdrawn
  ⟨{ x.pool with cash, reserved }, ((x.margin : Int) - loss + delta).toNat,
    paid, incoming, withdrawn⟩

def safeMargin (x : Accrual) (size : Int) (entry mark bps margin : Nat) : Bool :=
  decide ((margin : Int) + x.pending + gain (size * ((mark : Int) - entry)) ≥
    (maintenance size mark bps : Int))

def modify (s : Pool) (p : Position) (index : Int) (mark leverage bps : Nat)
    (sizeDelta delta : Int) : Option Adjustment :=
  let size := p.size + sizeDelta
  let f := pending p index
  let x := settle s p.margin f
  let profit := realized p size mark
  let a := adjust x profit delta
  if (p.margin : Int) + f ≥ 0 ∧ p.size * size > 0 ∧ (-profit).toNat ≤ x.margin ∧
     (x.margin : Int) - (-profit).toNat + delta > 0 ∧
     ((change p size ≤ 0 ∧ delta ≥ 0) ∨
       (leverage > 0 ∧ a.margin ≥ initial size mark leverage)) ∧
     safeMargin x size (entryPrice p size mark) mark bps a.margin then some a else none

def remove (s : Pool) (p : Position) (index : Int) (mark leverage bps q : Nat) :
    Option Adjustment :=
  let f := pending p index
  let x := settle s p.margin f
  if q > 0 ∧ (p.margin : Int) + f ≥ 0 ∧ q ≤ x.margin ∧ leverage > 0 ∧
      x.margin - q ≥ initial p.size mark leverage ∧
      safeMargin x p.size p.entry.toNat mark bps (x.margin - q) then
    some (adjust x 0 (-(q : Int)))
  else none

def payments {n : Nat} (asset : Ledger.Asset) (vault owner : Fin n) (a : Adjustment) :=
  send asset vault owner a.profit ++ send asset owner vault a.deposit ++
    send asset vault owner a.withdrawal

end Projection

open Projection

variable {s : Pool} {p : Position} {x : Accrual} {a : Adjustment}
  {index delta sizeDelta size : Int} {mark leverage bps q : Nat}

theorem leverage_rounds_up (size : Int) (mark cap : Nat) (pos : 0 < leverage) :
    initial size mark leverage ≤ cap ↔ ∃ notional,
      size.natAbs * mark ≤ notional * 10000 ∧ notional * 10000 ≤ cap * leverage := by
  change Pricing.up (Pricing.up (size.natAbs * mark) 10000 * 10000) leverage ≤ cap ↔ _
  rw [Pricing.ceil_iff _ _ _ pos]
  have first := fun k => Pricing.ceil_iff (size.natAbs * mark) 10000 k (by decide)
  constructor
  · exact fun fit => ⟨_, (first _).mp (Nat.le_refl _), fit⟩
  · rintro ⟨v, lo, hi⟩
    exact Nat.le_trans (Nat.mul_le_mul_right _ ((first v).mpr lo)) hi

theorem funded (safe : Backed s) (q : Nat) :
    Backed (fund s q) ∧ surplus (fund s q) = surplus s + q ∧
    Backed (lock s q) ∧ surplus (lock s q) = surplus s := by
  simp only [Backed, fund, lock, surplus] at *
  omega

theorem owner_limit {owed : Nat} {u : Pool} (safe : Backed s) (ok : take s owed q = some u) :
    0 < q ∧ Backed u ∧ owed ≤ surplus u ∧ u.cash + q = s.cash ∧
    u.reserved = s.reserved ∧ u.earmarked = s.earmarked ∧ u.selected = s.selected := by
  unfold take at ok
  split at ok
  · rename_i guard
    cases ok
    obtain ⟨valid, remaining, eq⟩ := owner_withdrawal safe owed guard.1 guard.2
    exact ⟨guard.1, valid, remaining, eq, rfl, rfl, rfl⟩
  · contradiction

theorem opening {u : Pool} {margin : Nat} (safe : Backed s)
    (ok : start s size margin mark leverage index = some (u,p)) :
    Backed u ∧ u.cash = s.cash + margin ∧ u.reserved = s.reserved + margin ∧
    surplus u = surplus s ∧ p.margin = margin ∧ initial size mark leverage ≤ p.margin ∧
    pending p index = 0 ∧ pnl p mark = 0 := by
  unfold start at ok
  split at ok
  · rename_i guards
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    have locked := (funded safe margin).2.2
    exact ⟨locked.1, rfl, rfl, locked.2, rfl, guards.2.2.2,
      by simp [pending, gain], by simp [pnl, gain]⟩
  · contradiction

theorem topped (safe : Backed s) (locked : p.margin ≤ s.reserved) (index : Int) (q : Nat) :
    let y := topUp s p index q
    Backed y.pool ∧ y.margin ≤ y.pool.reserved ∧ y.pool.cash = s.cash + q ∧
    y.pool.reserved - y.margin = s.reserved - p.margin ∧
    y.pool.earmarked - y.pool.selected = s.earmarked - s.selected ∧
    (y.margin : Int) + y.pending = (p.margin : Int) + q + pending p index := by
  obtain ⟨valid, own, cash, other, pot, same, _⟩ :=
    settle_exact (funded safe q).2.2.1 (Nat.add_le_add_right locked q) (pending p index)
  refine ⟨valid, own, cash, ?_, pot, ?_⟩
  · unfold topUp
    rw [other]
    simp only [lock]
    omega
  · simpa [topUp] using same

/-- Weighted entry rounds against the position, by strictly less than
    one price unit. This covers long and short extensions independently. -/
theorem extension_price (grow : change p size > 0) :
    let w := p.size.natAbs * p.entry.toNat + (change p size).toNat * mark
    let total := entryPrice p size mark * size.natAbs
    if size > 0 then w ≤ total ∧ total < w + size.natAbs
    else total ≤ w ∧ w < total + size.natAbs := by
  have live : 0 < size.natAbs := by unfold change at grow; omega
  unfold entryPrice
  simp only [grow, ↓reduceIte]
  generalize p.size.natAbs * p.entry.toNat + (change p size).toNat * mark = w
  have rate := Pricing.floor_spec w size.natAbs 1 live (by decide)
  simp only [Pricing.down, Nat.one_mul, Nat.mul_one, Nat.add_mul] at rate
  by_cases long : size > 0
  · by_cases rest : w / size.natAbs * size.natAbs < w
    · simp [long, rest, Nat.add_mul]
      omega
    · simp [long, rest]
      omega
  · simp [long]
    omega

/-- Extending without changing direction cannot create a positive PnL
    increment at the same mark. Rounding can reduce the previous PnL. -/
theorem extension_gain (grow : change p size > 0) (priced : 0 ≤ p.entry)
    (side : (0 < p.size ∧ 0 < size) ∨ (p.size < 0 ∧ size < 0)) (mark : Nat) :
    gain (size * ((mark : Int) - entryPrice p size mark)) ≤ pnl p mark := by
  have rate := extension_price (mark := mark) grow
  have diff : ((change p size).toNat : Int) = (size.natAbs : Int) - p.size.natAbs := by
    unfold change at *
    omega
  have prior : (p.entry.toNat : Int) = p.entry := by omega
  have bound : size * ((mark : Int) - entryPrice p size mark) ≤
      p.size * ((mark : Int) - p.entry) := by
    rcases side with ⟨old, next⟩ | ⟨old, next⟩
    · simp only [next, ↓reduceIte] at rate
      have exactRate := Int.ofNat_le.mpr rate.1
      have a : (size.natAbs : Int) = size := by omega
      have b : (p.size.natAbs : Int) = p.size := by omega
      simp only [Int.natCast_add, Int.natCast_mul, diff, prior, a, b, Int.sub_mul,
        Int.mul_comm (entryPrice p size mark : Int)] at exactRate
      simp only [Int.mul_sub]
      omega
    · have short : ¬ size > 0 := by omega
      simp only [short, ↓reduceIte] at rate
      have exactRate := Int.ofNat_le.mpr rate.1
      have a : (size.natAbs : Int) = -size := by omega
      have b : (p.size.natAbs : Int) = -p.size := by omega
      simp only [Int.natCast_add, Int.natCast_mul, diff, prior, a, b, Int.sub_mul,
        Int.mul_comm (entryPrice p size mark : Int), Int.neg_mul] at exactRate
      simp only [Int.mul_sub]
      omega
  have before := floor_gain (p.size * ((mark : Int) - p.entry))
  have after := floor_gain (size * ((mark : Int) - entryPrice p size mark))
  unfold pnl
  omega

/-- When reducing size, splitting the PnL before flooring cannot
    manufacture profit. Rounding loses at most one whole unit. -/
theorem reduction (shrink : change p size < 0) (mark : Nat) :
    let remaining := gain (size * ((mark : Int) - p.entry))
    realized p size mark + remaining ≤ pnl p mark ∧
      pnl p mark ≤ realized p size mark + remaining + 1 := by
  have old := floor_gain (p.size * ((mark : Int) - p.entry))
  have kept := floor_gain (size * ((mark : Int) - p.entry))
  have sold := floor_gain ((p.size - size) * ((mark : Int) - p.entry))
  simp only [realized, shrink, ↓reduceIte, pnl, Int.sub_mul] at *
  omega

/-- Quantity identities for a successful change, expressed without
    truncated subtraction. Only general surplus funds a realized gain.
    A loss reduces the position's locked margin by exactly that loss. -/
structure Effects (x : Accrual) (profit delta : Int) (a : Adjustment) : Prop where
  funded : Backed a.pool
  locked : a.margin ≤ a.pool.reserved
  cash : a.pool.cash + a.profit + a.withdrawal = x.pool.cash + a.deposit
  margin : a.margin + (-profit).toNat + a.withdrawal = x.margin + a.deposit
  other : a.pool.reserved - a.margin = x.pool.reserved - x.margin
  earmarked : a.pool.earmarked = x.pool.earmarked
  market : a.pool.selected = x.pool.selected
  free : surplus a.pool + a.profit = surplus x.pool + (-profit).toNat
  paid : a.profit = min profit.toNat (surplus x.pool)
  legs : a.deposit = delta.toNat ∧ a.withdrawal = (-delta).toNat

theorem adjusted (safe : Backed x.pool) (locked : x.margin ≤ x.pool.reserved)
    (profit delta : Int) (loss : (-profit).toNat ≤ x.margin)
    (enough : 0 ≤ (x.margin : Int) - (-profit).toNat + delta) :
    Effects x profit delta (adjust x profit delta) := by
  have released : (-delta).toNat ≤ x.margin - (-profit).toNat + delta.toNat := by omega
  have cash : surplus x.pool + (x.pool.reserved + x.pool.earmarked) = x.pool.cash :=
    Nat.sub_add_cancel safe.2
  have fits := Nat.min_le_right profit.toNat (surplus x.pool)
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, rfl, rfl, rfl⟩
  all_goals
    simp only [adjust, Backed, surplus] at *
    omega

theorem modified (safe : Backed s) (locked : p.margin ≤ s.reserved)
    (ok : modify s p index mark leverage bps sizeDelta delta = some a) :
    let size := p.size + sizeDelta
    let x := settle s p.margin (pending p index)
    p.size * size > 0 ∧ 0 < a.margin ∧
    Effects x (realized p size mark) delta a ∧
    a.pool.cash + a.profit + a.withdrawal = s.cash + a.deposit ∧
    a.pool.reserved - a.margin = s.reserved - p.margin ∧
    ((change p size > 0 ∨ delta < 0) → a.margin ≥ initial size mark leverage) ∧
    (a.margin : Int) + x.pending + gain (size * ((mark : Int) - entryPrice p size mark)) ≥
      (maintenance size mark bps : Int) := by
  unfold Projection.modify at ok
  dsimp only at ok
  split at ok
  · rename_i guards
    obtain ⟨_, side, loss, enough, cap, healthy⟩ := guards
    cases ok
    obtain ⟨valid, own, cash, other, _⟩ := settle_exact safe locked (pending p index)
    have h := adjusted valid own _ _ loss (Int.le_of_lt enough)
    refine ⟨side, by simp only [adjust]; omega, h, ?_, h.other.trans other, ?_, of_decide_eq_true healthy⟩
    · rw [h.cash, cash]
    · intro risk
      exact (cap.resolve_left (by omega)).2
  · contradiction

theorem removed (safe : Backed s) (locked : p.margin ≤ s.reserved)
    (ok : remove s p index mark leverage bps q = some a) :
    let x := settle s p.margin (pending p index)
    0 < q ∧ Effects x 0 (-(q : Int)) a ∧ a.profit = 0 ∧ a.deposit = 0 ∧ a.withdrawal = q ∧
    a.pool.cash + q = s.cash ∧ a.margin + q = x.margin ∧
    a.pool.reserved - a.margin = s.reserved - p.margin ∧
    a.margin ≥ initial p.size mark leverage ∧
    (a.margin : Int) + x.pending + gain (p.size * ((mark : Int) - p.entry.toNat)) ≥
      (maintenance p.size mark bps : Int) := by
  unfold remove at ok
  dsimp only at ok
  split at ok
  · rename_i guards
    obtain ⟨pos, _, bound, _, cap, healthy⟩ := guards
    cases ok
    obtain ⟨valid, own, cash, other, _⟩ := settle_exact safe locked (pending p index)
    have h := adjusted valid own 0 (-(q : Int)) (by simp) (by omega)
    have a0 := h.paid
    have legs := h.legs
    have cashEq := h.cash
    have marginEq := h.margin
    have good := of_decide_eq_true (show decide _ = true from healthy)
    refine ⟨pos, h, ?_, ?_, ?_, ?_, ?_, h.other.trans other, ?_, ?_⟩ <;> omega
  · contradiction

open Ledger
variable {n : Nat} {asset : Asset} {vault owner : Fin n}
  {l u : State n} {auth : Admit n}

/-- Ledger reconciliation for pool funding, a fresh position or a top-up.
    The three differ only in the reserve-accounting step, proved above. -/
theorem collected (t : Pool) (cash : t.cash = s.cash + q) (sep : owner ≠ vault)
    (backing : l.balance asset vault = s.cash * 10^28)
    (ran : run auth l (send asset owner vault q) = some u) :
    u.balance asset vault = t.cash * 10^28 ∧
    u.balance asset owner + q * 10^28 = l.balance asset owner ∧
    (∀ coin i, coin ≠ asset ∨ (i ≠ vault ∧ i ≠ owner) → u.balance coin i = l.balance coin i) ∧
    u.supply = l.supply := by
  obtain ⟨debit, credit, unchanged, supply⟩ := payment sep ran
  refine ⟨?_, debit, fun c i h => unchanged c i (h.imp_right And.symm), supply⟩
  rw [cash, Nat.add_mul, credit, backing]

/-- The owner's pool withdrawal leaves every stored receipt covered by
    general surplus, in addition to reserved margin and market funding. -/
theorem withdrawn (safe : Backed s) (owed : Nat) (t : Pool) (ok : take s owed q = some t)
    (sep : vault ≠ owner) (backing : l.balance asset vault = s.cash * 10^28)
    (ran : run auth l (send asset vault owner q) = some u) :
    u.balance asset vault = t.cash * 10^28 ∧ u.balance asset owner = l.balance asset owner + q * 10^28 ∧
    (s.reserved + s.earmarked + owed) * 10^28 ≤ u.balance asset vault ∧ u.supply = l.supply := by
  obtain ⟨_, valid, free, cash, reserve, market, _⟩ := owner_limit safe ok
  obtain ⟨debit, credit, _, supply⟩ := payment sep ran
  rw [backing, ← cash, Nat.add_mul t.cash] at debit
  have same := Nat.add_right_cancel debit
  refine ⟨same, credit, ?_, supply⟩
  rw [same]
  apply Nat.mul_le_mul_right
  simp only [Reserves.Backed, surplus] at valid free
  omega

/-- Realized profit, margin deposit and release execute in that order.
    The owner and the vault reconcile even if two transfers are payable
    or all three amounts vanish. -/
theorem reconcile (sep : vault ≠ owner) (backing : l.balance asset vault = s.cash * 10^28)
    (cash : a.pool.cash + a.profit + a.withdrawal = s.cash + a.deposit)
    (ran : run auth l (payments asset vault owner a) = some u) :
    u.balance asset vault = a.pool.cash * 10^28 ∧
    u.balance asset owner + a.deposit * 10^28 =
      l.balance asset owner + (a.profit + a.withdrawal) * 10^28 ∧
    (∀ coin i, coin ≠ asset ∨ (i ≠ vault ∧ i ≠ owner) → u.balance coin i = l.balance coin i) ∧
    u.supply = l.supply := by
  obtain ⟨w, earlier, third⟩ := Liquidation.two_batches
    (xs := send asset vault owner a.profit ++ send asset owner vault a.deposit)
    (ys := send asset vault owner a.withdrawal) ran
  obtain ⟨v, first, second⟩ := Liquidation.two_batches
    (xs := send asset vault owner a.profit) (ys := send asset owner vault a.deposit) earlier
  obtain ⟨d1, c1, f1, s1⟩ := payment sep first
  obtain ⟨d2, c2, f2, s2⟩ := payment sep.symm second
  obtain ⟨d3, c3, f3, s3⟩ := payment sep third
  refine ⟨?_, ?_, ?_, s3.trans (s2.trans s1)⟩
  · have scaled := congrArg (· * 10^28) cash
    simp only [Nat.add_mul] at scaled
    rw [backing] at d1
    clear cash backing
    omega
  · rw [Nat.add_mul a.profit]
    omega
  · intro coin i h
    exact (f3 coin i h).trans ((f2 coin i (h.imp_right And.symm)).trans (f1 coin i h))

end SoraSwap.PositionMargin
