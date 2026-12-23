import SoraSwap.Pricing

/-!
Aggregate accounting in options/factory.ko, cover/policy_manager.ko and
perps/perps_engine.ko. Nonnegative quantities in each calculation use a single
scale. Perps use integer units. Assume exact representable calculations,
successful atomic transfers with distinct custody and counterparties, correct
record lookup, authorization and lifecycle guards. Oracle and risk decisions
supply the requested amounts. These lemmas do not establish oracle accuracy,
index consistency, liveness, or that all desired profits can be paid.
-/
namespace SoraSwap.Reserves

/-- For options, reserved is locked collateral and earmarked is writer free
    collateral. For perps these correspond to margin and market funding.
    Local tracks the selected series or market within the earmarked total. -/
structure Pool where
  cash : Nat
  reserved : Nat
  earmarked : Nat
  selected : Nat

def Backed (s : Pool) := s.selected ≤ s.earmarked ∧ s.reserved + s.earmarked ≤ s.cash
def surplus (s : Pool) := s.cash - (s.reserved + s.earmarked)

variable {s : Pool} {q collateral premium : Nat}

namespace Options

/-- The two ceilings in utilisation_bps first round the notional ratio
    to 12 decimal places and then convert its basis points to an integer. -/
def utilisation (amount cap : Nat) :=
  Pricing.up (Pricing.up (amount * 10^12) cap * 10000) (10^12)

theorem utilisation_threshold (amount cap limit : Nat) (positive : 0 < cap) :
    utilisation amount cap ≤ limit ↔ amount * 10000 ≤ limit * cap := by
  unfold utilisation
  rw [Pricing.ceil_iff _ _ _ (by decide), show (10^12 : Nat) = 10^8 * 10000 from by decide,
    ← Nat.mul_assoc limit, Nat.mul_le_mul_right_iff (by decide : 0 < 10000),
    Pricing.ceil_iff _ _ _ positive, Nat.mul_comm (10^8) 10000, ← Nat.mul_assoc amount,
    Nat.mul_right_comm limit, Nat.mul_le_mul_right_iff (by decide : 0 < 10^8)]

/-- Intermediate rounding adds no extra basis point, even on threshold
    boundaries. In particular a notional within the cap stays at most 100%. -/
theorem utilisation_exact (amount cap : Nat) (positive : 0 < cap) :
    utilisation amount cap = Pricing.up (amount * 10000) cap ∧
    (utilisation amount cap ≤ 10000 ↔ amount ≤ cap) := by
  have bound (k : Nat) : utilisation amount cap ≤ k ↔ Pricing.up (amount * 10000) cap ≤ k :=
    (utilisation_threshold _ _ _ positive).trans (Pricing.ceil_iff _ _ _ positive).symm
  refine ⟨Nat.le_antisymm ((bound _).mpr (Nat.le_refl _)) ((bound _).mp (Nat.le_refl _)), ?_⟩
  rw [utilisation_threshold _ _ _ positive, Nat.mul_comm 10000 cap,
    Nat.mul_le_mul_right_iff (by decide : 0 < 10000)]

def bpsAmount (value bps tick : Nat) := Pricing.down (value * bps) 10000 tick

/-- First round the base premium, then compute the bump on that rounded base.
    A disabled bump corresponds to zero basis points. -/
def quote (notional baseRate bumpRate tick : Nat) :=
  let base := bpsAmount notional baseRate tick
  base + bpsAmount base bumpRate tick

theorem premium_precision (notional baseRate bumpRate tick : Nat) (ht : 0 < tick) :
    tick ∣ quote notional baseRate bumpRate tick := by
  have aligned (x b : Nat) : tick ∣ bpsAmount x b tick :=
    (Pricing.floor_spec _ _ _ (by decide) ht).2.2
  exact Nat.dvd_add (aligned _ _) (aligned _ _)

def fund (s : Pool) (amount : Nat) : Pool :=
  ⟨s.cash + amount, s.reserved, s.earmarked + amount, s.selected + amount⟩

def withdraw (s : Pool) (amount : Nat) : Pool :=
  ⟨s.cash - amount, s.reserved, s.earmarked - amount, s.selected - amount⟩

def buy (s : Pool) (locked premium : Nat) : Pool :=
  ⟨s.cash + premium, s.reserved + locked, s.earmarked - locked + premium,
    s.selected - locked + premium⟩

def close (s : Pool) (locked desired : Nat) : Pool :=
  let payout := min desired locked
  ⟨s.cash - payout, s.reserved - locked, s.earmarked + (locked - payout),
    s.selected + (locked - payout)⟩

theorem writer_funding (h : Backed s) (amount : Nat) :
    Backed (fund s amount) ∧ surplus (fund s amount) = surplus s ∧
    (amount ≤ s.selected →
      Backed (withdraw s amount) ∧ surplus (withdraw s amount) = surplus s) := by
  simp only [Backed, surplus, fund, withdraw] at *
  omega

theorem purchase (h : Backed s) (enough : collateral ≤ s.selected) (premium : Nat) :
    let t := buy s collateral premium
    s.reserved + collateral + (s.earmarked - collateral) ≤ s.cash ∧
    Backed t ∧ surplus t = surplus s ∧ t.selected + collateral = s.selected + premium := by
  simp only [Backed, surplus, buy] at *
  omega

theorem settlement (h : Backed s) (enough : collateral ≤ s.reserved) (desired : Nat) :
    let payout := min desired collateral
    let t := close s collateral desired
    payout ≤ desired ∧ payout ≤ collateral ∧ t.cash + payout = s.cash ∧
    t.selected + payout = s.selected + collateral ∧ Backed t ∧ surplus t = surplus s := by
  simp only [Backed, surplus, close] at *
  omega

theorem writer_net (h : Backed s) (enough : collateral ≤ s.selected) (premium desired : Nat) :
    let t := close (buy s collateral premium) collateral desired
    t.reserved = s.reserved ∧ t.selected + min desired collateral = s.selected + premium ∧
    t.cash + min desired collateral = s.cash + premium := by
  simp only [Backed, close, buy] at *
  omega

end Options

namespace Cover

/-- The contract compares cross-products, including nonintegral rates per
    unit of payout. The least integer premium is the ceiling. -/
theorem premium_floor (payout rate paid : Nat) :
    payout * rate ≤ paid * 10000 ↔ Pricing.up (payout * rate) 10000 ≤ paid :=
  (Pricing.ceil_iff _ _ _ (by decide)).symm

structure Reserve where
  balance : Nat
  promised : Nat

def register (r : Reserve) (paid payout : Nat) : Reserve :=
  ⟨r.balance + paid, r.promised + payout⟩

def finish (r : Reserve) (payout : Nat) (claim : Bool) : Reserve :=
  ⟨if claim then r.balance - payout else r.balance, r.promised - payout⟩

theorem policy (r : Reserve) (paid payout : Nat)
    (capacity : r.promised + payout ≤ r.balance + paid) :
    let openPolicy := register r paid payout
    let settled := finish openPolicy payout true
    let expired := finish openPolicy payout false
    openPolicy.promised ≤ openPolicy.balance ∧
    settled.promised = r.promised ∧ settled.balance + payout = r.balance + paid ∧
    expired.promised = r.promised ∧ expired.balance = r.balance + paid := by
  have enough : payout ≤ r.balance + paid := by omega
  simp [register, finish, capacity, Nat.sub_add_cancel enough]

theorem discharge (r : Reserve) (backed : r.promised ≤ r.balance) (amount : Nat)
    (reserved : amount ≤ r.promised) (claim : Bool) :
    let t := finish r amount claim
    t.promised ≤ t.balance ∧ t.promised + amount = r.promised ∧
    t.balance + (if claim then amount else 0) = r.balance := by
  cases claim <;> simp [finish] <;> omega

end Cover

namespace Perps

def draw (s : Pool) (requested : Nat) :=
  let used := min requested s.selected
  used + min (requested - used) (surplus s)

/-- Funding receipts either increase position margin or pay a closed
    position out. Only this market's funding and general surplus are drawn. -/
def receipt (s : Pool) (requested : Nat) (toMargin : Bool) : Pool :=
  let used := min requested s.selected
  let paid := draw s requested
  ⟨if toMargin then s.cash else s.cash - paid,
   if toMargin then s.reserved + paid else s.reserved, s.earmarked - used, s.selected - used⟩

theorem funding (h : Backed s) (requested : Nat) (toMargin : Bool) :
    let paid := draw s requested
    let t := receipt s requested toMargin
    paid = min requested (s.selected + surplus s) ∧
    requested - paid + paid = requested ∧ Backed t ∧
    t.earmarked - t.selected = s.earmarked - s.selected ∧
    t.cash + (if toMargin then 0 else paid) = s.cash ∧
    t.reserved = s.reserved + (if toMargin then paid else 0) := by
  cases toMargin <;> simp [receipt, draw, surplus, Backed] at * <;> omega

/-- Negative funding moves margin into the market's funding balance. -/
theorem credit (h : Backed s) (enough : q ≤ s.reserved) :
    let t : Pool := ⟨s.cash, s.reserved - q, s.earmarked + q, s.selected + q⟩
    Backed t ∧ surplus t = surplus s := by
  simp only [Backed, surplus] at *
  omega

/-- After funding settlement, equity is clamped to zero. The keeper request
    is zero for an ordinary close or native liquidation. Unsettled funding
    charged to the position is credited only from retained margin. -/
def exitPool (s : Pool) (margin equity keeperRequest fundingDue : Nat) : Pool :=
  let budget := margin + surplus s
  let keeper := min (min keeperRequest margin) budget
  let owner := min (equity - keeper) (budget - keeper)
  let retained := min fundingDue (margin - keeper - owner)
  ⟨s.cash - keeper - owner, s.reserved - margin, s.earmarked + retained, s.selected + retained⟩

theorem close_or_liquidate (h : Backed s) (margin equity reward due : Nat)
    (locked : margin ≤ s.reserved) :
    let budget := margin + surplus s
    let keeper := min (min reward margin) budget
    let owner := min (equity - keeper) (budget - keeper)
    let t := exitPool s margin equity reward due
    keeper ≤ margin ∧ keeper + owner ≤ budget ∧ budget ≤ s.cash ∧
    t.cash + keeper + owner = s.cash ∧ Backed t ∧
    t.earmarked - t.selected = s.earmarked - s.selected := by
  simp only [Backed, exitPool, surplus] at *
  omega

theorem idle_market (h : Backed s) (owed : Nat) :
    let kept := min s.selected owed
    let t : Pool := ⟨s.cash, s.reserved, s.earmarked - (s.selected - kept), kept⟩
    Backed t ∧ surplus t = surplus s + (s.selected - kept) := by
  simp only [Backed, surplus] at *
  omega

end Perps

/-- For options take owed = 0. For cover additionally take earmarked = 0.
    Perps owner withdrawals protect all outstanding funding receipts. -/
theorem owner_withdrawal (h : Backed s) (owed : Nat) (positive : 0 < q)
    (cap : q ≤ surplus s - owed) :
    let t := { s with cash := s.cash - q }
    Backed t ∧ owed ≤ surplus t ∧ t.cash + q = s.cash := by
  simp only [Backed, surplus] at *
  omega

end SoraSwap.Reserves
