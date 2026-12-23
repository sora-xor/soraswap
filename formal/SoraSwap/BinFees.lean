import SoraSwap.Pricing

/-!
DLMM fee solvency for one bin and one asset. Positions are disjoint,
including retired positions with zero shares and possibly unpaid credit.
Amounts, growth and shares are in units of 10⁻²⁸. We bound each scaled
obligation before rounding, not just the amounts payable today.
-/
namespace SoraSwap.BinFees
open Pricing

-- Keep the multiplier symbolic when reducing products with open terms.
-- The witness includes its defining equality, checked by the kernel.
private opaque precision : {n : Nat // n = 10^28} := ⟨10^28, rfl⟩
def scale : Nat := precision.val
theorem scale_value : scale = 10^28 := precision.property
private theorem scale_pos : 0 < scale := by rw [scale_value]; decide

structure Position where
  shares : Nat
  debt : Nat
  credit : Nat

abbrev Book := List Position

def supply (ps : Book) := (ps.map Position.shares).sum

def due (growth : Nat) (p : Position) :=
  p.credit * scale + p.shares * (growth - p.debt)

def owed (growth : Nat) (ps : Book) := (ps.map (due growth)).sum

def settle (growth : Nat) (p : Position) : Position :=
  ⟨p.shares, growth, p.credit + p.shares * (growth - p.debt) / scale⟩

/-- A join, top-up or withdrawal changes shares only after checkpointing.
When the last shares leave, any sub-tick reserve is also added to the pot. -/
def replace (growth : Nat) (p : Position) (shares dust : Nat) : Position :=
  ⟨shares, growth, (settle growth p).credit + dust⟩

def payout (growth tick : Nat) (p : Position) :=
  down (settle growth p).credit 1 tick

def collect (growth tick : Nat) (p : Position) : Position :=
  let s := settle growth p
  { s with credit := s.credit - payout growth tick p }

private theorem increased (growth delta : Nat) (ps : Book) :
    owed (growth + delta) ps ≤ owed growth ps + supply ps * delta := by
  induction ps with
  | nil => simp [owed, supply]
  | cons p ps ih =>
    have diff : growth + delta - p.debt ≤ growth - p.debt + delta := by omega
    have mul := Nat.mul_le_mul_left p.shares diff
    rw [Nat.mul_add] at mul
    simp only [owed, supply, List.map_cons, List.sum_cons, due, Nat.add_mul] at *
    omega

theorem distributed (growth fee : Nat) (ps : Book) :
    owed (growth + fee * scale / supply ps) ps ≤ owed growth ps + fee * scale := by
  have h := increased growth (fee * scale / supply ps) ps
  rw [Nat.mul_comm (supply ps)] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.div_mul_le_self _ _) _)

theorem checkpoint (growth : Nat) (p : Position) :
    (settle growth p).credit * scale ≤ due growth p := by
  simp only [settle, due, Nat.add_mul]
  exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _

private theorem parts (growth : Nat) (p : Position) (l r : Book) :
    owed growth (l ++ p :: r) = owed growth l + (due growth p + owed growth r) := by
  simp [owed]

theorem withdrawal (reserve shares total tick : Nat)
    (pos : 0 < total) (le : shares ≤ total) (ht : 0 < tick) :
    let paid := down (reserve * shares) total tick
    paid ≤ reserve ∧ tick ∣ paid ∧
    (shares = total → reserve - paid < tick ∧ paid + (reserve - paid) = reserve) := by
  have exactFloor := floor_spec (reserve * shares) total tick pos ht
  have bound := proportional_bound reserve le pos ht
  refine ⟨bound, exactFloor.2.2, ?_⟩
  intro last
  subst shares
  have lt := Nat.lt_of_mul_lt_mul_right exactFloor.2.1
  omega

theorem payable (growth tick : Nat) (p : Position) (ht : 0 < tick) :
    payout growth tick p ≤ (settle growth p).credit ∧
    tick ∣ payout growth tick p ∧
    (collect growth tick p).credit < tick ∧
    payout growth tick (collect growth tick p) = 0 := by
  have h := floor_spec (settle growth p).credit 1 tick (by decide) ht
  simp only [Nat.mul_one] at h
  refine ⟨h.1, h.2.2, ?_, ?_⟩
  · unfold collect payout
    dsimp only
    omega
  · have left : (collect growth tick p).credit < tick := by
      simp only [collect, payout]
      omega
    have same : (settle growth (collect growth tick p)).credit =
        (collect growth tick p).credit := by simp [collect, settle]
    rw [payout, same, down, Nat.mul_one, Nat.div_eq_of_lt left, Nat.zero_mul]

inductive Reachable : Nat → Nat → Book → Prop
  | empty : Reachable 0 0 []
  | register {growth pot : Nat} {ps : Book} : Reachable growth pot ps → Reachable growth pot (⟨0,0,0⟩ :: ps)
  | credit {ps : Book} {growth pot : Nat} (fee : Nat) (live : 0 < supply ps) : Reachable growth pot ps →
      Reachable (growth + fee * scale / supply ps) (pot + fee) ps
  | change {growth pot : Nat} {l : Book} {p : Position} {r : Book} (shares dust : Nat) : Reachable growth pot (l ++ p :: r) →
      Reachable growth (pot + dust) (l ++ replace growth p shares dust :: r)
  | claim {tick growth pot : Nat} {l : Book} {p : Position} {r : Book} (positive : 0 < tick) : Reachable growth pot (l ++ p :: r) →
      Reachable growth (pot - payout growth tick p) (l ++ collect growth tick p :: r)

variable {growth pot tick : Nat} {ps l r : Book} {p : Position}

private theorem raise_pot {a b c pot owed bonus : Nat}
    (prior : a + (b + c) ≤ pot) (bound : owed ≤ b) :
    a + (owed + bonus + c) ≤ pot + bonus := by omega

private theorem reduce_pot {a b c pot owed paid : Nat}
    (prior : a + (b + c) ≤ pot) (bound : owed ≤ b) (enough : paid ≤ owed) :
    a + (owed - paid + c) ≤ pot - paid := by omega

theorem solvent (run : Reachable growth pot ps) : owed growth ps ≤ pot * scale := by
  induction run with
  | empty => simp [owed]
  | register _ ih => simpa [owed, due] using ih
  | @credit ps growth pot fee _ _ ih =>
    rw [Nat.add_mul]
    exact Nat.le_trans (distributed growth fee ps) (Nat.add_le_add_right ih _)
  | @change growth pot l p r shares dust _ ih =>
    have checkpointed := checkpoint growth p
    rw [parts] at ih
    rw [parts, Nat.add_mul]
    have after : due growth (replace growth p shares dust) =
        (settle growth p).credit * scale + dust * scale := by simp [due, replace, Nat.add_mul]
    rw [after]
    exact raise_pot ih checkpointed
  | @claim tick growth pot l p r ht _ ih =>
    have checkpointed := checkpoint growth p
    have bounded := Nat.mul_le_mul_right scale (payable growth tick p ht).1
    rw [parts] at ih
    rw [parts, Nat.sub_mul]
    have after : due growth (collect growth tick p) =
        (settle growth p).credit * scale - payout growth tick p * scale := by
      simp only [due, collect, Nat.sub_mul]
      simp [settle]
    rw [after]
    exact reduce_pot ih checkpointed bounded

/-- The claim constructor subtracts without a solvency premise. Every
reachable checkpoint already has sufficient funds for the next claim. -/
theorem claim_funded (run : Reachable growth pot (l ++ p :: r)) (ht : 0 < tick) :
    payout growth tick p ≤ pot := by
  have bound := solvent run
  rw [parts] at bound
  have one := checkpoint growth p
  have cap := Nat.mul_le_mul_right scale (payable growth tick p ht).1
  have mid : due growth p ≤ owed growth l + (due growth p + owed growth r) :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans cap (Nat.le_trans one (Nat.le_trans mid bound))) scale_pos

/-- Composition fees use a ceiling at the corresponding asset tick
and cannot exceed the supplied amount. -/
def composition (amount retained pips tick : Nat) :=
  if retained ≥ amount then 0
  else min amount (up ((amount - retained) * pips) (tick * (1000000 - pips)) * tick)

theorem composition_exact (amount retained pips tick : Nat)
    (fee : pips < 1000000) (positive : 0 < tick) (precise : tick ∣ amount) :
    let paid := composition amount retained pips tick
    paid ≤ amount ∧ tick ∣ paid ∧ tick ∣ amount - paid ∧
    ∀ k, paid ≤ k * tick ↔ amount ≤ k * tick ∨
      (amount - retained) * pips ≤ k * tick * (1000000 - pips) := by
  have unit := Nat.mul_pos positive (show 0 < 1000000 - pips by omega)
  unfold composition
  split
  · rename_i atLeast
    simp [precise, Nat.sub_eq_zero_of_le atLeast]
  have le := Nat.min_le_left amount (up ((amount - retained) * pips)
    (tick * (1000000 - pips)) * tick)
  have dv : tick ∣ min amount (up ((amount - retained) * pips)
      (tick * (1000000 - pips)) * tick) := by
    rcases Nat.le_total amount (up ((amount - retained) * pips)
      (tick * (1000000 - pips)) * tick) with h | h
    · rwa [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h]; exact Nat.dvd_mul_left _ _
  refine ⟨le, dv, Nat.dvd_sub precise dv, fun k => ?_⟩
  have minimum (a b c : Nat) : min a b ≤ c ↔ a ≤ c ∨ b ≤ c := by omega
  have cancel (a : Nat) : a * tick ≤ k * tick ↔ a ≤ k :=
    ⟨fun h => Nat.le_of_mul_le_mul_right h positive, fun h => Nat.mul_le_mul_right tick h⟩
  rw [minimum, cancel, ceil_iff _ _ _ unit, Nat.mul_assoc k]

/-- With integral weights the final mint cannot dilute existing LPs.
The post-deposit quote value per old share is compared by cross
multiplication. The floor loses less than one share tick. -/
def value (base quote price : Nat) := base * price + quote * scale

theorem proportional_mint (rb rq base quote fb fq price shares : Nat)
    (live : 0 < value rb rq price) (baseFee : fb ≤ base) (quoteFee : fq ≤ quote) :
    let net := value (base - fb) (quote - fq) price
    let before := value rb rq price
    let minted := shares * net / before
    let after := value (rb + (base - fb)) (rq + (quote - fq)) price
    net + value fb fq price = value base quote price ∧
    after * shares ≥ before * (shares + minted) ∧
    after * shares < before * (shares + minted + 1) ∧
    minted ≤ shares * value base quote price / before := by
  have eq : value (rb + (base - fb)) (rq + (quote - fq)) price =
      value rb rq price + value (base - fb) (quote - fq) price := by
    simp only [value, Nat.add_mul]
    omega
  have netLe : value (base - fb) (quote - fq) price ≤ value base quote price := by
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have floor := floor_spec (shares * value (base - fb) (quote - fq) price)
    (value rb rq price) 1 live (by decide)
  simp only [down, Nat.one_mul, Nat.mul_one] at floor
  dsimp only
  refine ⟨?_, ?_, ?_, Nat.div_le_div_right (Nat.mul_le_mul_left _ netLe)⟩
  · have b := congrArg (· * price) (Nat.sub_add_cancel baseFee)
    have q := congrArg (· * scale) (Nat.sub_add_cancel quoteFee)
    simp only [Nat.add_mul, value] at b q ⊢
    omega
  · rw [eq, Nat.add_mul, Nat.mul_add, Nat.mul_comm (value (base - fb) (quote - fq) price),
      Nat.mul_comm (value rb rq price) (_ / _)]
    exact Nat.add_le_add_left floor.1 _
  · rw [eq, Nat.add_mul, Nat.add_assoc, Nat.mul_add, Nat.mul_comm (value (base - fb) (quote - fq) price),
      Nat.mul_comm (value rb rq price) (_ + 1)]
    exact Nat.add_lt_add_left floor.2.1 _

end SoraSwap.BinFees
