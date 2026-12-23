import SoraSwap.Staking

/-!
Cumulative reward accounting for farms/farm.ko. Use the units, rounding,
representability and ledger assumptions of Staking.Farm. Each position has
one list slot, with absent positions represented by zero-stake records.
Every sync with positive emission uses exactly the sum of these stakes.
Authorized calls decompose into sync, checkpoint with optional resize, then
optional claim. The model also permits these steps separately, a relaxation
for the upper bound. The result concerns aggregate numeric entitlement, not
custody of other assets or fairness among individual stakers.
-/
namespace SoraSwap.Cohorts
open Staking.Farm

abbrev Book := List Position

def total (ps : Book) := (ps.map Position.stake).sum

def fractions (i : Index) (ps : Book) := (ps.map fun p => share i p.stake).sum

def pending (i : Index) (p : Position) :=
  p.stake * (i.value - p.debt) + share i p.stake - p.carryDebt

def value (i : Index) (p : Position) :=
  (p.claimed + p.accrued) * scale + pending i p

def assets (i : Index) (ps : Book) := (ps.map (value i)).sum

/-- The old rounded share of total stake exceeds the sum of the separate
    floors by at most one scaled unit per additional position. -/
theorem fraction_gap (i : Index) (ps : Book) :
    fractions i ps ≤ share i (total ps) ∧
    share i (total ps) ≤ fractions i ps + (ps.length - 1) := by
  induction ps with
  | nil => simp [total, fractions, share]
  | cons p ps ih =>
    cases ps with
    | nil => simp [total, fractions]
    | cons q qs =>
      let rest := q :: qs
      change fractions i (p :: rest) ≤ share i (total (p :: rest)) ∧ _
      have split : share i (p.stake + total rest) =
          share i p.stake + share i (total rest) +
          (if i.basis = 0 then 0 else
           if i.basis ≤ i.remainder * p.stake % i.basis + i.remainder * total rest % i.basis
           then 1 else 0) := by
        by_cases h : i.basis = 0
        · simp [share, h]
        · simp [share, Nat.mul_add, h, Nat.add_div (Nat.pos_of_ne_zero h)]
      simp only [rest, fractions, total, List.map_cons, List.sum_cons, List.length_cons] at *
      split at split
      · omega
      · split at split <;> omega

/-- A positive emission adds at least one scaled unit before division. This
    compensates for flooring the old total share, even after a stake change.
    In particular the pending subtraction below need not distribute over +. -/
theorem share_growth (i : Index) (q n e : Nat) (hn : 0 < n) (he : 0 < e) :
    let j := advance i n e
    share i q ≤ q * (j.value - i.value) + share j q := by
  let x := e * scale + share i n
  have step : share i n + 1 ≤ x := by unfold x scale; omega
  have lower : share i q * n ≤ x * q := by
    by_cases zero : i.basis = 0
    · simp [share, zero]
    have hp := Nat.pos_of_ne_zero zero
    have bound : i.remainder * n ≤ x * i.basis := by
      apply Nat.le_trans _ (Nat.mul_le_mul_right i.basis step)
      rw [Nat.mul_comm (share i n + 1)]
      exact Nat.le_of_lt (Nat.lt_mul_div_succ _ hp)
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = share i q * i.basis * n := Nat.mul_right_comm _ _ _
      _ ≤ i.remainder * q * n := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = i.remainder * n * q := Nat.mul_right_comm _ _ _
      _ ≤ x * i.basis * q := Nat.mul_le_mul_right _ bound
      _ = _ := Nat.mul_right_comm _ _ _
  have le := (Nat.le_div_iff_mul_le hn).mpr lower
  obtain ⟨_, basis, eq⟩ := carry_bound i n e hn he
  let j := advance i n e
  change n * (j.value - i.value) + j.remainder = x at eq
  rw [← eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_add_div hn,
    Nat.mul_comm (j.value - i.value) q] at le
  change share i q ≤ q * (j.value - i.value) + j.remainder * q / j.basis
  rw [basis]
  exact le

theorem positions_growth (i : Index) (n e : Nat) (hn : 0 < n) (he : 0 < e) (ps : Book) :
    let j := advance i n e
    assets j ps + fractions i ps ≤
      assets i ps + total ps * (j.value - i.value) + fractions j ps := by
  let j := advance i n e
  induction ps with
  | nil => simp [assets, fractions, total]
  | cons p ps ih =>
    have growth := share_growth i p.stake n e hn he
    have delta : p.stake * (j.value - p.debt) ≤
        p.stake * (i.value - p.debt) + p.stake * (j.value - i.value) := by
      rw [← Nat.mul_add]
      apply Nat.mul_le_mul_left
      omega
    have each : value j p + share i p.stake ≤
        value i p + p.stake * (j.value - i.value) + share j p.stake := by
      unfold value pending
      dsimp only [j] at *
      omega
    simp only [j, assets, fractions, total, List.map_cons, List.sum_cons, Nat.add_mul] at *
    omega

theorem emitted_bound (i : Index) (ps : Book) (e : Nat) (hn : 0 < total ps) (he : 0 < e) :
    assets (advance i (total ps) e) ps ≤ assets i ps + e * scale + (ps.length - 1) := by
  let j := advance i (total ps) e
  obtain ⟨_, hb, eq⟩ := carry_bound i (total ps) e hn he
  have fresh : share j (total ps) = j.remainder := by
    unfold share
    rw [hb, Nat.mul_div_cancel _ hn]
  have hi := (fraction_gap i ps).2
  have hj := (fraction_gap j ps).1
  rw [fresh] at hj
  have combined := positions_growth i (total ps) e hn he ps
  dsimp only [j] at *
  omega

def updated (i : Index) (n : Nat) (p : Position) (q : Nat) :=
  reset (accrue i n p).1 (accrue i n p).2 q

theorem checkpoint_value (i : Index) (n : Nat) (p : Position) (q : Nat) :
    value (accrue i n p).1 (updated i n p q) ≤ value i p := by
  have le := Nat.div_mul_le_self (pending i p) scale
  change earned i p * scale ≤ pending i p at le
  simp only [updated, value, reset, pending, Nat.sub_self, Nat.mul_zero, Nat.zero_add,
    Nat.add_zero]
  simp only [accrue, reset, Nat.add_mul] at *
  unfold pending at le
  omega

/-- A sole staker may clear the shared carry. This can never increase the
    pending amount attributed to the other records. -/
theorem others (i : Index) (n : Nat) (p : Position) (ps : Book) :
    assets (accrue i n p).1 ps ≤ assets i ps := by
  induction ps with
  | nil => simp [assets]
  | cons x xs ih =>
    simp only [assets, List.map_cons, List.sum_cons] at *
    apply Nat.add_le_add _ ih
    simp only [accrue, value, pending]
    split
    · apply Nat.add_le_add_left
      apply Nat.sub_le_sub_right
      simp [share]
    · exact Nat.le_refl _

theorem checkpoint_bound (i : Index) (n : Nat) (p : Position) (q : Nat) (l r : Book) :
    assets (accrue i n p).1 (l ++ updated i n p q :: r) ≤ assets i (l ++ p :: r) := by
  simp only [assets, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  exact Nat.add_le_add (others i n p l)
    (Nat.add_le_add (checkpoint_value i n p q) (others i n p r))

theorem claim_bound (i : Index) (p : Position) (tick : Nat) (ht : 0 < tick) (l r : Book) :
    assets i (l ++ claim p tick :: r) = assets i (l ++ p :: r) := by
  have amount := (claim_exact p tick ht).1
  have same : value i (claim p tick) = value i p := by
    unfold value
    rw [Nat.add_comm (claim p tick).claimed, amount, Nat.add_comm p.accrued]
    rfl
  simp only [assets, List.map_append, List.sum_append, List.map_cons, List.sum_cons, same]

/-- Starting from zero entitlement, track cumulative positive emissions and
    a worst-case scaled rounding allowance. Syncs with zero emission are
    identities. A claim checkpoint is a resize to the same quantity. -/
inductive Run : Index → Book → Nat → Nat → Prop
  | start (i : Index) (ps : Book) (clean : assets i ps = 0) : Run i ps 0 0
  | emit {i ps paid slack} (past : Run i ps paid slack) (e : Nat)
      (positive : 0 < e) (active : 0 < total ps) :
      Run (advance i (total ps) e) ps (paid + e) (slack + (ps.length - 1))
  | resize {i paid slack} (l r : Book) (p : Position) (q : Nat)
      (past : Run i (l ++ p :: r) paid slack) :
      Run (accrue i (total (l ++ p :: r)) p).1
        (l ++ updated i (total (l ++ p :: r)) p q :: r) paid slack
  | withdraw {i paid slack} (l r : Book) (p : Position) (tick : Nat)
      (positive : 0 < tick) (past : Run i (l ++ p :: r) paid slack) :
      Run i (l ++ claim p tick :: r) paid slack

variable {i : Index} {ps : Book} {paid slack : Nat}

theorem cumulative (h : Run i ps paid slack) : assets i ps ≤ paid * scale + slack := by
  induction h with
  | start _ _ clean => simp [clean]
  | @emit i ps _ _ _ e pos active ih =>
    have next := emitted_bound i ps e active pos
    rw [Nat.add_mul]
    omega
  | resize l r p q past ih => exact Nat.le_trans (checkpoint_bound _ _ _ _ _ _) ih
  | withdraw l r p tick pos past ih => rwa [claim_bound _ _ _ pos]

/-- Includes amounts that have been claimed, amounts accrued, and every
    position's current individually rounded uncheckpointed reward. -/
def entitled (i : Index) (ps : Book) :=
  (ps.map fun p => p.claimed + p.accrued + earned i p).sum

theorem integral_bound (h : Run i ps paid slack) :
    entitled i ps ≤ paid + slack / scale := by
  have floor (xs : Book) : entitled i xs * scale ≤ assets i xs := by
    induction xs with
    | nil => simp [entitled, assets]
    | cons p xs ih =>
      simp only [entitled, assets, List.map_cons, List.sum_cons, Nat.add_mul] at *
      apply Nat.add_le_add _ ih
      unfold value
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.div_mul_le_self (pending i p) scale) _
  have amount := Nat.le_trans (floor ps) (cumulative h)
  unfold scale at *
  omega

theorem no_overspend (h : Run i ps paid slack) (small : slack < scale) :
    entitled i ps ≤ paid := by
  simpa [Nat.div_eq_of_lt small] using integral_bound h

end SoraSwap.Cohorts
