import Std

/-!
`contracts/dlmm/dlmm_pool.ko`, function `bin_price`. Each natural number
representing a decimal counts units of 10⁻²⁸. We assume the VM implements
exact decimal division for the initial terminating ratio, floor rounding
at scale 28 for mul_div_round and div_round, and ordinary integer division
on nonnegative exponents. This mathematical model does not check VM code,
execution resources, pool initialization, price caching or bin selection.
-/
namespace SoraSwap.BinPrice

def scale : Nat := 10 ^ 28
def cap : Nat := 20_000 * scale
def factor (step : Nat) := (1_000_000 + step) * 10 ^ 22
def mul (x y : Nat) := x * y / scale
def inverse (x : Nat) := scale * scale / x

private theorem scale_pos : 0 < scale := by decide

theorem initial_exact (step : Nat) :
    factor step * 1_000_000 = (1_000_000 + step) * scale := by
  rw [factor, Nat.mul_assoc]
  rfl

theorem initial_bounds {step : Nat} (lo : 0 < step) (hi : step ≤ 100_000) :
    scale < factor step ∧ factor step ≤ cap := by
  unfold factor cap scale
  omega

private theorem floor_bounds (a b : Nat) (positive : 0 < b) :
    a / b * b ≤ a ∧ a < (a / b + 1) * b := by
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  have h := Nat.div_add_mod a b
  have r := Nat.mod_lt a positive
  rw [Nat.mul_comm b] at h
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem product_floor (x y : Nat) :
    mul x y * scale ≤ x * y ∧ x * y < (mul x y + 1) * scale :=
  floor_bounds _ _ scale_pos

theorem inverse_floor (x : Nat) (positive : 0 < x) :
    inverse x * x ≤ scale * scale ∧ scale * scale < (inverse x + 1) * x :=
  floor_bounds _ _ positive

set_option exponentiation.threshold 512 in
/-- Even before the next cap check, a product of admitted inputs fits a
    signed 512-bit positive mantissa, including the full scale-56 numerator. -/
theorem product_bound {x y : Nat} (hx : x ≤ cap) (hy : y ≤ cap) :
    mul x y ≤ x * y ∧ x * y < 2 ^ 511 := by
  exact ⟨Nat.div_le_self _ _, Nat.lt_of_le_of_lt (Nat.mul_le_mul hx hy) (by decide)⟩

/-! ## Specification

Compute the positions of the set bits independently of the price. At
position i, use the factor squared i times, flooring each square. Then
multiply the selected factors in increasing bit order, flooring after
each multiplication. A single final floor on an exact power would in
general yield a different result. The specification has no iteration
budget or intermediate rejection.
-/

def bits (n : Nat) : List Nat :=
  if n = 0 then []
  else (if n % 2 = 1 then [0] else []) ++ (bits (n / 2)).map Nat.succ
termination_by n
decreasing_by omega

private theorem shift_sum (xs : List Nat) :
    ((xs.map Nat.succ).map (fun i => 2 ^ i)).sum =
      2 * (xs.map (fun i => 2 ^ i)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (2 ^ x)]

theorem reconstruct (n : Nat) : ((bits n).map (fun i => 2 ^ i)).sum = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [bits]
    split
    · subst n
      rfl
    · rw [List.map_append, List.sum_append, shift_sum, ih (n / 2) (by omega)]
      split <;> simp <;> omega

def squared (f : Nat) : Nat → Nat
  | 0 => f
  | i + 1 => mul (squared f i) (squared f i)

private theorem shift_square (f i : Nat) : squared f (i + 1) = squared (mul f f) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [squared, ih]; rfl

def product (n f p : Nat) :=
  (bits n).foldl (fun acc i => mul acc (squared f i)) p

def selected (n f p : Nat) := if n % 2 = 1 then mul p f else p

private theorem product_zero (f p : Nat) : product 0 f p = p := by
  simp [product, bits]

private theorem product_step {n : Nat} (hn : n ≠ 0) (f p : Nat) :
    product n f p = product (n / 2) (mul f f) (selected n f p) := by
  unfold product
  rw [bits, ite_eq_right hn, List.foldl_append, List.foldl_map]
  simp only [shift_square, selected]
  split <;> rfl

private theorem growing (x y : Nat) (hx : scale ≤ x) (hy : scale ≤ y) :
    x ≤ mul x y ∧ y ≤ mul x y := by
  unfold mul
  rw [Nat.le_div_iff_mul_le scale_pos, Nat.le_div_iff_mul_le scale_pos]
  exact ⟨Nat.mul_le_mul_left x hy, by rw [Nat.mul_comm x y]; exact Nat.mul_le_mul_left y hx⟩

private theorem keep (n f p : Nat) (hf : scale ≤ f) (hp : scale ≤ p) :
    p ≤ selected n f p := by
  unfold selected
  split
  · exact (growing p f hp hf).1
  · exact Nat.le_refl _

/-- A nonempty suffix eventually consumes a factor at least as large as
    its starting factor. This is why the early square cap is sound even
    when the next bit is zero. -/
theorem lower (n f p : Nat) (hf : scale ≤ f) (hp : scale ≤ p) :
    p ≤ product n f p ∧ (n ≠ 0 → f ≤ product n f p) := by
  induction n using Nat.strongRecOn generalizing f p with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn, product_zero]
    rw [product_step hn]
    have more := keep n f p hf hp
    have square := (growing f f hf hf).1
    have tail := ih (n / 2) (by omega) (mul f f) (selected n f p)
      (Nat.le_trans hf square) (Nat.le_trans hp more)
    refine ⟨Nat.le_trans more tail.1, fun _ => ?_⟩
    by_cases done : n / 2 = 0
    · have odd : n % 2 = 1 := by omega
      rw [done, product_zero, selected, ite_eq_left odd]
      exact (growing p f hp hf).2
    · exact Nat.le_trans square (tail.2 done)


/-! ## Fixed loop from the contract -/

/-- Return the power and remaining exponent so exhaustion of the iteration
    budget is observable. On the last nonempty iteration the contract skips
    squaring and immediately exits or breaks on the next zero test. -/
def loop : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, n, _, p => some (p, n)
  | fuel + 1, n, f, p =>
    if n = 0 then some (p, 0)
    else
      let q := selected n f p
      if n % 2 = 1 ∧ cap < q then none
      else if n / 2 = 0 then some (q, 0)
      else
        let g := mul f f
        if cap < g then none
        else loop fuel (n / 2) g q

/-- The loop accepts exactly the uncapped rounded products at most 20,000.
    Successful execution consumes every exponent bit. -/
theorem loop_spec (fuel n f p : Nat) (fit : n < 2 ^ fuel)
    (hf : scale ≤ f) (hp : scale ≤ p) (small : p ≤ cap) :
    loop fuel n f p =
      if product n f p ≤ cap then some (product n f p, 0) else none := by
  induction fuel generalizing n f p with
  | zero =>
    have hn : n = 0 := by simp at fit; omega
    simp [hn, loop, product_zero, small]
  | succ fuel ih =>
    by_cases hn : n = 0
    · simp [hn, loop, product_zero, small]
    rw [loop, ite_eq_right hn, product_step hn]
    have sq := Nat.le_trans hf (growing f f hf hf).1
    have next := Nat.le_trans hp (keep n f p hf hp)
    have rest := lower (n / 2) (mul f f) (selected n f p) sq next
    by_cases high : cap < selected n f p
    · have odd : n % 2 = 1 := by
        apply Classical.byContradiction
        intro even
        rw [selected, ite_eq_right even] at high
        omega
      have reject := Nat.not_le_of_lt (Nat.lt_of_lt_of_le high rest.1)
      simp only [odd, high, and_self, ite_true, reject, ite_false]
    have ok : selected n f p ≤ cap := Nat.le_of_not_gt high
    by_cases done : n / 2 = 0
    · simp only [high, and_false, ite_false, done, ite_true, product_zero, ok]
    by_cases large : cap < mul f f
    · have reject := Nat.not_le_of_lt (Nat.lt_of_lt_of_le large (rest.2 done))
      simp only [high, and_false, ite_false, done, large, ite_true, reject]
    rw [Nat.pow_succ] at fit
    simp only [high, and_false, ite_false, done, large]
    exact ih _ _ _ (by omega) sq next ok

theorem covers (id : Int) :
    (-200_000 ≤ id ∧ id ≤ 200_000) ↔ id.natAbs ≤ 200_000 := by omega

theorem sufficient (id : Int) (valid : -200_000 ≤ id ∧ id ≤ 200_000) :
    id.natAbs < 2 ^ 18 := by
  have h := (covers id).mp valid
  omega

def valid (id step : Int) : Prop :=
  -200_000 ≤ id ∧ id ≤ 200_000 ∧ 0 < step ∧ step ≤ 100_000

instance (id step : Int) : Decidable (valid id step) := by unfold valid; infer_instance

def power (id step : Int) := product id.natAbs (factor step.toNat) scale

def price (id step : Int) : Option Nat :=
  if valid id step then
    (loop 18 id.natAbs (factor step.toNat) scale).map fun r =>
      if id < 0 then inverse r.1 else r.1
  else none

theorem valid_power {id step : Int} (ok : valid id step) :
    scale ≤ power id step ∧ (id ≠ 0 → scale < power id step) := by
  obtain ⟨_, _, pos, bound⟩ := ok
  have init := (initial_bounds (step := step.toNat) (by omega) (by omega)).1
  have h := lower id.natAbs (factor step.toNat) scale (Nat.le_of_lt init) (Nat.le_refl _)
  exact ⟨h.1, fun hn => Nat.lt_of_lt_of_le init (h.2 (by omega))⟩

theorem eighteen {id step : Int} (ok : valid id step) :
    loop 18 id.natAbs (factor step.toNat) scale =
      if power id step ≤ cap then some (power id step, 0) else none := by
  obtain ⟨lo, hi, pos, bound⟩ := ok
  have init := (initial_bounds (step := step.toNat) (by omega) (by omega)).1
  exact loop_spec 18 _ _ _ (sufficient id ⟨lo, hi⟩)
    (Nat.le_of_lt init) (Nat.le_refl _) (by decide)

theorem success_iff (id step : Int) (result : Nat) :
    price id step = some result ↔
      valid id step ∧ power id step ≤ cap ∧
      result = (if id < 0 then inverse (power id step) else power id step) := by
  unfold price
  by_cases ok : valid id step
  · rw [ite_eq_left ok, eighteen ok]
    by_cases within : power id step ≤ cap <;> simp [ok, within, eq_comm]
  · simp [ok]

theorem rejected_iff (id step : Int) :
    price id step = none ↔ ¬ valid id step ∨ cap < power id step := by
  by_cases ok : valid id step
  · rw [price, ite_eq_left ok, eighteen ok]
    by_cases within : power id step ≤ cap <;> simp [ok, within] <;> omega
  · simp [price, ok]

/-! ## Price bounds and signs -/

def minimum : Nat := scale / 20_000

theorem reciprocal_bounds {x : Nat} (large : scale < x) (small : x ≤ cap) :
    minimum ≤ inverse x ∧ inverse x < scale := by
  have pos := Nat.lt_trans scale_pos large
  unfold inverse
  refine ⟨(Nat.le_div_iff_mul_le pos).mpr ?_, (Nat.div_lt_iff_lt_mul pos).mpr ?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_left minimum small) (by decide)
  · exact Nat.mul_lt_mul_of_pos_left large scale_pos

theorem central {step : Int} (validStep : 0 < step ∧ step ≤ 100_000) :
    price 0 step = some scale := by
  rw [success_iff]
  have exactPower : power 0 step = scale := product_zero _ _
  rw [exactPower, ite_eq_right (Int.lt_irrefl _)]
  exact ⟨⟨by decide, by decide, validStep⟩, by decide, rfl⟩

/-- Every admitted price is between 0.00005 and 20,000, and its side of
    one is exactly the sign of the bin ID. -/
theorem range {id step : Int} {result : Nat} (ok : price id step = some result) :
    0 < result ∧ minimum ≤ result ∧ result ≤ cap ∧
    (result < scale ↔ id < 0) ∧ (result = scale ↔ id = 0) ∧ (scale < result ↔ 0 < id) := by
  obtain ⟨validInput, small, eq⟩ := (success_iff _ _ _).mp ok
  have low : 0 < minimum := by decide
  have gap : minimum < scale := by decide
  have high : scale < cap := by decide
  have strict := (valid_power validInput).2
  by_cases zero : id = 0
  · subst id
    have mid := central (step := step) validInput.2.2
    rw [mid] at ok
    injection ok
    omega
  specialize strict zero
  split at eq
  · obtain ⟨l, h⟩ := reciprocal_bounds strict small
    omega
  · omega

/-- Admission is symmetric. At opposite bins, one price is the exact
    scale-28 floor of the reciprocal of the other. -/
theorem opposite {id step : Int} {x : Nat} (positive : 0 < id) (ok : price id step = some x) :
    price (-id) step = some (inverse x) ∧
    inverse x * x ≤ scale * scale ∧ scale * scale < (inverse x + 1) * x := by
  obtain ⟨validInput, small, eq⟩ := (success_iff _ _ _).mp ok
  rw [ite_eq_right (by omega : ¬ id < 0)] at eq
  refine ⟨?_, inverse_floor x (range ok).1⟩
  have other : power (-id) step = power id step := by simp [power]
  rw [success_iff, other, ite_eq_left (by omega : -id < 0), eq]
  unfold valid at *
  exact ⟨by omega, small, rfl⟩

/-- The allowed range really uses the eighteenth bit. Both endpoints are
    reachable. At the largest step the cap can still reject an in-range ID. -/
theorem boundaries :
    2 ^ 17 ≤ (200_000 : Nat) ∧
    (price 200_000 1).isSome = true ∧ (price (-200_000) 1).isSome = true ∧
    (price 103 100_000).isSome = true ∧ price 104 100_000 = none ∧
    price (-2) 100_000 = some 8264462809917355371900826446 := by
  decide

end SoraSwap.BinPrice
