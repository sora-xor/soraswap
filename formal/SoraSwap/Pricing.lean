import Std

/-!
Exact rational arithmetic in nonnegative integer units. All quantities that
are combined are expressed at the same precision. A tick is the number of
those units in one indivisible unit of the asset. See the correspondence and
assumptions in README.md.
-/
namespace SoraSwap.Pricing

/-- Floor a nonnegative rational x/d at the requested asset precision. -/
def down (x d tick : Nat) := x / (tick * d) * tick

theorem floor_spec (x d t : Nat) (hd : 0 < d) (ht : 0 < t) :
    down x d t * d ≤ x ∧ x < (down x d t + t) * d ∧ t ∣ down x d t := by
  unfold down
  refine ⟨by rw [Nat.mul_assoc]; exact Nat.div_mul_le_self _ _, ?_, Nat.dvd_mul_left _ _⟩
  rw [Nat.add_mul, Nat.mul_assoc]
  have h := Nat.mod_lt x (Nat.mul_pos ht hd)
  have e := Nat.div_add_mod x (t * d)
  rw [Nat.mul_comm (t * d)] at e
  omega

theorem proportional_bound {n d t : Nat} (x : Nat) (h : n ≤ d) (hd : 0 < d) (ht : 0 < t) :
    down (x * n) d t ≤ x := by
  have le := Nat.le_trans (floor_spec (x * n) d t hd ht).1 (Nat.mul_le_mul_left x h)
  exact Nat.le_of_mul_le_mul_right le hd

/-- N3X, intents and referral split a gross amount into a fee (or direct
    share) and a residual. Both portions are representable when the input is. -/
theorem split_bps (amount bps tick : Nat) (range : bps ≤ 10000)
    (ht : 0 < tick) (exactInput : tick ∣ amount) :
    let fee := down (amount * bps) 10000 tick
    fee ≤ amount ∧ (amount - fee) + fee = amount ∧ tick ∣ fee ∧ tick ∣ (amount - fee) := by
  have le := proportional_bound amount range (by decide) ht
  have dv := (floor_spec (amount * bps) 10000 tick (by decide) ht).2.2
  exact ⟨le, Nat.sub_add_cancel le, dv, Nat.dvd_sub exactInput dv⟩

/-- Floor only after summing the three net contributions as in mint_terms. -/
theorem mint_backed (supply basket n₁ n₂ n₃ t : Nat)
    (backed : supply ≤ basket) (ht : 0 < t) :
    let net := n₁ + n₂ + n₃
    supply + down net 1 t ≤ basket + net := by
  have le := (floor_spec (n₁ + n₂ + n₃) 1 t (by decide) ht).1
  simp only [Nat.mul_one] at le
  exact Nat.add_le_add backed le

/-- Each leg is floored at its own scale. Redeem fees stay in custody
    separately. The remaining basket still covers the unburned supply. -/
theorem redeem_backed (a b c supply burn ta tb tc : Nat)
    (backed : supply ≤ a + b + c) (positive : supply > 0) (valid : burn ≤ supply)
    (ha : ta > 0) (hb : tb > 0) (hc : tc > 0) :
    let ga := down (a * burn) supply ta
    let gb := down (b * burn) supply tb
    let gc := down (c * burn) supply tc
    ga ≤ a ∧ gb ≤ b ∧ gc ≤ c ∧ supply - burn ≤ (a - ga) + (b - gb) + (c - gc) := by
  dsimp only
  have la := proportional_bound a valid positive ha
  have lb := proportional_bound b valid positive hb
  have lc := proportional_bound c valid positive hc
  refine ⟨la, lb, lc, Nat.le_of_mul_le_mul_right ?_ positive⟩
  have sa := (floor_spec (a * burn) supply ta positive ha).1
  have sb := (floor_spec (b * burn) supply tb positive hb).1
  have sc := (floor_spec (c * burn) supply tc positive hc).1
  have remaining := Nat.mul_le_mul_right (supply - burn) backed
  rw [Nat.mul_sub, Nat.mul_sub, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul] at remaining
  rw [Nat.mul_comm (supply - burn), Nat.mul_sub, Nat.add_mul, Nat.add_mul,
    Nat.sub_mul, Nat.sub_mul, Nat.sub_mul]
  have ea := Nat.mul_le_mul_right supply la
  have eb := Nat.mul_le_mul_right supply lb
  have ec := Nat.mul_le_mul_right supply lc
  have ev := Nat.mul_le_mul_left supply valid
  have er := Nat.mul_le_mul_left (a + b + c) valid
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul] at er
  omega

def up (x d : Nat) := (x + d - 1) / d

theorem ceil_iff (x d k : Nat) (hd : d > 0) : up x d ≤ k ↔ x ≤ k * d := by
  unfold up
  rw [Nat.div_le_iff_le_mul hd]
  omega

/-- Gross and output are in whole ticks of the respective asset. Net is in
    units of 10⁻²⁸. Both directions are covered by choosing the price ratio. -/
structure Rate where
  inputTick : Nat
  keepPips : Nat
  priceNum : Nat
  priceDen : Nat
  outputTick : Nat
  ticks : inputTick > 0 ∧ outputTick > 0
  fee : 0 < keepPips ∧ keepPips ≤ 1000000
  price : 0 < priceNum ∧ 0 < priceDen

def net (r : Rate) (gross : Nat) := gross * r.inputTick * r.keepPips / 1000000

def quote (r : Rate) (gross : Nat) :=
  net r gross * r.priceNum / (r.outputTick * r.priceDen)

def required (r : Rate) (output : Nat) :=
  let need := up (output * (r.outputTick * r.priceDen)) r.priceNum
  up (need * 1000000) (r.inputTick * r.keepPips)

/-- The two ceilings in swap_plan compute the *least* input that can pay
    the capped output under the two forward floors. -/
theorem inverse (r : Rate) (output gross : Nat) :
    required r output ≤ gross ↔ output ≤ quote r gross := by
  unfold required quote net
  rw [ceil_iff _ _ _ (Nat.mul_pos r.ticks.1 r.fee.1), ← Nat.mul_assoc gross,
    ← Nat.le_div_iff_mul_le (by decide : 0 < 1000000), ceil_iff _ _ _ r.price.1,
    Nat.le_div_iff_mul_le (Nat.mul_pos r.ticks.2 r.price.2)]

def fill (r : Rate) (limit available : Nat) : Nat × Nat :=
  if available ≤ quote r limit then (min limit (required r available), available)
  else (limit, quote r limit)

theorem fill_spec (r : Rate) (limit available : Nat) :
    let (used, paid) := fill r limit available
    used ≤ limit ∧ paid = min (quote r limit) available ∧ paid ≤ quote r used ∧
      (available ≤ quote r limit → ∀ smaller, smaller < used → quote r smaller < paid) := by
  by_cases h : available ≤ quote r limit
  · have he := (inverse r available limit).mpr h
    simp only [fill, ite_eq_left h, Nat.min_eq_right he, Nat.min_eq_right h]
    exact ⟨he, trivial, (inverse r _ _).mp (Nat.le_refl _),
      fun _ k hk => Nat.lt_of_not_ge fun bad => Nat.not_le_of_lt hk ((inverse r _ _).mpr bad)⟩
  · simp [fill, Nat.min_eq_left (Nat.le_of_not_ge h), h]

/-- In a bin with spendable output, the fee pot plus input reserve grows by
    the exact debit and the output reserve never crosses the configured floor. -/
theorem reserves (r : Rate) (limit ri ro minimum pot : Nat) (h : minimum ≤ ro) :
    let (used, paid) := fill r limit ((ro - minimum) / r.outputTick)
    let fee := used * r.inputTick - net r used
    ri + net r used + (pot + fee) = ri + pot + used * r.inputTick ∧
    minimum ≤ ro - paid * r.outputTick ∧
    ro - paid * r.outputTick + paid * r.outputTick = ro := by
  have net_le (used : Nat) : net r used ≤ used * r.inputTick := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm 1000000]
    exact Nat.mul_le_mul_left _ r.fee.2
  have hf := fill_spec r limit ((ro - minimum) / r.outputTick)
  cases eq : fill r limit ((ro - minimum) / r.outputTick) with
  | mk used paid =>
    rw [eq] at hf
    have cap := Nat.le_trans (Nat.le_of_eq hf.2.1) (Nat.min_le_right _ _)
    have out := (Nat.le_div_iff_mul_le r.ticks.2).mp cap
    specialize net_le used
    dsimp only
    omega

end SoraSwap.Pricing
