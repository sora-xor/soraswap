import SoraSwap.Bins
import SoraSwap.BinPrice

/-!
Refine the DLMM pool's raw scale-28 quantities to Pricing's whole input and
output ticks. Use the actual visited prefix of bins after traversal and
impact checks, with a positive cached price at each step. The two assets'
numeric scales are stable, defaulting to 28. Assume representable arithmetic,
the indicated VM rounding and successful lookups. The plan sums the net
reserve deposits and fees, not their subsequent distribution to LPs.
-/
namespace SoraSwap.SwapArithmetic

structure Config where
  baseInput : Bool
  baseScale : Option (Fin 29)
  quoteScale : Option (Fin 29)
  minBase : Nat
  minQuote : Nat
  liquidityCap : Nat
  fee : Nat
  valid : fee < 1000000

structure Snapshot where
  price : Nat
  positive : 0 < price
  base : Nat
  quoteReserve : Nat

namespace Projection

def unit : Nat := 10 ^ 28
def tick (s : Option (Fin 29)) := 10 ^ (28 - (s.getD 28).val)
def inputTick (c : Config) := tick (if c.baseInput then c.baseScale else c.quoteScale)
def outputTick (c : Config) := tick (if c.baseInput then c.quoteScale else c.baseScale)
def reserveIn (c : Config) (b : Snapshot) := if c.baseInput then b.base else b.quoteReserve
def reserveOut (c : Config) (b : Snapshot) := if c.baseInput then b.quoteReserve else b.base
def floorOut (c : Config) := if c.baseInput then c.minQuote else c.minBase

def multiplier (c : Config) := (1000000 - c.fee) * 10 ^ 22
def adjusted (c : Config) (gross : Nat) := gross * multiplier c / unit

def output (c : Config) (b : Snapshot) (gross : Nat) :=
  let net := adjusted c gross
  if c.baseInput then Pricing.down (net * b.price) unit (outputTick c)
  else Pricing.down (net * unit) b.price (outputTick c)

def netNeeded (c : Config) (b : Snapshot) (available : Nat) :=
  if c.baseInput then Pricing.up (available * unit) b.price
  else Pricing.up (available * b.price) unit

def grossNeeded (c : Config) (b : Snapshot) (available : Nat) :=
  Pricing.up (netNeeded c b available * unit) (inputTick c * multiplier c) * inputTick c

def available (reserve floor tickSize : Nat) :=
  if reserve ≤ floor then 0 else Pricing.down (reserve - floor) 1 tickSize

def fill (c : Config) (b : Snapshot) (limit payable : Nat) : Nat × Nat :=
  if payable = 0 then (0, 0) else
    let out := output c b limit
    if out ≥ payable then (min limit (grossNeeded c b payable), payable)
    else (limit, out)

def offer (c : Config) (b : Snapshot) (remaining : Nat) :=
  let payable := available (reserveOut c b) (floorOut c) (outputTick c)
  let limit := if c.liquidityCap > 0 then
    min remaining (available c.liquidityCap (reserveIn c b) (inputTick c)) else remaining
  fill c b limit payable

def plan (c : Config) : List Snapshot → Nat → Bins.Plan
  | [], left => ⟨left, 0, 0, 0⟩
  | b :: bins, left =>
    let (gross, paid) := offer c b left
    if gross > 0 ∧ paid > 0 then
      let net := adjusted c gross
      let tail := plan c bins (left - gross)
      ⟨tail.remaining, paid + tail.output, net + tail.reserves, (gross - net) + tail.fees⟩
    else plan c bins left

def run (c : Config) (bins : List Snapshot) (amount minOut : Nat) (full : Bool) :=
  let p := plan c bins amount
  let used := amount - p.remaining
  if Pricing.down amount 1 (inputTick c) = amount ∧ used > 0 ∧
      (full = true → used = amount) ∧ p.output ≥ minOut then some (used, p.output)
  else none

end Projection

open Projection

theorem ticks (c : Config) : 0 < inputTick c ∧ 0 < outputTick c := by
  constructor <;> exact Nat.pow_pos (by decide)

theorem exact_multiplier (c : Config) :
    multiplier c * 1000000 = (1000000 - c.fee) * unit ∧
    0 < multiplier c ∧ multiplier c ≤ unit := by
  have := c.valid
  constructor
  · rw [multiplier, Nat.mul_assoc]; rfl
  · unfold multiplier unit; omega

def rate (c : Config) (b : Snapshot) : Pricing.Rate where
  inputTick := inputTick c
  outputTick := outputTick c
  keepPips := 1000000 - c.fee
  priceNum := if c.baseInput then b.price else unit
  priceDen := if c.baseInput then unit else b.price
  ticks := ticks c
  fee := ⟨Nat.sub_pos_of_lt c.valid, Nat.sub_le _ _⟩
  price := by cases c.baseInput <;> simp [b.positive, unit]

def bin (c : Config) (b : Snapshot) : Bins.Bin where
  rate := rate c b
  room := if c.liquidityCap > 0 then some ((c.liquidityCap - reserveIn c b) / inputTick c) else none
  available := (reserveOut c b - floorOut c) / outputTick c

private theorem scale_le {t x y : Nat} (pos : 0 < t) :
    x * t ≤ y * t ↔ x ≤ y :=
  ⟨fun h => Nat.le_of_mul_le_mul_right h pos, Nat.mul_le_mul_right _⟩

private theorem scale_eq {t x y : Nat} (pos : 0 < t) :
    x * t = y * t ↔ x = y := by
  rw [Nat.eq_iff_le_and_ge, scale_le pos, scale_le pos, Nat.eq_iff_le_and_ge]

private theorem scale_min (x y t : Nat) :
    min (x * t) (y * t) = min x y * t := by
  rcases Nat.le_total x y with h|h
  · rw [Nat.min_eq_left (Nat.mul_le_mul_right t h), Nat.min_eq_left h]
  · rw [Nat.min_eq_right (Nat.mul_le_mul_right t h), Nat.min_eq_right h]

private theorem scale_up (x d t : Nat) (hd : 0 < d) (ht : 0 < t) :
    Pricing.up (x * t) (d * t) = Pricing.up x d := by
  have le (k : Nat) : Pricing.up (x * t) (d * t) ≤ k ↔ Pricing.up x d ≤ k := by
    rw [Pricing.ceil_iff _ _ _ (Nat.mul_pos hd ht), Pricing.ceil_iff _ _ _ hd,
      ← Nat.mul_assoc, scale_le ht]
  exact Nat.le_antisymm ((le _).mpr (Nat.le_refl _)) ((le _).mp (Nat.le_refl _))

theorem fee_refines (c : Config) (b : Snapshot) (g : Nat) :
    adjusted c (g * inputTick c) = Pricing.net (rate c b) g := by
  unfold adjusted multiplier
  rw [← Nat.mul_assoc]
  exact Nat.mul_div_mul_right _ 1000000 (by decide : 0 < 10 ^ 22)

theorem forward (c : Config) (b : Snapshot) (g : Nat) :
    output c b (g * inputTick c) = Pricing.quote (rate c b) g * outputTick c := by
  unfold output
  rw [fee_refines c b]
  cases h : c.baseInput <;> simp [Pricing.quote, rate, h, Pricing.down]

theorem backward (c : Config) (b : Snapshot) (y : Nat) :
    grossNeeded c b (y * outputTick c) = Pricing.required (rate c b) y * inputTick c := by
  have price : netNeeded c b (y * outputTick c) =
      Pricing.up (y * ((rate c b).outputTick * (rate c b).priceDen)) (rate c b).priceNum := by
    cases h : c.baseInput <;> simp [netNeeded, rate, h, Nat.mul_assoc]
  rw [grossNeeded, price, multiplier, ← Nat.mul_assoc (inputTick c)]
  change Pricing.up (_ * (1000000 * 10 ^ 22)) _ * _ = _
  rw [← Nat.mul_assoc _ 1000000, scale_up _ _ _ (Nat.mul_pos (ticks c).1
    (Nat.sub_pos_of_lt c.valid)) (by decide)]
  rfl

/-- Two inverse ceilings are exactly sufficient and necessary. Both inputs
    are measured in ticks of their respective assets, including mixed scales. -/
theorem least_cost (c : Config) (b : Snapshot) (g y : Nat) :
    grossNeeded c b (y * outputTick c) ≤ g * inputTick c ↔
    y * outputTick c ≤ output c b (g * inputTick c) := by
  rw [backward, forward, scale_le (ticks c).1, scale_le (ticks c).2, Pricing.inverse]

/-- A cap hit, including equality, takes the least tick-aligned gross that
    can cover the payable output. The uncapped case spends the limit. -/
theorem capped (c : Config) (b : Snapshot) (g y : Nat)
    (positive : 0 < y * outputTick c)
    (hit : y * outputTick c ≤ output c b (g * inputTick c)) :
    fill c b (g * inputTick c) (y * outputTick c) =
      (grossNeeded c b (y * outputTick c), y * outputTick c) ∧
    ∀ smaller, inputTick c ∣ smaller → smaller < grossNeeded c b (y * outputTick c) →
      output c b smaller < y * outputTick c := by
  constructor
  · simp [fill, Nat.ne_of_gt positive, hit, Nat.min_eq_right ((least_cost c b g y).mpr hit)]
  · rintro _ ⟨s,rfl⟩ small
    rw [Nat.mul_comm (inputTick c)] at small ⊢
    exact Nat.lt_of_not_ge fun bad => Nat.not_le_of_lt small ((least_cost c b s y).mpr bad)

private theorem available_eq (r m t : Nat) : available r m t = (r - m) / t * t := by
  by_cases h : r ≤ m
  · simp [available, h, Nat.sub_eq_zero_of_le h]
  · simp [available, h, Pricing.down]

private theorem fill_eq (c : Config) (b : Snapshot) (g y : Nat) :
    fill c b (g * inputTick c) (y * outputTick c) =
      let f := Pricing.fill (rate c b) g y
      (f.1 * inputTick c, f.2 * outputTick c) := by
  by_cases zero : y = 0
  · subst y
    have cost : Pricing.required (rate c b) 0 = 0 :=
      Nat.eq_zero_of_le_zero ((Pricing.inverse _ _ _).mpr (Nat.zero_le _))
    simp [fill, Pricing.fill, cost]
  have positive := Nat.mul_pos (Nat.pos_of_ne_zero zero) (ticks c).2
  simp only [fill, Nat.ne_of_gt positive, ite_false, forward, backward, ge_iff_le,
    scale_le (ticks c).2, scale_min, Pricing.fill]
  split <;> rfl

theorem offer_refines (c : Config) (b : Snapshot) (g : Nat) :
    offer c b (g * inputTick c) =
      let f := Bins.offer (bin c b) g
      (f.1 * inputTick c, f.2 * outputTick c) := by
  by_cases cap : c.liquidityCap > 0 <;>
    simp [offer, bin, Bins.offer, cap, available_eq, fill_eq]

/-- A planned one-bin fill never crosses the input cap or output floor
    from a compliant starting reserve. Even if a reserve is already outside
    that range, the corresponding violation cannot increase. -/
theorem reserve_guard (c : Config) (b : Snapshot) (g : Nat) :
    let f := offer c b (g * inputTick c)
    let deposit := adjusted c f.1
    f.1 ≤ g * inputTick c ∧ f.2 ≤ output c b f.1 ∧
    deposit + (f.1 - deposit) = f.1 ∧
    (0 < c.liquidityCap → reserveIn c b + deposit ≤ max c.liquidityCap (reserveIn c b)) ∧
    min (floorOut c) (reserveOut c b) ≤ reserveOut c b - f.2 ∧
    reserveOut c b - f.2 + f.2 = reserveOut c b := by
  have guard := Bins.constraints (bin c b) g
  rw [offer_refines]
  cases e : Bins.offer (bin c b) g with
  | mk used paid =>
    rw [e] at guard
    obtain ⟨budget,room,payable,quoted⟩ := guard
    have out := (Nat.le_div_iff_mul_le (ticks c).2).mp payable
    have lower : adjusted c (used * inputTick c) ≤ used * inputTick c := by
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm unit]
      exact Nat.mul_le_mul_left _ (exact_multiplier c).2.2
    dsimp only
    refine ⟨Nat.mul_le_mul_right _ budget, ?_, by omega, ?_, by omega, by omega⟩
    · rw [forward]
      exact Nat.mul_le_mul_right _ quoted
    · intro cap
      have limit := room ((c.liquidityCap - reserveIn c b) / inputTick c) (by simp [bin, cap])
      have upper := (Nat.le_div_iff_mul_le (ticks c).1).mp limit
      omega

def raw (c : Config) (p : Bins.Plan) : Bins.Plan :=
  ⟨p.remaining * inputTick c, p.output * outputTick c, p.reserves, p.fees⟩

private theorem scaled_positive {x t : Nat} (pos : 0 < t) : 0 < x * t ↔ 0 < x := by
  constructor
  · intro h
    cases x
    · simp at h
    · omega
  · exact (Nat.mul_pos · pos)

/-- Across every visited prefix, the remaining gross and paid output have
    their own tick sizes. Fee and deposit totals retain all 28 places. -/
theorem plan_refines (c : Config) (bs : List Snapshot) (g : Nat) :
    plan c bs (g * inputTick c) = raw c (Bins.plan (bs.map (bin c)) g) := by
  induction bs generalizing g with
  | nil => simp [plan, Bins.plan, raw]
  | cons b bs ih =>
    rw [plan, offer_refines, List.map_cons, Bins.plan]
    cases Bins.offer (bin c b) g with
    | mk used paid =>
      simp only [gt_iff_lt, scaled_positive (ticks c).1, scaled_positive (ticks c).2,
        ← Nat.sub_mul, ih, fee_refines c b]
      split
      · simp [raw, Nat.add_mul, bin, rate]
      · rfl

theorem run_refines (c : Config) (bs : List Snapshot) (g minOut : Nat) (full : Bool) :
    run c bs (g * inputTick c) minOut full =
      let p := Bins.plan (bs.map (bin c)) g
      (Bins.settle p g (Pricing.up minOut (outputTick c)) full).map
        (fun z => (z.1 * inputTick c, z.2 * outputTick c)) := by
  have aligned : Pricing.down (g * inputTick c) 1 (inputTick c) = g * inputTick c := by
    simp [Pricing.down, Nat.div_mul_cancel (Nat.dvd_mul_left (inputTick c) g)]
  simp only [run, plan_refines, raw, ← Nat.sub_mul, aligned, true_and,
    gt_iff_lt, scaled_positive (ticks c).1, scale_eq (ticks c).1, Bins.settle,
    Pricing.ceil_iff _ _ _ (ticks c).2, ge_iff_le]
  split <;> rfl

/-- The raw min_out need not align with the output tick. It is rounded up
    when comparing with the output tick count in Bins.settle. -/
theorem accepted {c : Config} {bs : List Snapshot} {g minOut used paid : Nat} {full : Bool}
    (ok : run c bs g minOut full = some (used,paid)) :
    inputTick c ∣ g ∧ inputTick c ∣ used ∧ outputTick c ∣ paid ∧
    0 < used ∧ used ≤ g ∧ (full = true → used = g) ∧ 0 < paid ∧ minOut ≤ paid ∧
    (plan c bs g).reserves + (plan c bs g).fees = used ∧
    used + (plan c bs g).remaining = g := by
  have exactInput : inputTick c ∣ g := by
    simp only [run] at ok
    split at ok
    · rename_i guards
      have aligned := (Pricing.floor_spec g 1 _ (by decide) (ticks c).1).2.2
      rwa [guards.1] at aligned
    · contradiction
  refine ⟨exactInput, ?_⟩
  obtain ⟨n,eq⟩ := exactInput
  rw [Nat.mul_comm] at eq
  subst g
  rw [run_refines] at ok
  obtain ⟨⟨u,v⟩,receipt,pair⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  have same : ∀ b ∈ bs.map (bin c), b.rate.inputTick = inputTick c := by
    intro b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    rfl
  obtain ⟨pos,limit,complete,positive,slippage,split⟩ := Bins.accepted same receipt
  rw [plan_refines]
  refine ⟨Nat.dvd_mul_left _ _, Nat.dvd_mul_left _ _, Nat.mul_pos pos (ticks c).1,
    Nat.mul_le_mul_right _ limit, fun h => congrArg (· * inputTick c) (complete h),
    Nat.mul_pos positive (ticks c).2, (Pricing.ceil_iff _ _ _ (ticks c).2).mp slippage, split, ?_⟩
  have rem := (Bins.accounts _ n _ same).1
  simp [Bins.settle] at receipt
  change u * inputTick c + (Bins.plan (bs.map (bin c)) n).remaining * inputTick c = n * inputTick c
  rw [← Nat.add_mul, ← receipt.2.1, Nat.sub_add_cancel rem]

/-- In particular the positivity assumption holds for every admitted bin
    price computed by the separately checked fixed-budget algorithm. -/
def Snapshot.ofPrice {id step : Int} {price : Nat} (h : BinPrice.price id step = some price)
    (base quoteReserve : Nat) : Snapshot := ⟨price, (BinPrice.range h).1, base, quoteReserve⟩

end SoraSwap.SwapArithmetic
