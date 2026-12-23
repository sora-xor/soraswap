/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SwapArithmetic

/-!
Source projection of dlmm_router.quote_bin. Quantities and prices count
10⁻²⁸ units. Both asset-definition queries are pure in this model. An
absent definition fails, while an absent numeric scale defaults to 28.
Assume representable operations with the indicated exact ratio and floor
rounding. The bin price must agree with the pool snapshot. The caller
supplies reserves, fees, floors and cap. No claim about live liquidity,
bin traversal, price impact, VM execution or a multi-bin trade follows.
-/
namespace SoraSwap.RouteBinQuote
open SwapArithmetic (Config Snapshot ticks)
open SwapArithmetic.Projection

structure Query where
  reserveBase : Nat
  reserveQuote : Nat
  amount : Nat
  feePips : Int
  binId : Int
  binStep : Int
  inputIsBase : Int
  minBase : Nat
  minQuote : Nat
  cap : Nat
  baseAsset : Option (Option (Fin 29))
  quoteAsset : Option (Option (Fin 29))

def feeMultiplier (pips : Int) := (1000000 - pips).toNat * unit / 1000000

def convert (base : Bool) (price keep gross outputUnit : Nat) :=
  let net := gross * keep / unit
  if base then Pricing.down (net * price) unit outputUnit
  else Pricing.down (net * unit) price outputUnit

def calculate (base : Bool) (price keep amount reserveIn reserveOut minimum cap
    inputUnit outputUnit : Nat) :=
  if reserveOut ≤ minimum then 0 else
  let payable := Pricing.down (reserveOut - minimum) 1 outputUnit
  if 0 < cap ∧ cap ≤ reserveIn then 0 else
  let gross := if 0 < cap then
      let room := Pricing.down (cap - reserveIn) 1 inputUnit
      if room < amount then room else amount
    else amount
  let out := convert base price keep gross outputUnit
  if out < payable then out else payable

def quoteBin (q : Query) : Option Nat := do
  guard (0 < q.amount ∧ (q.inputIsBase = 0 ∨ q.inputIsBase = 1))
  let base := decide (q.inputIsBase = 1)
  let baseScale ← q.baseAsset
  let quoteScale ← q.quoteAsset
  let ti := tick (if base then baseScale else quoteScale)
  let tock := tick (if base then quoteScale else baseScale)
  guard (Pricing.down q.amount 1 ti = q.amount)
  let price ← BinPrice.price q.binId q.binStep
  guard (0 ≤ q.feePips ∧ q.feePips < 1000000)
  return calculate base price (feeMultiplier q.feePips) q.amount
    (if base then q.reserveBase else q.reserveQuote)
    (if base then q.reserveQuote else q.reserveBase)
    (if base then q.minQuote else q.minBase) q.cap ti tock

def request (c : Config) (b : Snapshot) (id step : Int) (amount : Nat) : Query :=
  ⟨b.base,b.quoteReserve,amount,c.fee,id,step,if c.baseInput then 1 else 0,
    c.minBase,c.minQuote,c.liquidityCap,some c.baseScale,some c.quoteScale⟩

def limit (c : Config) (b : Snapshot) (amount : Nat) :=
  if 0 < c.liquidityCap then min amount (available c.liquidityCap (reserveIn c b) (inputTick c))
  else amount

def payable (c : Config) (b : Snapshot) := available (reserveOut c b) (floorOut c) (outputTick c)

theorem fee_exact (c : Config) : feeMultiplier c.fee = multiplier c := by
  have h : (1000000 - (c.fee : Int)).toNat = 1000000 - c.fee := by omega
  rw [feeMultiplier,h,← (SwapArithmetic.exact_multiplier c).1,Nat.mul_div_cancel _ (by decide)]

theorem aligned (c : Config) (amount : Nat) :
    Pricing.down amount 1 (inputTick c) = amount ↔ inputTick c ∣ amount := by
  constructor
  · intro h
    rw [← h]
    exact (Pricing.floor_spec _ _ _ (by decide) (ticks c).1).2.2
  · intro h
    simp [Pricing.down,Nat.div_mul_cancel h]

theorem output_zero (c : Config) (b : Snapshot) : output c b 0 = 0 := by
  simp [output,adjusted,Pricing.down]

theorem offer_paid (c : Config) (b : Snapshot) (amount : Nat) :
    (offer c b amount).2 = min (output c b (limit c b amount)) (payable c b) := by
  change (fill c b (limit c b amount) (payable c b)).2 = _
  unfold fill
  split
  · simp_all
  · dsimp only
    split
    · exact (Nat.min_eq_right (by assumption)).symm
    · exact (Nat.min_eq_left (by omega)).symm

theorem calculate_eq (c : Config) (b : Snapshot) (amount : Nat) :
    calculate c.baseInput b.price (feeMultiplier c.fee) amount (reserveIn c b) (reserveOut c b)
      (floorOut c) c.liquidityCap (inputTick c) (outputTick c) = (offer c b amount).2 := by
  rw [fee_exact,offer_paid]
  by_cases dry : reserveOut c b ≤ floorOut c
  · simp [calculate,dry,payable,available]
  by_cases blocked : 0 < c.liquidityCap ∧ c.liquidityCap ≤ reserveIn c b
  · simp [calculate,dry,blocked,limit,available,output_zero]
  have gross :
      (if 0 < c.liquidityCap then
        let room := Pricing.down (c.liquidityCap - reserveIn c b) 1 (inputTick c)
        if room < amount then room else amount
      else amount) = limit c b amount := by
    by_cases cap : 0 < c.liquidityCap
    · have h : ¬ c.liquidityCap ≤ reserveIn c b := fun e => blocked ⟨cap,e⟩
      simp only [limit,cap,ite_true,available,h,ite_false]
      split <;> omega
    · simp [limit,cap]
  simp only [calculate,dry,blocked,ite_false,gross,payable,available]
  change (if output c b (limit c b amount) < _ then output c b (limit c b amount) else _) = _
  split <;> omega

variable {c : Config} {b : Snapshot} {id step : Int} {amount paid : Nat}

/-- The result is the paid component of an offer, including zero and
    reserve-capped quotes. No assumption of a full fill is needed. -/
theorem projection (price : BinPrice.price id step = some b.price) (c : Config) (amount : Nat) :
    quoteBin (request c b id step amount) =
      if 0 < amount ∧ inputTick c ∣ amount then some (offer c b amount).2 else none := by
  have valid : (if c.baseInput then (1 : Int) else 0) = 0 ∨
      (if c.baseInput then (1 : Int) else 0) = 1 := by split <;> simp
  have fee : 0 ≤ (c.fee : Int) ∧ (c.fee : Int) < 1000000 := by have := c.valid; omega
  simp only [← calculate_eq,← aligned]
  simp only [quoteBin,request,valid,price,fee,and_true,guard,ite_true,
    Option.bind_eq_bind,Option.bind_some,reserveIn,reserveOut,floorOut,inputTick,outputTick]
  repeat' split
  all_goals first | rfl | contradiction | simp_all

theorem decode {q : Query} (ok : quoteBin q = some paid) :
    ∃ c b, request c b q.binId q.binStep q.amount = q ∧
      BinPrice.price q.binId q.binStep = some b.price := by
  simp [quoteBin,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,dir⟩,base,hb,quote,hq,_,p,hp,fee,_⟩ := ok
  refine ⟨⟨decide (q.inputIsBase = 1),base,quote,q.minBase,q.minQuote,q.cap,q.feePips.toNat,
    by omega⟩,⟨p,(BinPrice.range hp).1,q.reserveBase,q.reserveQuote⟩,?_,hp⟩
  have side : (if decide (q.inputIsBase = 1) then (1 : Int) else 0) = q.inputIsBase := by
    split <;> simp_all
  simp only [request,side,Int.toNat_of_nonneg fee.1,← hb,← hq]

/-- Characterize success even on raw, unvalidated inputs. Negative fees,
    invalid directions, invalid prices, unreadable assets, zero amounts
    and amounts with excess input precision cannot yield a quote. -/
theorem exact (q : Query) (out : Nat) :
    quoteBin q = some out ↔
      ∃ c b, request c b q.binId q.binStep q.amount = q ∧
        BinPrice.price q.binId q.binStep = some b.price ∧
        0 < q.amount ∧ inputTick c ∣ q.amount ∧ (offer c b q.amount).2 = out := by
  constructor
  · intro ok
    obtain ⟨c,b,same,price⟩ := decode ok
    have h := projection price c q.amount
    rw [same,ok] at h
    split at h
    · rename_i guard
      exact ⟨c,b,same,price,guard.1,guard.2,(Option.some.inj h).symm⟩
    · contradiction
  · rintro ⟨c,b,same,price,pos,tickSize,eq⟩
    have h := projection price c q.amount
    rw [same,ite_eq_left ⟨pos,tickSize⟩,eq] at h
    exact h

theorem quoted_iff (price : BinPrice.price id step = some b.price) :
    quoteBin (request c b id step amount) = some paid ↔
      0 < amount ∧ inputTick c ∣ amount ∧ (offer c b amount).2 = paid := by
  rw [projection price]
  split <;> simp_all

theorem available_aligned (reserve minimum t : Nat) :
    t ∣ available reserve minimum t := by
  unfold available
  split
  · exact Nat.dvd_zero _
  · exact Nat.dvd_mul_left _ _

theorem limit_aligned (c : Config) (b : Snapshot) (amount : Nat)
    (h : inputTick c ∣ amount) : inputTick c ∣ limit c b amount := by
  unfold limit
  split
  · rw [Nat.min_def]
    split
    · exact h
    · exact available_aligned ..
  · exact h

/-- Equality counts as a cap hit. The charged amount may be strictly less
    than the amount used for the forward calculation. -/
theorem capped (alignedInput : inputTick c ∣ amount)
    (positive : 0 < payable c b)
    (hit : payable c b ≤ output c b (limit c b amount)) :
    offer c b amount = (grossNeeded c b (payable c b),payable c b) ∧
    ∀ smaller, inputTick c ∣ smaller → smaller < grossNeeded c b (payable c b) →
      output c b smaller < payable c b := by
  obtain ⟨g,gross⟩ := limit_aligned c b amount alignedInput
  have whole : outputTick c ∣ payable c b := available_aligned ..
  obtain ⟨y,out⟩ := whole
  rw [Nat.mul_comm] at gross out
  change fill c b (limit c b amount) (payable c b) = _ ∧ _
  rw [gross,out] at hit ⊢
  rw [out] at positive
  exact SwapArithmetic.capped c b g y positive hit

theorem below_cap (below : output c b (limit c b amount) < payable c b) :
    offer c b amount = (limit c b amount,output c b (limit c b amount)) := by
  change fill c b (limit c b amount) (payable c b) = _
  simp [fill,Nat.ne_of_gt (Nat.zero_lt_of_lt below),Nat.not_le_of_lt below]

def grossOffered (c : Config) (b : Snapshot) (amount : Nat) := (offer c b amount).1

structure Safe (c : Config) (b : Snapshot) (amount paid : Nat) : Prop where
  positive : 0 < amount
  input : inputTick c ∣ amount
  alignedGross : inputTick c ∣ grossOffered c b amount
  payout : outputTick c ∣ paid
  budget : grossOffered c b amount ≤ amount
  funded : paid ≤ output c b (grossOffered c b amount)
  split : adjusted c (grossOffered c b amount) + (grossOffered c b amount - adjusted c (grossOffered c b amount)) =
    grossOffered c b amount
  room : 0 < c.liquidityCap → reserveIn c b + adjusted c (grossOffered c b amount) ≤
    max c.liquidityCap (reserveIn c b)
  floor : min (floorOut c) (reserveOut c b) ≤ reserveOut c b - paid
  conserved : reserveOut c b - paid + paid = reserveOut c b

theorem bounds (price : BinPrice.price id step = some b.price)
    (quoted : quoteBin (request c b id step amount) = some paid) : Safe c b amount paid := by
  obtain ⟨pos,alignedInput,rfl⟩ := (quoted_iff price).mp quoted
  obtain ⟨g,eq⟩ := alignedInput
  rw [Nat.mul_comm] at eq
  subst amount
  obtain ⟨budget,funded,split,room,lower,conserved⟩ := SwapArithmetic.reserve_guard c b g
  refine ⟨pos,Nat.dvd_mul_left _ _,?_,?_,budget,funded,split,room,lower,conserved⟩
  · rw [grossOffered,SwapArithmetic.offer_refines]; exact Nat.dvd_mul_left _ _
  · rw [SwapArithmetic.offer_refines]; exact Nat.dvd_mul_left _ _

theorem Safe.nonzero (h : Safe c b amount paid) (pos : 0 < paid) :
    0 < grossOffered c b amount := by
  have pay := h.funded
  apply Nat.pos_of_ne_zero
  intro zero
  rw [zero,output_zero] at pay
  omega

def Summary (p : Bins.Plan) (amount used paid : Nat) : Prop :=
  p.output = paid ∧ amount - p.remaining = if 0 < paid then used else 0

/-- Expose the final bin with its empty continuation abstracted. This
    keeps reduction of the recursive plan separate from the arithmetic. -/
private theorem one_bin (adjust : Nat → Nat) (rest : Nat → Bins.Plan)
    (empty : ∀ k, rest k = ⟨k,0,0,0⟩) (amount : Nat) (v : Nat × Nat)
    (budget : v.1 ≤ amount) (active : 0 < v.2 → 0 < v.1) :
    Summary (match v with
    | (gross,out) =>
      if gross > 0 ∧ out > 0 then
        let net := adjust gross
        let tail := rest (amount - gross)
        ⟨tail.remaining,out + tail.output,net + tail.reserves,gross - net + tail.fees⟩
      else rest amount) amount v.1 v.2 := by
  cases v with
  | mk a y =>
    change a ≤ amount at budget
    change 0 < y → 0 < a at active
    by_cases pos : 0 < y
    · simp [Summary,empty,pos,active pos,Nat.sub_sub_self budget]
    · simp [Summary,empty,Nat.eq_zero_of_not_pos pos]

/-- The one-bin plan skips zero-output offers, including dust with
    positive gross. The offered gross is debited only for a positive fill. -/
theorem planned (price : BinPrice.price id step = some b.price)
    (quoted : quoteBin (request c b id step amount) = some paid) :
    Summary (plan c [b] amount) amount (grossOffered c b amount) paid := by
  have h := bounds price quoted
  obtain ⟨_,_,rfl⟩ := (quoted_iff price).mp quoted
  rw [plan.eq_2]
  exact one_bin (adjusted c) (plan c []) (plan.eq_1 c) amount _ h.budget h.nonzero

private theorem settle_plan (c : Config) (p : Bins.Plan) (gross amount paid minOut : Nat)
    (full : Bool) (summary : Summary p amount gross paid)
    (size : inputTick c ∣ amount) (positive : 0 < paid → 0 < gross) :
    (let used := amount - p.remaining
     if Pricing.down amount 1 (inputTick c) = amount ∧ used > 0 ∧
         (full = true → used = amount) ∧ p.output ≥ minOut then some (used,p.output) else none) =
    if 0 < paid ∧ (full = true → gross = amount) ∧ minOut ≤ paid
    then some (gross,paid) else none := by
  obtain ⟨out,used⟩ := summary
  by_cases pos : 0 < paid
  · simp [out,used,(aligned c amount).mpr size,pos,positive pos]
  · simp [out,used,pos]

/-- The view checks neither a minimum output nor a full spend.
    These are exactly the extra single-bin settlement tests. -/
theorem settlement (price : BinPrice.price id step = some b.price)
    (quoted : quoteBin (request c b id step amount) = some paid)
    (minOut : Nat) (full : Bool) :
    run c [b] amount minOut full =
      if 0 < paid ∧ (full = true → grossOffered c b amount = amount) ∧ minOut ≤ paid
      then some (grossOffered c b amount,paid) else none := by
  have h := bounds price quoted
  exact settle_plan c _ _ _ _ minOut full (planned price quoted) h.input h.nonzero

theorem settled_iff (price : BinPrice.price id step = some b.price)
    (quoted : quoteBin (request c b id step amount) = some paid)
    (minOut : Nat) (full : Bool) (used result : Nat) :
    run c [b] amount minOut full = some (used,result) ↔
      0 < paid ∧ minOut ≤ paid ∧ used = grossOffered c b amount ∧
      (full = true → used = amount) ∧ result = paid := by
  rw [settlement price quoted]
  split <;> simp_all <;> grind

end SoraSwap.RouteBinQuote
