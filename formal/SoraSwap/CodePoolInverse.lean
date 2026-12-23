/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolInverseEval
import SoraSwap.RouteBinQuote

/-!
At PC 7634 the caller has already formed the limit and payable output.
Use its price, direction, two precisions and fee. At PC 7660 the inverse
depends only on payable, price and direction. The numeric boundary is
that of SwapArithmetic, including representability, host rounding and
successful execution of the indicated operations.
-/
namespace SoraSwap.CodePoolInverse
open CodeImage (File)
open SwapArithmetic (Config Snapshot)
open SwapArithmetic.Projection (inputTick outputTick netNeeded grossNeeded output)

variable {f : File}

theorem unitPos : 0 < unit := by decide

theorem roundedUp (a m d : Nat) (pos : 0 < d) :
    round true a m d (tick 28) = some (Pricing.up (a * m) d) := by
  simp [round,tick,pos]

theorem refines (ok : check f = true) (c : Config) (b : Snapshot) (available : Nat) :
    run f c b available = some (netNeeded c b available) := by
  rw [run,(checked ok).price]
  cases dir : c.baseInput <;>
    simp [needed,invert,Program.eval,Op.eval,inputs,read,roundedUp _ _ _ unitPos,
      roundedUp _ _ _ b.positive,single,netNeeded,dir] <;> rfl

theorem byRate (c : Config) (b : Snapshot) (y : Nat) :
    round true (netNeeded c b y) unit (SwapArithmetic.Projection.multiplier c)
      (tick (inputScale c)) = some (grossNeeded c b y) := by
  rw [round,ite_eq_left (SwapArithmetic.exact_multiplier c).2.1]
  rfl

theorem chain (cb : Call) (t : Table) (base : Bool) (l y p side fee i o a d r : Nat)
    (first : round true y (if base then unit else p) (if base then p else unit) (tick 28) = some a)
    (rate : cb 3025 [fee] = some d)
    (next : round true a unit d (tick i) = some r)
    (small : cb 3731 [l,r] = some (min l r)) :
    (capped base).eval cb [l,y,p,side,fee,i,o] t = some [min l r,y] := by
  cases base <;> simp only [Bool.false_eq_true,ite_true,ite_false] at first <;>
    simp [capped,invert,Program.eval,Op.eval,read,first,rate,next,small]

theorem byPrice (c : Config) (b : Snapshot) (y : Nat) :
    round true y (if c.baseInput then unit else b.price)
      (if c.baseInput then b.price else unit) (tick 28) = some (netNeeded c b y) := by
  cases dir : c.baseInput <;>
    simp only [netNeeded,dir,Bool.false_eq_true,ite_true,ite_false]
  · exact roundedUp _ _ _ unitPos
  · exact roundedUp _ _ _ b.positive

theorem calculation (ok : Checked f) (c : Config) (b : Snapshot) (l y : Nat) (t : Table) :
    (capped c.baseInput).eval (dispatch f) (inputs c b l y) t =
      some [min l (grossNeeded c b y),y] := by
  have rate : dispatch f 3025 [c.fee] = some (SwapArithmetic.Projection.multiplier c) :=
    fee ok c
  exact chain (dispatch f) t c.baseInput l y b.price (if c.baseInput then 1 else 0) c.fee
    (inputScale c) (outputScale c) _ _ _ (byPrice c b y) rate (byRate c b y) (least ok _ _)

theorem select (cb : Call) (t : Table) (base : Bool) (l y p side fee i o a out r : Nat)
    (adjust : cb 2991 [l,fee] = some a)
    (price : round false a (if base then p else unit) (if base then unit else p) (tick o) = some out)
    (hit : ∀ tab, (capped base).eval cb [l,y,p,side,fee,i,o] tab = some [r,y]) :
    (forward base).eval cb [l,y,p,side,fee,i,o] t =
      if y ≤ out then some [r,y] else some [l,out] := by
  cases base <;> simp only [Bool.false_eq_true,ite_true,ite_false] at price <;>
    simp [forward,Program.eval,Op.eval,read,adjust,price,hit]

theorem byOutput (c : Config) (b : Snapshot) (l : Nat) :
    round false (SwapArithmetic.Projection.adjusted c l) (if c.baseInput then b.price else unit)
      (if c.baseInput then unit else b.price) (tick (outputScale c)) = some (output c b l) := by
  cases dir : c.baseInput <;> simp only [output,dir,Bool.false_eq_true,ite_true,ite_false]
  · rw [round,ite_eq_left b.positive]
    rfl
  · rw [round,ite_eq_left unitPos]
    rfl

theorem selected (ok : Checked f) (c : Config) (b : Snapshot) (l y : Nat) :
    (forward c.baseInput).eval (dispatch f) (inputs c b l y) (fun _ => 0) =
      if y ≤ output c b l then some [min l (grossNeeded c b y),y] else some [l,output c b l] := by
  exact select (dispatch f) _ c.baseInput l y b.price (if c.baseInput then 1 else 0) c.fee
    (inputScale c) (outputScale c) _ _ _ (net ok c l) (byOutput c b l) (calculation ok c b l y)

theorem zeroGross (c : Config) (b : Snapshot) : grossNeeded c b 0 = 0 := by
  have zero (d : Nat) (pos : 0 < d) : Pricing.up 0 d = 0 := by
    exact Nat.eq_zero_of_le_zero ((Pricing.ceil_iff 0 d 0 pos).mpr (Nat.zero_le _))
  have netZero : netNeeded c b 0 = 0 := by
    unfold netNeeded
    split
    · rw [Nat.zero_mul,zero _ b.positive]
    · rw [Nat.zero_mul,zero _ (by decide)]
  have pos := Nat.mul_pos (SwapArithmetic.ticks c).1 (SwapArithmetic.exact_multiplier c).2.1
  rw [grossNeeded,netZero,Nat.zero_mul,zero _ pos,Nat.zero_mul]

/-- Even if the isolated arithmetic block is evaluated with no
    payable liquidity it proposes a zero fill. The enclosing source
    skips that block for an empty bin. -/
theorem fill (ok : check f = true) (c : Config) (b : Snapshot) (limit payable : Nat) :
    runFill f c b limit payable = some (SwapArithmetic.Projection.fill c b limit payable) := by
  have image := checked ok
  rw [runFill,image.calculation,Option.bind_eq_bind,Option.bind_some,selected image,
    SwapArithmetic.Projection.fill]
  by_cases dry : payable = 0
  · subst payable
    rw [ite_eq_left (Nat.zero_le _),zeroGross,Nat.min_zero]
    rfl
  rw [ite_eq_right dry]
  by_cases hit : payable ≤ output c b limit
  · rw [ite_eq_left hit]
    simp [hit,pair]
  · rw [ite_eq_right hit]
    simp [hit,pair]

/-- The supplied limit and payable quantities are computed from the
    caller's snapshot. Their production lies before this fragment. -/
def proposed (file : File) (c : Config) (b : Snapshot) (amount : Nat) :=
  runFill file c b (RouteBinQuote.limit c b amount) (RouteBinQuote.payable c b)

theorem offer (ok : check f = true) (c : Config) (b : Snapshot) (amount : Nat) :
    proposed f c b amount = some (SwapArithmetic.Projection.offer c b amount) := by
  exact fill ok c b _ _

theorem minimumDebit (ok : check f = true) (c : Config) (b : Snapshot) (amount : Nat)
    (aligned : inputTick c ∣ amount) (positive : 0 < RouteBinQuote.payable c b)
    (hit : RouteBinQuote.payable c b ≤ output c b (RouteBinQuote.limit c b amount)) :
    proposed f c b amount =
      some (grossNeeded c b (RouteBinQuote.payable c b),RouteBinQuote.payable c b) ∧
    ∀ less, inputTick c ∣ less → less < grossNeeded c b (RouteBinQuote.payable c b) →
      output c b less < RouteBinQuote.payable c b := by
  obtain ⟨exactCost,small⟩ := RouteBinQuote.capped aligned positive hit
  exact ⟨by rw [offer ok,exactCost],small⟩

end SoraSwap.CodePoolInverse
