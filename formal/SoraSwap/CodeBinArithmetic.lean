/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinEval

/-!
Close the arithmetic blocks after all guards have passed. The three
symbolic results are the input and output scales and the price in
atomic units. Only these three result slots are observed here.
-/
namespace SoraSwap.CodeBinArithmetic
open CodeBinEval (Host Arguments execute Price args)
open CodeBinTable (rate bounded convert calculation)
open CodeQuoteEval (Table eval tick lt_test le_test)
open CodeQuoteIR (Expr)
open CodeImage (File)

variable {file : File} {e : Host} {a : Arguments} {p : Price} {t : Table}

def keep (a : Arguments) := RouteBinQuote.feeMultiplier a.feePips

theorem retained (nonneg : 0 ≤ a.feePips) :
    eval e.inputs (args a) t rate = keep a := by
  have minus : (1000000 - a.feePips).toNat = 1000000 - a.feePips.toNat := by omega
  change Pricing.down ((1000000 - a.feePips.toNat) * (10^28)) 1000000 1 = _
  simp [keep,RouteBinQuote.feeMultiplier,minus,Pricing.down,SwapArithmetic.Projection.unit]

theorem converted (nonneg : 0 ≤ a.feePips) (base : Bool) (gross : Expr) :
    eval e.inputs (args a) t (convert base gross) =
    RouteBinQuote.convert base (t 815 0) (keep a)
      (eval e.inputs (args a) t gross) (tick (t 794 0)) := by
  have net (x : Nat) : Pricing.down (x * keep a) CodeBinMachine.unit (tick 28) =
      x * keep a / SwapArithmetic.Projection.unit := by
    change _ * 1 = _
    rw [Nat.mul_one]
    rfl
  cases base <;> simp only [convert,Bool.false_eq_true,ite_true,ite_false,eval,retained nonneg,RouteBinQuote.convert,net] <;> rfl

theorem minimum (nonneg : 0 ≤ a.feePips) (base : Bool) (available gross : Expr) :
    execute file p e a (bounded base available gross) t =
      let out := RouteBinQuote.convert base (t 815 0) (keep a)
        (eval e.inputs (args a) t gross) (tick (t 794 0))
      let cap := eval e.inputs (args a) t available
      some (if out < cap then out else cap) := by
  simp only [bounded,execute,eval,lt_test,converted nonneg]
  split <;> rfl

def supply (base : Bool) (a : Arguments) := if base then a.reserveBase else a.reserveQuote
def demand (base : Bool) (a : Arguments) := if base then a.reserveQuote else a.reserveBase
def floorOut (base : Bool) (a : Arguments) := if base then a.minQuote else a.minBase

def payout (a : Arguments) (base : Bool) (price ti tock : Nat) :=
  RouteBinQuote.calculate base price (keep a) a.amount (supply base a) (demand base a)
    (floorOut base a) a.cap ti tock

theorem calculated (nonneg : 0 ≤ a.feePips) (base : Bool) :
    execute file p e a (calculation base) t =
      some (payout a base (t 815 0) (tick (t 768 0)) (tick (t 794 0))) := by
  have src : (args a)[if base then 0 else 1]?.getD 0 = supply base a :=
    by cases base <;> rfl
  have dst : (args a)[if base then 1 else 0]?.getD 0 = demand base a :=
    by cases base <;> rfl
  have floor : (args a)[if base then 8 else 7]?.getD 0 = floorOut base a :=
    by cases base <;> rfl
  have q : (args a)[2]?.getD 0 = a.amount := rfl
  have cap : (args a)[9]?.getD 0 = a.cap := rfl
  simp only [calculation,execute,minimum nonneg,src,dst,floor,q,cap,eval,le_test,lt_test,
    payout,RouteBinQuote.calculate,CodeQuoteHelpers.ite_and]
  by_cases dry : demand base a ≤ floorOut base a
  · simp only [dry,ite_true]
  simp only [dry,ite_false]
  by_cases room : 0 < a.cap
  · simp only [room,ite_true]
    split
    · rfl
    · split <;> rfl
  · simp only [room,ite_false]

end SoraSwap.CodeBinArithmetic
