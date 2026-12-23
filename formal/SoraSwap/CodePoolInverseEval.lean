/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolInverseTable
import SoraSwap.SwapArithmetic

/-!
Evaluate the arithmetic and the three extracted private helper programs.
All quantities and prices are in 10⁻²⁸ units. Integer input and output
scales determine the quantum of the destination. The ceiling operation
is applied to the quotient in destination ticks before re-expanding it.
The multiplier uses exact division, checked for zero remainder.
-/
namespace SoraSwap.CodePoolInverse
open CodeImage (File)
open CodeQuoteIR (Shape Expr)
open SwapArithmetic (Config Snapshot)
open SwapArithmetic.Projection (inputTick outputTick)

abbrev Call := Nat → List Nat → Option Nat
abbrev Table := Nat → Nat

def read (args : List Nat) (t : Table) : Expr → Nat
  | .arg i => args[i]?.getD 0
  | .num n => n
  | .result pc 0 => t pc
  | .sub a b => read args t a - read args t b
  | _ => 0

def tick (digits : Nat) := 10 ^ (28 - digits)

def round (up : Bool) (a b d u : Nat) : Option Nat :=
  if 0 < d then
    some (if up then Pricing.up (a * b) (u * d) * u else Pricing.down (a * b) d u)
  else none

def exactRatio (a b : Nat) :=
  if 0 < b ∧ unit * a % b = 0 then some (unit * a / b) else none

def Op.eval (call : Call) (args : List Nat) (t : Table) : Op → Option Nat
  | .ratio num den => exactRatio (read args t num) (read args t den)
  | .rounded up a b d digits =>
    round up (read args t a) (read args t b) (read args t d) (tick (read args t digits))
  | .call dst xs => call dst (xs.map (read args t))

def Program.eval (call : Call) (args : List Nat) : Program → Table → Option (List Nat)
  | .done xs,t => some (xs.map (read args t))
  | .bind pc op next,t => do
    let x ← op.eval call args t
    next.eval call args (fun k => if k = pc then x else t k)
  | .choose a b yes no,t =>
    if read args t a ≤ read args t b then yes.eval call args t else no.eval call args t

def single : List Nat → Option Nat
  | [v] => some v
  | _ => none

def pair : List Nat → Option (Nat × Nat)
  | [u,v] => some (u,v)
  | _ => none

def applyHelper (f : File) (s : Shape) (call : Call) (args : List Nat) := do
  let prog ← helper f s
  single (← prog.eval call args (fun _ => 0))

def noCall : Call := fun _ _ => none

def feeCall (f : File) : Call
  | 3025, [fee] => applyHelper f multiplier noCall [fee]
  | _,_ => none

def dispatch (f : File) : Call
  | 2991, [gross,fee] => applyHelper f adjustment (feeCall f) [gross,fee]
  | 3731, [a,b] => applyHelper f minimum noCall [a,b]
  | pc,args => feeCall f pc args

def inputScale (c : Config) :=
  ((if c.baseInput then c.baseScale else c.quoteScale).getD 28).val

def outputScale (c : Config) :=
  ((if c.baseInput then c.quoteScale else c.baseScale).getD 28).val

def inputs (c : Config) (b : Snapshot) (limit payable : Nat) :=
  [limit,payable,b.price,if c.baseInput then 1 else 0,c.fee,inputScale c,outputScale c]

def run (f : File) (c : Config) (b : Snapshot) (available : Nat) := do
  let prog ← inverse f c.baseInput
  single (← prog.eval noCall (inputs c b 0 available) (fun _ => 0))

def runFill (f : File) (c : Config) (b : Snapshot) (limit payable : Nat) := do
  let prog ← fragment f c.baseInput
  pair (← prog.eval (dispatch f) (inputs c b limit payable) (fun _ => 0))

variable {f : File}

theorem ratio (c : Config) :
    exactRatio (1000000 - c.fee) 1000000 = some (SwapArithmetic.Projection.multiplier c) := by
  have h := (SwapArithmetic.exact_multiplier c).1
  change _ = (1000000 - c.fee) * unit at h
  rw [exactRatio,Nat.mul_comm unit,← h,Nat.mul_mod_left,Nat.mul_div_cancel _ (by decide)]
  rfl

theorem fee (ok : Checked f) (c : Config) :
    feeCall f 3025 [c.fee] = some (SwapArithmetic.Projection.multiplier c) := by
  rw [feeCall,applyHelper,ok.rate]
  simp [keep,Program.eval,Op.eval,read,ratio,single]

theorem adjustmentValue (gross rate : Nat) :
    round false gross rate unit (tick 28) = some (gross * rate / unit) := by
  simp [round,tick,unit,Pricing.down]

theorem applyNet (cb : Call) (gross feePips rate : Nat)
    (known : cb 3025 [feePips] = some rate) :
    adjusted.eval cb [gross,feePips] (fun _ => 0) = some [gross * rate / unit] := by
  change ((cb 3025 [feePips]).bind fun y =>
    (round false gross y unit (tick 28)).bind (fun v => some [v])) = _
  rw [known,Option.bind_some,adjustmentValue,Option.bind_some]

theorem returns {s : Shape} {p : Program} {cb : Call} {args : List Nat} {r : Nat}
    (h : helper f s = some p) (value : p.eval cb args (fun _ => 0) = some [r]) :
    applyHelper f s cb args = some r := by
  rw [applyHelper,h,Option.bind_eq_bind,Option.bind_some,value]
  rfl

theorem net (ok : Checked f) (c : Config) (gross : Nat) :
    dispatch f 2991 [gross,c.fee] = some (SwapArithmetic.Projection.adjusted c gross) := by
  rw [dispatch]
  exact returns ok.net (applyNet _ gross _ _ (fee ok c))

theorem least (ok : Checked f) (a b : Nat) : dispatch f 3731 [a,b] = some (min a b) := by
  rw [dispatch,applyHelper,ok.least]
  by_cases h : a ≤ b
  · simp [smaller,Program.eval,read,h,single,Nat.min_eq_left h]
  · simp [smaller,Program.eval,read,h,single,Nat.min_eq_right (Nat.le_of_not_ge h)]

end SoraSwap.CodePoolInverse
