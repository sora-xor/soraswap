/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinPriceMachine

/-!
Evaluate the extracted arithmetic in units of 10⁻²⁸. As in BinPrice, the
boundary assumes well-typed argument values, the host numeric operations,
valid frame storage and sufficient execution resources. The caller supplies
id in slot 56 and step in r6 at PC 815. Success is a price in r24 at 1017.
-/
namespace SoraSwap.CodeBinPrice
open CodeImage (File)
open BinPrice (scale)

structure Frame where
  counter : Nat
  exponent : Nat
  base : Nat
  acc : Nat
  deriving DecidableEq, Repr

def I.eval (id step : Int) (s : Frame) : I → Int
  | .lit v => v
  | .id => id
  | .step => step
  | .count => s.counter
  | .remaining => s.exponent
  | .add a b => a.eval id step s + b.eval id step s
  | .sub a b => a.eval id step s - b.eval id step s
  | .half => ↑(s.exponent / 2)
  | .parity => ↑(s.exponent % 2)

def exactRatio (a b : Nat) :=
  let q := scale * a / b
  if 0 < b ∧ b * q = scale * a then some q else none

def D.eval (id step : Int) (s : Frame) : D → Option Nat
  | .lit n => some (scale * n)
  | .factor => some s.base
  | .power => some s.acc
  | .cast a =>
    let v := a.eval id step s
    if 0 ≤ v then some (scale * v.toNat) else none
  | .add a b => do return (← a.eval id step s) + (← b.eval id step s)
  | .exactDiv a b => do exactRatio (← a.eval id step s) (← b.eval id step s)
  | .multiply a b => do return (← a.eval id step s) * (← b.eval id step s) / scale
  | .reciprocal a => do
    let n ← a.eval id step s
    if 0 < n then some (scale * scale / n) else none

def Test.eval (id step : Int) (s : Frame) : Test → Option Bool
  | .eq a b => some (decide (a.eval id step s = b.eval id step s))
  | .lt a b => some (decide (a.eval id step s < b.eval id step s))
  | .le a b => some (decide (a.eval id step s ≤ b.eval id step s))
  | .gt a b => some (decide (a.eval id step s > b.eval id step s))
  | .ge a b => some (decide (a.eval id step s ≥ b.eval id step s))
  | .atMost a b => do return decide ((← a.eval id step s) ≤ (← b.eval id step s))

inductive Outcome where
  | again (frame : Frame)
  | complete (acc n : Nat)
  | result (v : Nat)
  deriving DecidableEq, Repr

def Program.eval (id step : Int) (s : Frame) : Program → Option Outcome
  | .abort _ => none
  | .branch t yes no => do
    if ← t.eval id step s then yes.eval id step s else no.eval id step s
  | .again c n f p => do
    let k := c.eval id step s
    let e := n.eval id step s
    if 0 ≤ k ∧ 0 ≤ e then
      return .again ⟨k.toNat,e.toNat,← f.eval id step s,← p.eval id step s⟩
    else none
  | .complete n p => do
    let e := n.eval id step s
    if 0 ≤ e then return .complete (← p.eval id step s) e.toNat else none
  | .result v => do return .result (← v.eval id step s)

def iterate (id step : Int) (code : Program) : Nat → Frame → Option (Nat × Nat)
  | 0, _ => none
  | fuel+1, s =>
    match code.eval id step s with
    | some (.again next) => iterate id step code fuel next
    | some (.complete p n) => some (p,n)
    | _ => none

/-- Eighteen back edges are possible. The extra visit is needed to
    observe the final counter or exponent guard. -/
def execute (code : Code) (id step : Int) : Option Nat := do
  let .again s ← code.start.eval id step ⟨0,0,0,0⟩ | none
  let (p,n) ← iterate id step code.body 19 s
  let .result v ← code.finish.eval id step ⟨0,n,0,p⟩ | none
  return v

def run (f : File) (id step : Int) := (extract f).bind fun code => execute code id step

theorem exactInitial (n : Nat) :
    exactRatio (scale * 1_000_000 + scale * n) (scale * 1_000_000) =
      some (BinPrice.factor n) := by
  have pos : 0 < scale * 1_000_000 := by decide
  have h : scale * (scale * 1_000_000 + scale * n) =
      scale * 1_000_000 * BinPrice.factor n := by
    rw [← Nat.mul_add, Nat.mul_comm scale (1_000_000 + n), ← BinPrice.initial_exact,
        Nat.mul_comm (BinPrice.factor n), Nat.mul_assoc]
  simp only [exactRatio, h, Nat.mul_div_cancel_left _ pos, pos, and_self, ite_true]

theorem ratioValue (id step : Int) (s : Frame) (lo : 0 < step) (k : Nat) :
    D.eval id step s (.exactDiv (.add (.lit k) (.cast .step)) (.lit k)) =
      exactRatio (scale * k + scale * step.toNat) (scale * k) := by
  simp [D.eval, I.eval, Int.le_of_lt lo]

theorem initialFactor (id step : Int) (s : Frame) (lo : 0 < step) :
    ratio.eval id step s = some (BinPrice.factor step.toNat) := by
  exact (ratioValue id step s lo 1_000_000).trans (exactInitial step.toNat)

theorem initial (id step : Int) (s : Frame) :
    start.eval id step s = if BinPrice.valid id step then
      some (.again ⟨0,id.natAbs,BinPrice.factor step.toNat,scale⟩) else none := by
  simp only [start, Program.eval, Test.eval, I.eval, Option.bind_eq_bind, Option.bind_some]
  simp only [gt_iff_lt,ge_iff_le]
  by_cases lo : 0 < step
  · by_cases hi : step ≤ 100_000
    · by_cases left : -200_000 ≤ id
      · by_cases right : id ≤ 200_000
        · have r := initialFactor id step s lo
          by_cases neg : id < 0
          · have h : (-id).toNat = id.natAbs := by omega
            simp [BinPrice.valid, lo, hi, left, right, neg, r, D.eval, h, show id ≤ 0 by omega]
          · have h : id.toNat = id.natAbs := by omega
            simp [BinPrice.valid, lo, hi, left, right, neg, r, D.eval, h, show 0 ≤ id by omega]
        · simp [BinPrice.valid,lo,hi,left,right]
      · simp [BinPrice.valid,lo,hi,left]
    · simp [BinPrice.valid,lo,hi]
  · simp [BinPrice.valid,lo]

def continued (c n f q : Nat) : Option Outcome :=
  if n / 2 = 0 then some (.again ⟨c+1,0,f,q⟩)
  else if BinPrice.cap < BinPrice.mul f f then none
  else some (.again ⟨c+1,n/2,BinPrice.mul f f,q⟩)

theorem afterBit (id step : Int) (c n f p q : Nat) (acc : D)
    (value : acc.eval id step ⟨c,n,f,p⟩ = some q) :
    (advance acc).eval id step ⟨c,n,f,p⟩ = continued c n f q := by
  simp [advance, Program.eval, Test.eval, I.eval, D.eval, value, continued,
    BinPrice.mul, BinPrice.cap, Nat.mul_comm scale 20_000]
  grind

theorem round (id step : Int) (c n f p : Nat) :
    body.eval id step ⟨c,n,f,p⟩ =
      if c < 18 then
        if n = 0 then some (.complete p 0)
        else
          let q := BinPrice.selected n f p
          if n % 2 = 1 ∧ BinPrice.cap < q then none
          else continued c n f q
      else some (.complete p n) := by
  have even := afterBit id step c n f p p .power rfl
  have odd := afterBit id step c n f p (BinPrice.mul p f) (.multiply .power .factor) rfl
  simp [body, Program.eval, Test.eval, I.eval, D.eval, even, odd, BinPrice.mul, BinPrice.cap,
    BinPrice.selected, Nat.mul_comm scale 20_000]
  grind

theorem zeroExponent (id step : Int) (fuel c f p : Nat) :
    iterate id step body (fuel+1) ⟨c,0,f,p⟩ = some (p,0) := by
  rw [iterate, round]
  simp

theorem loop (id step : Int) (fuel c n f p : Nat) (sum : c + fuel = 18) :
    iterate id step body (fuel+1) ⟨c,n,f,p⟩ = BinPrice.loop fuel n f p := by
  induction fuel generalizing c n f p with
  | zero =>
    have full : ¬c < 18 := by omega
    rw [iterate, round, ite_eq_right full, BinPrice.loop]
  | succ fuel ih =>
    have more : c < 18 := by omega
    rw [iterate, round, ite_eq_left more, BinPrice.loop]
    by_cases done : n = 0
    · subst n
      rfl
    simp only [done, ite_false]
    by_cases reject : n % 2 = 1 ∧ BinPrice.cap < BinPrice.selected n f p
    · rw [ite_eq_left reject, ite_eq_left reject]
    simp only [reject, ite_false, continued]
    by_cases last : n / 2 = 0
    · rw [ite_eq_left last, ite_eq_left last]
      exact zeroExponent id step fuel (c+1) f _
    simp only [last, ite_false]
    by_cases large : BinPrice.cap < BinPrice.mul f f
    · rw [ite_eq_left large, ite_eq_left large]
    rw [ite_eq_right large, ite_eq_right large]
    exact ih (c+1) _ _ _ (by omega)

theorem output (id step : Int) (n p : Nat) (positive : 0 < p) :
    finish.eval id step ⟨0,n,0,p⟩ =
      some (.result (if id < 0 then BinPrice.inverse p else p)) := by
  by_cases neg : id < 0 <;>
    simp [finish, Program.eval, Test.eval, I.eval, D.eval, positive, BinPrice.inverse, neg]

theorem correspondence (id step : Int) : execute expected id step = BinPrice.price id step := by
  simp only [execute, expected, initial, BinPrice.price]
  by_cases ok : BinPrice.valid id step
  · simp only [ok, ite_true, Option.bind_eq_bind, Option.bind_some]
    rw [loop id step 18 0 _ _ _ rfl, BinPrice.eighteen ok]
    have pos := Nat.lt_of_lt_of_le (by decide : 0 < scale) (BinPrice.valid_power ok).1
    by_cases small : BinPrice.power id step ≤ BinPrice.cap
    · simp [small, output id step 0 _ pos]
    · simp [small]
  · simp [ok]

theorem refines {f : File} (ok : check f = true) (id step : Int) :
    run f id step = BinPrice.price id step := by
  rw [run, (checked ok).2.2.2]
  exact correspondence id step

end SoraSwap.CodeBinPrice
