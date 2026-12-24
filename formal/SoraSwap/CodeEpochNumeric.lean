/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochCapacity

/-!
Interpret the nonnegative arithmetic fragment of the auction helper
traces and of the close. Quantities count 10⁻²⁸ ledger units. Decimal
operands use exact ratios. The only decimal division evaluated here is
tick / 1,000,000. A difference below zero has no value.
The host model assumes exact conversions and representable results of
successful numeric services, with one rounding at the requested scale.
Unsupported operands, division by zero and unknown results are invalid.
-/
namespace SoraSwap.CodeEpochNumeric
open CodeEpochMachine (Cell Event Frame Result)
open CodeC10Policy (Loaded)
open AuctionSettlement (Epoch Slot)
open AuctionSettlement.Projection (unit numerator denominator whole)

inductive Value where
  | qty (amount : Nat)
  | integer (number : Nat)
  | decimal (num den : Nat)
  | raw (word : Nat)
  | order
  | name (id : Nat)
  | asset (index : Nat)
  | label (index : Nat)
  | invalid
  deriving DecidableEq, Repr

abbrev Scale := Option (Fin 29)
def digits (s : Scale) := (s.getD 28).val
def precision := 10^28

def literal (i : Nat) : Value :=
  match CodeEpochABI.numbers.lookup i with
  | some s =>
    if s.m < 0 ∨ 28 < s.scale then .invalid else
    match s.kind with
    | .integer => if s.scale = 0 then .integer s.m.toNat else .invalid
    | .quantity => .qty (s.m.toNat * 10^(28 - s.scale))
    | .decimal => .decimal s.m.toNat (10^s.scale)
  | none => .invalid

theorem literals {x : Loaded} (ok : CodeEpochImage.Checked x) :
    (∀ p ∈ CodeEpochABI.numbers, CodeC10Literals.numeric x.file p.1 p.2) ∧
    literal 2 = .integer 1 ∧ literal 6 = .integer 0 ∧ literal 12 = .integer 28 ∧
    literal 21 = .integer 2 ∧
    literal 13 = .qty 1 ∧ literal 14 = .decimal 1 1 ∧ literal 34 = .qty 0 ∧
    literal 74 = .decimal 1000000 1 := by
  have checked := ok.data
  simp only [CodeEpochABI.dataOK,Bool.and_eq_true] at checked
  refine ⟨fun p mem => of_decide_eq_true (List.all_eq_true.mp checked.1.2 p mem),?_⟩
  decide +kernel

def unary : Nat → Value → Value
  | 0x10120, .integer n => .decimal n 1
  | 0x10142, .qty q => .decimal q precision
  | _,_ => .invalid

def binary : Nat → Value → Value → Value
  | 0x10125, .decimal n 1, .decimal 1000000 1 => .decimal n 1000000
  | 0x10105, .integer x, .integer y => .integer (x + y)
  | 0x10106, .integer x, .integer y => if y ≤ x then .integer (x - y) else .invalid
  | 0x10107, .integer x, .integer y => .integer (x * y)
  | 0x10108, .integer x, .integer y => if y = 0 then .invalid else .integer (x / y)
  | 0x10143, .qty x, .qty y => .qty (x + y)
  | 0x10144, .qty x, .qty y => if y ≤ x then .qty (x - y) else .invalid
  | _,_,_ => .invalid

/-- Round an exact ratio of ledger units directly to the requested
    quantum. Mode 2 rounds down and mode 3 rounds up. -/
def rounded (n d : Nat) (scale mode : Value) : Value :=
  match scale,mode with
  | .integer s,.raw r =>
    if 28 < s ∨ d = 0 then .invalid else
    let u := 10^(28-s)
    if r = 2 then .qty (n / (d*u) * u)
    else if r = 3 then .qty (Pricing.up n (d*u) * u)
    else .invalid
  | _,_ => .invalid

def divide : Nat → Value → Value → Value → Value → Value
  | 0x10147, .qty q, .decimal n d, s, m =>
    if d = 0 then .invalid else rounded (q*d) n s m
  | _,_,_,_,_ => .invalid

def multiplyDivide : Nat → Value → Value → Value → Value → Value → Value
  | 0x10150, .qty q, .decimal a b, .decimal c d, s, m =>
    if b = 0 ∨ d = 0 then .invalid else rounded (q*a*d) (b*c) s m
  | _,_,_,_,_,_ => .invalid

structure Inputs where
  qty : Value := .invalid
  lot : Value := .invalid
  matched : Value := .invalid
  total : Value := .invalid
  scale : Value := .invalid
  baseScale : Value := .invalid
  quoteScale : Value := .invalid
  tick : Value := .invalid
  side : Value := .invalid
  principal : Value := .invalid

abbrev Replies := Nat → Value
def empty : Replies := fun _ => .invalid

def eval (a : Inputs) (out : Replies) : Cell → Value
  | .lit i => literal i
  | .raw r => .raw r
  | .id => .order
  | .qty => a.qty
  | .lot => a.lot
  | .matched => a.matched
  | .total => a.total
  | .digits => a.scale
  | .baseScale => a.baseScale
  | .quoteScale => a.quoteScale
  | .tick => a.tick
  | .side => a.side
  | .field (.key 64 (.encoded 7 .id)) => a.principal
  | .out site => out site
  | .unary op x => unary op (eval a out x)
  | .binary op x y => binary op (eval a out x) (eval a out y)
  | .div op x y s m => divide op (eval a out x) (eval a out y) (eval a out s) (eval a out m)
  | .mulDiv op x y z s m =>
    multiplyDivide op (eval a out x) (eval a out y) (eval a out z) (eval a out s) (eval a out m)
  | _ => .invalid

def compare : Nat → Value → Value → Option Bool
  | 0x1010a, .integer x, .integer y => some (x == y)
  | 0x1010b, .integer x, .integer y => some (x != y)
  | 0x1010c, .integer x, .integer y => some (decide (x < y))
  | 0x1010d, .integer x, .integer y => some (decide (x ≤ y))
  | 0x1010e, .integer x, .integer y => some (decide (x > y))
  | 0x1010f, .integer x, .integer y => some (decide (x ≥ y))
  | 0x1014a, .qty x, .qty y => some (x == y)
  | 0x1014c, .qty x, .qty y => some (decide (x < y))
  | 0x1014d, .qty x, .qty y => some (decide (x ≤ y))
  | 0x1014e, .qty x, .qty y => some (decide (x > y))
  | 0x1014f, .qty x, .qty y => some (decide (x ≥ y))
  | _,_,_ => none

def test (a : Inputs) (out : Replies) : CodeEpochMachine.Host
  | .test _ op x y => compare op (eval a out x) (eval a out y)
  | _ => none

abbrev Child := Frame → List Value → Value
def leaf : Child := fun _ _ => .invalid

/-- Interpret each recorded call with its actual symbolic operands, in
    order. Only a preceding call at the specified PC supplies an output. -/
def collect (a : Inputs) (call : Child) (out : Replies) : List Event → Replies
  | [] => out
  | .call pc f args :: es =>
    let v := call f (args.map (eval a out))
    collect a call (fun i => if i = pc then v else out i) es
  | _ :: es => collect a call out es

def returned (a : Inputs) (call : Child) : Option Result → Value
  | some ⟨.returned [word],log⟩ => eval a (collect a call empty log) word
  | _ => .invalid

theorem positive (s : Scale) : 0 < unit s :=
  Nat.pow_pos (by decide)
theorem bounded (s : Scale) : ¬28 < digits s :=
  Nat.not_lt.mpr (Nat.le_of_lt_succ (s.getD 28).isLt)

theorem down (s : Scale) (n : Nat) {d : Nat} (pos : 0 < d) :
    rounded n d (.integer (digits s)) (.raw 2) = .qty (n / (d * unit s) * unit s) := by
  simp only [rounded,bounded,Nat.ne_of_gt pos,or_self,ite_false]
  rfl

theorem up (s : Scale) (n : Nat) {d : Nat} (pos : 0 < d) :
    rounded n d (.integer (digits s)) (.raw 3) = .qty (Pricing.up n (d * unit s) * unit s) := by
  simp only [rounded,bounded,Nat.ne_of_gt pos,or_self,ite_false]
  rfl

theorem oneQuantum (s : Scale) :
    divide 0x10147 (.qty 1) (.decimal 1 1) (.integer (digits s)) (.raw 3) = .qty (unit s) := by
  have one : Pricing.up 1 (unit s) = 1 := by
    rw [Pricing.up,show 1 + unit s - 1 = unit s by omega,Nat.div_self (positive s)]
  simp [divide]
  rw [up s _ (by decide),Nat.one_mul,one,Nat.one_mul]

theorem counted (q lot : Nat) (s : Scale) (pos : 0 < lot) :
    divide 0x10147 (.qty (q * unit s)) (.decimal (lot * unit s) precision)
      (.integer 0) (.raw 2) = .qty (q / lot * precision) := by
  have width : 0 < precision := by decide
  have nz := Nat.ne_of_gt (Nat.mul_pos pos (positive s))
  simp only [divide,rounded,Nat.ne_of_gt width,nz,show ¬28 < 0 by decide,or_self,ite_false,
    ite_true,Nat.sub_zero,← show precision = 10^28 from rfl]
  rw [Nat.mul_div_mul_right _ _ width,Nat.mul_div_mul_right _ _ (positive s)]

theorem multiplied (q lot : Nat) (s : Scale) :
    multiplyDivide 0x10150 (.qty (q * precision)) (.decimal (lot * unit s) precision)
      (.decimal 1 1) (.integer 28) (.raw 2) = .qty (q * lot * unit s) := by
  have width : 0 < precision := by decide
  simp [multiplyDivide,rounded,Nat.ne_of_gt width]
  rw [show q * precision * (lot * unit s) = q * lot * unit s * precision by ac_rfl,
    Nat.mul_div_cancel _ width]

theorem apportioned (e : Epoch) (total cap : Nat) (pos : 0 < total) :
    let b := unit e.baseScale
    multiplyDivide 0x10150 (.qty (cap*b)) (.decimal (e.matched*b) precision)
      (.decimal (total*b) precision) (.integer (digits e.baseScale)) (.raw 2) =
      .qty (cap * e.matched / total * b) := by
  have width : 0 < precision := by decide
  have b := positive e.baseScale
  dsimp only
  simp only [multiplyDivide,Nat.ne_of_gt width,or_self,ite_false]
  rw [down e.baseScale _ (Nat.mul_pos width (Nat.mul_pos pos b))]
  let factor := unit e.baseScale * unit e.baseScale * precision
  rw [show cap * unit e.baseScale * (e.matched * unit e.baseScale) * precision =
      cap * e.matched * factor by unfold factor; ac_rfl,
    show precision * (total * unit e.baseScale) * unit e.baseScale =
      total * factor by unfold factor; ac_rfl,
    Nat.mul_div_mul_right _ _ (Nat.mul_pos (Nat.mul_pos b b) width)]

theorem quoted (e : Epoch) (base : Nat) :
    multiplyDivide 0x10150 (.qty (base * unit e.baseScale)) (.decimal e.tick 1000000)
      (.decimal 1 1) (.integer (digits e.quoteScale)) (.raw 2) =
      .qty (base * (unit e.baseScale * e.tick) / denominator e * unit e.quoteScale) := by
  simp [multiplyDivide]
  rw [down e.quoteScale _ (by decide),Nat.mul_assoc,
    Nat.mul_comm 1000000 (unit e.quoteScale)]
  rfl

theorem converted (e : Epoch) (amount : Nat) (pos : 0 < e.tick) :
    divide 0x10147 (.qty (amount * unit e.quoteScale)) (.decimal e.tick 1000000)
      (.integer (digits e.baseScale)) (.raw 2) =
      .qty (amount * denominator e / numerator e * unit e.baseScale) := by
  simp [divide]
  rw [down e.baseScale _ pos,Nat.mul_assoc,Nat.mul_comm e.tick (unit e.baseScale)]
  simp [numerator,Nat.max_eq_right pos,denominator]

theorem size (e : Epoch) (pos : 0 < e.tick) :
    divide 0x10147 (.qty (unit e.quoteScale)) (.decimal e.tick 1000000)
      (.integer (digits e.baseScale)) (.raw 3) =
      .qty (Pricing.up (denominator e) (numerator e) * unit e.baseScale) := by
  simp [divide]
  rw [up e.baseScale _ pos,Nat.mul_comm e.tick (unit e.baseScale)]
  simp [numerator,Nat.max_eq_right pos,denominator]

end SoraSwap.CodeEpochNumeric
