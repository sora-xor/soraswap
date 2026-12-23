/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetMagnitude

/-!
The executor compares canonical nonnegative fee quantities. Express
the mathematical value in the ledger's 10⁻²⁸ units. Width checks on
the reduced mantissa allow much larger expanded values than 2^511.
-/
namespace SoraSwap.FeeDecimal

set_option exponentiation.threshold 512

structure Decimal where
  m : Nat
  scale : Nat
  deriving DecidableEq

def Valid (x : Decimal) := x.scale ≤ 28 ∧ x.m < 2^511 ∧ (x.scale = 0 ∨ x.m % 10 ≠ 0)

def tick (d : Nat) := 10^(28-d)

def units (x : Decimal) := x.m * tick x.scale

def Fits (q : Nat) := ∃ scale, LedgerScale.AtScale scale q

def fits (q : Nat) := AssetNumber.quantity (AssetNumber.magnitude q) == some q

/-- Aligned compact arithmetic checks both products and the power.
The caller selects the largest scale of the input quantities. -/
def compact (x : Decimal) (n d : Nat) : Option Nat :=
  let product := x.m * n
  let factor := 10^(d-x.scale)
  if x.m < 2^128 ∧ product < 2^128 ∧ x.scale ≤ d ∧ factor < 2^128 ∧
      product * factor < 2^128 then some (product * factor)
  else none

def exceeds (x y : Decimal) : Bool :=
  if x.scale = y.scale then decide (x.m > y.m) else
  let d := max x.scale y.scale
  match compact x 1 d, compact y 1 d with
  | some a, some b => decide (a > b)
  | _, _ => decide (units x > units y)

variable {q n d v : Nat} {x y : Decimal}

theorem fits_iff : fits q = true ↔ Fits q := by
  rw [fits,beq_iff_eq,AssetMagnitude.roundtrip_iff,Fits]

theorem positive (d : Nat) : 0 < tick d := by
  exact Nat.pow_pos (by decide)

theorem at_scale (width : d ≤ 28) (small : n < 2^511) :
    Fits (n * tick d) := by
  refine ⟨d,width,n,small,?_⟩
  rw [Nat.mul_assoc,tick,← Nat.pow_add,Nat.sub_add_cancel width]

theorem fits_units (ok : Valid x) : Fits (units x) := by
  exact at_scale ok.1 ok.2.1

theorem aligned (lo : x.scale ≤ d) (hi : d ≤ 28) (n : Nat) :
    (x.m * n * 10^(d-x.scale)) * tick d = units x * n := by
  unfold units tick
  rw [Nat.mul_assoc,← Nat.pow_add,show d-x.scale + (28-d) = 28-x.scale by omega,
    Nat.mul_right_comm]

theorem compact_iff :
    compact x n d = some v ↔ x.m < 2^128 ∧ x.m*n < 2^128 ∧ x.scale ≤ d ∧
      10^(d-x.scale) < 2^128 ∧ v < 2^128 ∧ v = x.m*n * 10^(d-x.scale) := by
  unfold compact
  dsimp only
  split <;> simp_all <;> grind

theorem compact_value (ok : compact x n d = some v) (hi : d ≤ 28) :
    v * tick d = units x * n ∧ v < 2^128 ∧ Fits (units x * n) := by
  obtain ⟨_,_,lo,_,small,rfl⟩ := compact_iff.mp ok
  refine ⟨aligned lo hi n,small,?_⟩
  rw [← aligned lo hi n]
  exact at_scale hi (by omega)

theorem exceeds_iff (a : x.scale ≤ 28) (b : y.scale ≤ 28) :
    exceeds x y = true ↔ units x > units y := by
  unfold exceeds
  split
  · rename_i same
    rw [decide_eq_true_eq,units,units,same]
    exact (Nat.mul_lt_mul_right (positive _)).symm
  · dsimp only
    split
    · rename_i l r left right
      have hi : max x.scale y.scale ≤ 28 := by omega
      have f := (compact_value left hi).1
      have g := (compact_value right hi).1
      simp only [Nat.mul_one] at f g
      rw [decide_eq_true_eq,← f,← g]
      exact (Nat.mul_lt_mul_right (positive _)).symm
    · simp

/-- All terms use the same chosen scale. The Rust loop adds from left
to right and aborts the compact branch at the first overflow. -/
abbrev Term := Decimal × Nat

def dot : List Term → Nat
  | [] => 0
  | (x,n) :: xs => units x * n + dot xs

def addCompact (d acc : Nat) : List Term → Option Nat
  | [] => some acc
  | (x,n) :: xs => do
    let v ← compact x n d
    if acc + v < 2^128 then addCompact d (acc+v) xs else none

def Supported (acc : Nat) : List Term → Prop
  | [] => True
  | (x,n) :: xs =>
      Fits (units x * n) ∧ Fits (acc + units x * n) ∧ Supported (acc + units x * n) xs

def wide (acc : Nat) : List Term → Option Nat
  | [] => some acc
  | (x,n) :: xs =>
    let delta := units x * n
    if fits delta && fits (acc+delta) then wide (acc+delta) xs else none

variable {acc : Nat} {xs : List Term}

theorem wide_iff : wide acc xs = some v ↔ Supported acc xs ∧ v = acc + dot xs := by
  induction xs generalizing acc with
  | nil => simp [wide,Supported,dot,eq_comm]
  | cons p xs ih =>
    obtain ⟨x,n⟩ := p
    rw [wide,Supported,dot]
    split
    · rename_i ok
      simp only [Bool.and_eq_true,fits_iff] at ok
      simp [ih,ok,Nat.add_assoc]
    · rename_i fail
      simp only [Bool.and_eq_true,fits_iff] at fail
      simp only [reduceCtorEq,false_iff]
      grind

theorem fast (hi : d ≤ 28) (ok : addCompact d acc xs = some v) :
    v * tick d = acc * tick d + dot xs ∧
      Supported (acc * tick d) xs := by
  induction xs generalizing acc with
  | nil =>
    simp only [addCompact,Option.some.injEq] at ok
    simp [← ok,dot,Supported]
  | cons p xs ih =>
    obtain ⟨x,n⟩ := p
    rw [addCompact,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨term,hit,rest⟩ := ok
    obtain ⟨value,_,fit⟩ := compact_value hit hi
    split at rest
    · rename_i room
      obtain ⟨total,safe⟩ := ih rest
      have sum := at_scale (n := acc+term) hi (by omega)
      rw [Nat.add_mul,value] at total safe sum
      exact ⟨by rw [total,dot,Nat.add_assoc],fit,sum,safe⟩
    · contradiction

end SoraSwap.FeeDecimal
