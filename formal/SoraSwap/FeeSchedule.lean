/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeDecimal

/-! The ordinary transaction fee calculator, including the ordered
fallback after u128 overflow. Count inputs refer to the signed frame,
executed body and controller meter at the charging point. -/
namespace SoraSwap.FeeSchedule

open FeeDecimal (Decimal Term Valid Fits Supported addCompact tick units wide dot)

structure Rates where
  base : Decimal
  perByte : Decimal
  perInstruction : Decimal
  perGas : Decimal

structure Meter where
  bytes : Nat
  instructions : Nat
  direct : Nat
  controller : Nat

def max64 := 2^64 - 1

def gas (m : Meter) := min max64 (m.direct + m.controller)

def pinMeter (bytes encoded controller : Nat) : Meter :=
  ⟨bytes,1,min max64 (200 + min max64 encoded),controller⟩

def callMeter (bytes direct controller : Nat) : Meter := ⟨bytes,0,direct,controller⟩

def terms (r : Rates) (m : Meter) : List Term :=
  [(r.perByte,m.bytes),(r.perInstruction,m.instructions),(r.perGas,gas m)]

def scale (r : Rates) :=
  max (max r.base.scale r.perByte.scale) (max r.perInstruction.scale r.perGas.scale)

def policy (r : Rates) :=
  Valid r.base ∧ Valid r.perByte ∧ Valid r.perInstruction ∧ Valid r.perGas

def amount (r : Rates) (m : Meter) :=
  units r.base + units r.perByte * m.bytes +
    units r.perInstruction * m.instructions + units r.perGas * gas m

def compact (r : Rates) (m : Meter) :=
  (addCompact (scale r) 0 ((r.base,1) :: terms r m)).map fun v => v * tick (scale r)

def nexus (r : Rates) (m : Meter) :=
  if m.bytes ≤ max64 ∧ m.instructions ≤ max64 then
    match compact r m with
    | some v => some v
    | none => wide (units r.base) (terms r m)
  else none

def pipeline (m : Meter) (rate : Nat) := gas m * rate * 10^28

variable {r : Rates} {m : Meter} {v : Nat}

theorem scale_ok (h : policy r) : scale r ≤ 28 := by
  simp [scale,h.1.1,h.2.1.1,h.2.2.1.1,h.2.2.2.1,Nat.max_le]

theorem formula (r : Rates) (m : Meter) : units r.base + dot (terms r m) = amount r m := by
  simp [terms,dot,amount,Nat.add_assoc]

theorem compact_exact (h : policy r) (hit : compact r m = some v) :
    v = amount r m ∧ Supported (units r.base) (terms r m) := by
  obtain ⟨a,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨eq,_,_,good⟩ := FeeDecimal.fast (scale_ok h) ok
  simp only [dot,Nat.mul_one,Nat.zero_mul,Nat.zero_add,formula] at eq good
  exact ⟨eq,good⟩

theorem agreement (h : policy r) (hit : compact r m = some v) :
    wide (units r.base) (terms r m) = some v := by
  obtain ⟨eq,ok⟩ := compact_exact h hit
  exact FeeDecimal.wide_iff.mpr ⟨ok,eq.trans (formula r m).symm⟩

theorem fallback (h : policy r) :
    nexus r m = if m.bytes ≤ max64 ∧ m.instructions ≤ max64
      then wide (units r.base) (terms r m) else none := by
  unfold nexus
  cases e : compact r m with
  | none => rfl
  | some v => rw [agreement h e]

theorem exact (h : policy r) :
    nexus r m = some v ↔ m.bytes ≤ max64 ∧ m.instructions ≤ max64 ∧
      Supported (units r.base) (terms r m) ∧ v = amount r m := by
  rw [fallback h]
  split <;> simp [FeeDecimal.wide_iff,formula] <;> grind

theorem supported (h : policy r) (hit : nexus r m = some v) : Fits v := by
  obtain ⟨_,_,ok,rfl⟩ := (exact h).mp hit
  rw [terms,Supported,Supported,Supported] at ok
  exact ok.2.2.2.2.2.1

theorem count_gas (m : Meter) : gas m ≤ max64 := by
  exact Nat.min_le_left _ _

theorem product (m : Meter) {rate : Nat} (h : rate ≤ max64) :
    gas m * rate < 2^128 ∧ Fits (pipeline m rate) ∧
      (pipeline m rate = 0 ↔ gas m = 0 ∨ rate = 0) := by
  have small : gas m * rate < 2^128 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (count_gas m) h) (by decide)
  exact ⟨small,FeeDecimal.at_scale (d := 0) (n := gas m * rate) (by decide) (by omega),
    by simp [pipeline,Nat.mul_eq_zero]⟩

theorem pin_gas (bytes encoded controller : Nat) :
    gas (pinMeter bytes encoded controller) = min max64 (200 + encoded + controller) := by
  unfold gas pinMeter max64
  dsimp only
  omega

theorem contract (r : Rates) (bytes direct controller : Nat) :
    amount r (callMeter bytes direct controller) =
    units r.base + units r.perByte * bytes + units r.perGas * min max64 (direct + controller) := by
  simp [amount,callMeter,gas]

theorem monotone {a b : Meter} (bytes : a.bytes ≤ b.bytes)
    (count : a.instructions ≤ b.instructions) (work : a.direct ≤ b.direct)
    (controller : a.controller ≤ b.controller) (r : Rates) : amount r a ≤ amount r b := by
  have gasLe : gas a ≤ gas b := by unfold gas; omega
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ bytes) _)
    (Nat.mul_le_mul_left _ count)) (Nat.mul_le_mul_left _ gasLe)

end SoraSwap.FeeSchedule
