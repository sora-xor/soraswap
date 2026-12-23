/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeDecimal

/-! Prepaid public storage. The caller supplies a validated rate for the
selected storage class and the consensus clock, not the client's clock.
Only the final result is narrowed to a ledger quantity. -/
namespace SoraSwap.PinPricing

open FeeDecimal (Decimal units fits Fits)

structure Plan where
  byteBilling : Bool
  price : Decimal
  bytes : Nat
  replicas : Nat
  submitted : Nat
  retention : Nat
  settlement : Nat

def gib := 1073741824
def month := 2592000
def quantum := 10^19

def window (p : Plan) := max (p.retention - p.submitted) p.settlement

def blocks (n : Nat) := max 1 ((n + (gib - 1)) / gib)

def volume (p : Plan) := if p.byteBilling then max 1 p.bytes else blocks p.bytes

def seconds (p : Plan) := volume p * p.replicas * window p

def denominator (p : Plan) := quantum * ((if p.byteBilling then gib else 1) * month)

def numerator (p : Plan) := units p.price * seconds p

def round (ceil : Bool) (n d : Nat) :=
  let r := n % d
  if r = 0 then n / d else
  if ceil || decide (2*r ≥ d) then n / d + 1 else n / d

def cost (p : Plan) := round p.byteBilling (numerator p) (denominator p) * quantum

def quote (p : Plan) : Option Nat :=
  if p.bytes < 2^64 ∧ p.replicas < 2^16 ∧ p.submitted < 2^64 ∧ p.retention < 2^64 ∧
      p.settlement < 2^64 ∧ 0 < p.replicas ∧ p.submitted < p.retention ∧
      seconds p < 2^128 ∧ fits (cost p) then some (cost p) else none

def Admissible (p : Plan) :=
  p.bytes < 2^64 ∧ p.replicas < 2^16 ∧ p.submitted < 2^64 ∧ p.retention < 2^64 ∧
  p.settlement < 2^64 ∧ 0 < p.replicas ∧ p.submitted < p.retention ∧
  seconds p < 2^128 ∧ Fits (cost p)

variable {p : Plan} {n d q : Nat}

theorem rounded_up (hd : 0 < d) :
    n ≤ round true n d * d ∧ round true n d * d < n + d := by
  have decomp := Nat.div_add_mod n d
  rw [Nat.mul_comm] at decomp
  have small := Nat.mod_lt n hd
  simp [round]
  split
  · omega
  · rw [Nat.add_mul,Nat.one_mul]; omega

theorem nearest (hd : 0 < d) :
    2*n < 2*(round false n d * d) + d ∧ 2*(round false n d * d) ≤ 2*n + d := by
  have decomp := Nat.div_add_mod n d
  rw [Nat.mul_comm] at decomp
  have small := Nat.mod_lt n hd
  simp [round]
  split
  · omega
  · split
    · rw [Nat.add_mul,Nat.one_mul]; omega
    · omega

theorem blocks_exact (n : Nat) :
    n ≤ blocks n * gib ∧ 0 < blocks n ∧ (blocks n = 1 ∨ blocks n * gib < n + gib) := by
  unfold blocks gib
  omega

theorem time (p : Plan) :
    p.settlement ≤ window p ∧ p.retention ≤ p.submitted + window p := by
  unfold window
  omega

theorem exact :
    quote p = some q ↔ Admissible p ∧ cost p = q := by
  simp [quote,Admissible,FeeDecimal.fits_iff]

theorem intermediates (ok : quote p = some q) :
    p.bytes + (gib - 1) < 2^128 ∧ volume p * p.replicas < 2^128 := by
  obtain ⟨⟨len,_,_,_,_,_,date,small,_⟩,_⟩ := exact.mp ok
  have pos : 0 < window p := by unfold window; omega
  have bound := Nat.mul_le_mul_left (volume p * p.replicas) pos
  rw [Nat.mul_one] at bound
  exact ⟨by unfold gib; omega,Nat.lt_of_le_of_lt bound small⟩

theorem granularity (ok : quote p = some q) :
    Fits q ∧ q % quantum = 0 := by
  obtain ⟨h,rfl⟩ := exact.mp ok
  exact ⟨h.2.2.2.2.2.2.2.2,by simp [cost]⟩

theorem byte (ok : quote p = some q) (bill : p.byteBilling = true) :
    numerator p ≤ q * (gib * month) ∧
    q * (gib * month) < numerator p + quantum * (gib * month) := by
  rw [← (exact.mp ok).2]
  unfold cost denominator
  rw [bill]
  simp only [ite_true,Nat.mul_assoc]
  exact rounded_up (by decide)

theorem legacy (ok : quote p = some q) (bill : p.byteBilling = false) :
    2*numerator p < 2*(q * month) + quantum * month ∧
    2*(q * month) ≤ 2*numerator p + quantum * month := by
  rw [← (exact.mp ok).2]
  unfold cost denominator
  rw [bill]
  simp only [Bool.false_eq_true,ite_false,Nat.one_mul,Nat.mul_assoc]
  exact nearest (by decide)

theorem minimum (ok : quote p = some q) (bill : p.byteBilling = true)
    (price : 0 < units p.price) : quantum ≤ q := by
  obtain ⟨⟨_,_,_,_,_,rep,date,_⟩,eq⟩ := exact.mp ok
  have v : 0 < volume p := by simp [volume,bill]; omega
  have w : 0 < window p := by unfold window; omega
  have pos : 0 < numerator p := Nat.mul_pos price (Nat.mul_pos (Nat.mul_pos v rep) w)
  have owed := Nat.lt_of_lt_of_le pos (byte ok bill).1
  have nonzero : 0 < q := Nat.pos_of_mul_pos_right owed
  rw [← eq,cost] at nonzero ⊢
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right nonzero)

end SoraSwap.PinPricing
