/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetNumber
import SoraSwap.SeedHash

/-! Minimal signed little-endian mantissas for the V1 numeric frames.
The width zero represents zero alone. The signed range characterizes
the shortest encoding independently of the executable width calculation.
-/
namespace SoraSwap.Mantissa

set_option exponentiation.threshold 512

/-- Bits other than sign extension are the positive value or the complement
    of a negative value. Reserve an additional bit for the sign. -/
def magnitude (m : Int) := if m < 0 then (-m - 1).toNat else m.toNat

def width (m : Int) := if m = 0 then 0 else ((magnitude m).log2 + 1) / 8 + 1

/-- Twice the signed value lies between minus and plus one radix.
    This also handles the empty representation without a special case. -/
def Range (m : Int) (n : Nat) :=
  -((256^n : Nat) : Int) ≤ 2*m ∧ 2*m < ((256^n : Nat) : Int)

theorem range_succ (m : Int) (n : Nat) :
    Range m (n+1) ↔ magnitude m < 2^(8*n + 7) := by
  have radix : 256^(n+1) = 2^(8*n + 7) * 2 := by
    rw [Nat.pow_succ,Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]
  rw [Range,radix,Int.natCast_mul]
  unfold magnitude
  split <;> omega

theorem width_iff (m : Int) (n : Nat) : width m ≤ n ↔ Range m n := by
  cases n with
  | zero =>
    rw [width,Range]
    split <;> omega
  | succ n =>
    rw [width,range_succ]
    by_cases h : magnitude m = 0
    · rw [h,Nat.log2_zero]
      have pos : 0 < 2^(8*n + 7) := Nat.pow_pos (by decide)
      split <;> omega
    · rw [← Nat.log2_lt h]
      have nz : m ≠ 0 := by
        rintro rfl
        exact h rfl
      rw [ite_eq_right nz]
      omega

def unsigned (m : Int) (n : Nat) :=
  if m < 0 then ((256^n : Nat) + m).toNat else m.toNat

def encode (m : Int) : List UInt8 :=
  (SeedHash.encode (width m) (unsigned m (width m))).reverse

def decode (bs : List UInt8) : Int :=
  let u := SeedHash.decode bs.reverse
  if 2*u < 256^bs.length then (u : Int) else (u : Int) - (256^bs.length : Nat)

theorem size (m : Int) : (encode m).length = width m := by
  rw [encode,List.length_reverse,SeedHash.encode_length]

theorem representable (bs : List UInt8) : Range (decode bs) bs.length := by
  have h := (SeedHash.exact_bytes bs.reverse).1
  rw [List.length_reverse] at h
  unfold Range decode
  dsimp only
  split <;> omega

theorem inverse (m : Int) : decode (encode m) = m := by
  have h := (width_iff m (width m)).mp (Nat.le_refl _)
  unfold Range at h
  have small : unsigned m (width m) < 256^(width m) := by
    unfold unsigned
    split <;> omega
  rw [decode,size,encode,List.reverse_reverse,SeedHash.decode_encode small]
  unfold unsigned
  split <;> split <;> omega

theorem shortest (bs : List UInt8) : (encode (decode bs)).length ≤ bs.length := by
  rw [size,width_iff]
  exact representable bs

theorem same_width (bs : List UInt8) :
    (SeedHash.encode bs.length (unsigned (decode bs) bs.length)).reverse = bs := by
  obtain ⟨small,back⟩ := SeedHash.exact_bytes bs.reverse
  rw [List.length_reverse] at small back
  have eq : unsigned (decode bs) bs.length = SeedHash.decode bs.reverse := by
    unfold unsigned decode
    dsimp only
    split <;> split <;> omega
  rw [eq,back,List.reverse_reverse]

theorem canonical (bs : List UInt8) :
    encode (decode bs) = bs ↔ ∀ ys, decode ys = decode bs → bs.length ≤ ys.length := by
  constructor
  · intro exactBytes ys eq
    have small := shortest ys
    rw [eq,exactBytes] at small
    exact small
  · intro least
    have sz := Nat.le_antisymm (shortest bs) (least _ (inverse _))
    rw [size] at sz
    rw [encode,sz,same_width]

theorem limit (m : Int) : Range m 64 ↔ AssetNumber.Fits m := by
  unfold Range AssetNumber.Fits
  omega

theorem exact {m : Int} : AssetNumber.Fits m ↔
    (encode m).length ≤ 64 ∧ decode (encode m) = m ∧
      ∀ bs, decode bs = m → (encode m).length ≤ bs.length := by
  constructor
  · intro ok
    refine ⟨?_,inverse m,?_⟩
    · rw [size,width_iff,limit]
      exact ok
    · rintro bs rfl
      exact shortest bs
  · rintro ⟨bound,_⟩
    rwa [size,width_iff,limit] at bound

theorem roundtrip {m : Int} (ok : AssetNumber.Fits m) : decode (encode m) = m := by
  exact (exact.mp ok).2.1

theorem length {m : Int} (ok : AssetNumber.Fits m) : (encode m).length ≤ 64 := by
  exact (exact.mp ok).1

theorem minimal {m : Int} (ok : AssetNumber.Fits m) {bs : List UInt8} (eq : decode bs = m) :
    (encode m).length ≤ bs.length := by
  exact (exact.mp ok).2.2 _ eq

theorem boundaries :
    encode 0 = [] ∧ encode 127 = [127] ∧ encode 128 = [128,0] ∧
    encode (-128) = [128] ∧ encode (-129) = [127,255] ∧
    encode 125 = [125] ∧ encode (-125) = [131] := by
  decide +kernel

theorem endpoints :
    encode (-(2^511)) = List.replicate 63 0 ++ [128] ∧
    encode (2^511 - 1) = List.replicate 63 255 ++ [127] ∧
    (encode (-(2^511) - 1)).length = 65 ∧ (encode (2^511)).length = 65 := by
  decide +kernel

end SoraSwap.Mantissa
