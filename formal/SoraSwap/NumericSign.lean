/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Mantissa

/-! Read little-endian signed integers using only the last two bytes
for the minimality test. The empty payload alone represents zero.
Relate the high-bit check and the re-encoding check on all lengths. -/
namespace SoraSwap.NumericSign
open Mantissa (encode decode width Range)
abbrev Bytes := List UInt8

def redundant (bs : Bytes) : Bool :=
  match bs.reverse with
  | [] => false
  | [last] => last == 0
  | last :: prior :: _ =>
    (last == 0 && prior.toNat < 128) || (last == 255 && 128 ≤ prior.toNat)

def parse (bs : Bytes) : Option Int :=
  if bs.length ≤ 64 ∧ redundant bs = false then some (decode bs) else none

variable {bs : Bytes} {m : Int}

theorem leading (b : UInt8) (xs : Bytes) :
    SeedHash.decode (b :: xs) = b.toNat * 256^xs.length + SeedHash.decode xs := by
  suffices h : ∀ ys : Bytes, SeedHash.decode (b :: ys.reverse) =
      b.toNat * 256^ys.reverse.length + SeedHash.decode ys.reverse by simpa using h xs.reverse
  intro ys
  induction ys with
  | nil => simp [SeedHash.decode]
  | cons a xs ih =>
    rw [List.reverse_cons,← List.cons_append,SeedHash.decode_append,SeedHash.decode_append,ih,List.length_append,
      List.length_singleton,Nat.pow_succ,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem sign (b : UInt8) (xs : Bytes) :
    2 * SeedHash.decode (b :: xs) < 256^(xs.length+1) ↔ b.toNat < 128 := by
  have rest := (SeedHash.exact_bytes xs).1
  rw [leading,Nat.pow_succ]
  constructor
  · intro h
    apply Classical.byContradiction
    intro small
    have large : 128 ≤ b.toNat := Nat.le_of_not_lt small
    have := Nat.mul_le_mul_right (256^xs.length) large
    omega
  · intro small
    have := Nat.mul_le_mul_right (256^xs.length) (show b.toNat ≤ 127 by omega)
    omega

theorem shorter (b : UInt8) (xs : Bytes) :
    Range (decode (b :: xs).reverse) xs.length ↔
      (b = 0 ∧ 2 * SeedHash.decode xs < 256^xs.length) ∨
      (b = 255 ∧ 256^xs.length ≤ 2 * SeedHash.decode xs) := by
  have rest := (SeedHash.exact_bytes xs).1
  have size := b.toNat_lt
  have zero : b = 0 ↔ b.toNat = 0 := UInt8.toNat_inj.symm
  have top : b = 255 ↔ b.toNat = 255 := UInt8.toNat_inj.symm
  rw [Range,decode,List.reverse_reverse,List.length_reverse,List.length_cons]
  rw [leading,Nat.pow_succ,zero,top]
  have high := Nat.mul_le_mul_right (256^xs.length) (show b.toNat ≤ 255 by omega)
  by_cases first : b.toNat = 0
  · rw [first,Nat.zero_mul]
    split <;> omega
  by_cases last : b.toNat = 255
  · rw [last]
    split <;> omega
  have low := Nat.mul_le_mul_right (256^xs.length) (show 1 ≤ b.toNat by omega)
  have upper := Nat.mul_le_mul_right (256^xs.length) (show b.toNat ≤ 254 by omega)
  split <;> omega

theorem dropSign (b : UInt8) (xs : Bytes) :
    redundant (b :: xs).reverse = true ↔ Range (decode (b :: xs).reverse) xs.length := by
  rw [shorter,redundant,List.reverse_reverse]
  cases xs with
  | nil => simp [SeedHash.decode]
  | cons prev rest =>
    have neg : 256^(rest.length + 1) ≤ 2 * SeedHash.decode (prev :: rest) ↔ 128 ≤ prev.toNat := by
      rw [← Nat.not_lt,sign,Nat.not_lt]
    simp [sign,neg]

theorem shortest (bs : Bytes) :
    redundant bs = false ↔ width (decode bs) = bs.length := by
  have bound := Mantissa.shortest bs
  rw [Mantissa.size] at bound
  suffices h : redundant bs = true ↔ width (decode bs) < bs.length by
    rw [Bool.eq_false_iff,ne_eq,h]
    omega
  generalize h : bs.reverse = xs
  have eq := congrArg List.reverse h
  rw [List.reverse_reverse] at eq
  rw [eq]
  cases xs with
  | nil => simp [redundant]
  | cons b xs =>
    rw [dropSign,List.length_reverse,List.length_cons,Nat.lt_succ_iff,Mantissa.width_iff]

theorem minimal (bs : Bytes) :
    redundant bs = false ↔ encode (decode bs) = bs := by
  rw [shortest]
  constructor
  · intro h
    rw [Mantissa.encode,h,Mantissa.same_width]
  · intro same
    rw [← Mantissa.size,same]

theorem exact : parse bs = some m ↔ AssetNumber.Fits m ∧ encode m = bs := by
  unfold parse
  simp only [minimal]
  constructor
  · split
    · rename_i ok
      intro hm
      cases hm
      refine ⟨(Mantissa.limit _).mp ?_,ok.2⟩
      rw [← Mantissa.width_iff,← Mantissa.size,ok.2]
      exact ok.1
    · simp
  · rintro ⟨ok,rfl⟩
    rw [Mantissa.inverse]
    exact ite_eq_left ⟨Mantissa.length ok,rfl⟩

theorem signedBounds :
    parse [] = some 0 ∧ parse [0] = none ∧ parse [255] = some (-1) ∧
    parse [127,255] = some (-129) ∧ parse [128] = some (-128) ∧
    parse [128,0] = some 128 ∧ parse [255,255] = none ∧ parse [0,0] = none ∧
    parse (List.replicate 64 0 ++ [1]) = none := by decide +kernel

end SoraSwap.NumericSign
