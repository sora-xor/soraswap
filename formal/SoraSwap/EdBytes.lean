/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedHash

/-!
Ed25519 public-key derivation, RFC 8032 §§5.1.2 and 5.1.5.
Read the first half of SHA-512 in little-endian order, prune the
scalar and store the parity of the affine x-coordinate above y.
-/
namespace SoraSwap.EdBytes
open SigningBoundary (Seed)

def little (bytes : List UInt8) := SeedHash.decode bytes.reverse

def raw (seed : Seed) := little ((SeedHash.digest seed).take 32)

def prune (n : Nat) := 2^254 + n / 2^3 % 2^251 * 2^3

def scalar (seed : Seed) := prune (raw seed)

theorem raw_bound (seed : Seed) : raw seed < 2^256 := by
  have h := (SeedHash.exact_bytes ((SeedHash.digest seed).take 32).reverse).1
  rw [List.length_reverse,List.length_take,SeedHash.digest_length] at h
  exact h

theorem prune_bound (n : Nat) :
    2^254 ≤ prune n ∧ prune n < 2^255 ∧ 8 ∣ prune n := by
  unfold prune
  omega

theorem bounds (seed : Seed) :
    2^254 ≤ scalar seed ∧ scalar seed < 2^255 ∧ 8 ∣ scalar seed :=
  prune_bound (raw seed)

theorem bits (n i : Nat) :
    (prune n).testBit i =
      if i < 3 then false else if i < 254 then n.testBit i else decide (i = 254) := by
  by_cases h : i < 254
  · rw [prune,Nat.testBit_two_pow_add_gt h,Nat.testBit_mul_two_pow,Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow,ite_eq_left h]
    by_cases small : i < 3
    · simp [small,show ¬3 ≤ i by omega]
    · simp [small,show 3 ≤ i by omega,show i - 3 < 251 by omega,show i - 3 + 3 = i by omega]
  · have large : ¬ i < 3 := by omega
    rw [ite_eq_right large,ite_eq_right h]
    obtain ⟨lo,hi,_⟩ := prune_bound n
    by_cases eq : i = 254
    · subst i
      exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt lo hi
    · rw [decide_eq_false eq]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi
        (Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 255 ≤ i)))

theorem clamped (seed : Seed) :
    scalar seed = (raw seed &&& (2^254 - 8)) ||| 2^254 := by
  have mask (i : Nat) : (2^254 - 8).testBit i = decide (3 ≤ i ∧ i < 254) := by
    rw [show 2^254 - 8 = (2^251 - 1) * 2^3 from rfl,
      Nat.testBit_mul_two_pow,Nat.testBit_two_pow_sub_one]
    by_cases k : 3 ≤ i
    · simp [k,show i - 3 < 251 ↔ i < 254 by omega]
    · simp [k]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [scalar,bits,Nat.testBit_or,Nat.testBit_and,Nat.testBit_two_pow,mask]
  by_cases h : i < 3
  · simp [h,show ¬3 ≤ i by omega,show 254 ≠ i by omega]
  · by_cases k : i < 254
    · simp [h,k,show 3 ≤ i by omega,show 254 ≠ i by omega]
    · simp [h,k,eq_comm]

theorem little_cons (x : UInt8) (xs : List UInt8) :
    little (x :: xs) = little xs * 256 + x.toNat := by
  rw [little,List.reverse_cons,SeedHash.decode_append]; rfl

theorem little_append (xs : List UInt8) (x : UInt8) :
    little (xs ++ [x]) = little xs + 256^xs.length * x.toNat := by
  induction xs with
  | nil =>
    rw [List.nil_append,little_cons]
    change 0 * 256 + x.toNat = 0 + 1 * x.toNat
    omega
  | cons b bs ih =>
    rw [List.cons_append,little_cons,little_cons,ih,List.length_cons,Nat.pow_succ,
      Nat.add_mul,Nat.mul_right_comm (256^bs.length) (x.toNat)]
    omega

theorem endpoints (x : UInt8) :
    (x &&& 248).toNat = x.toNat / 8 * 8 ∧
      ((x &&& 63) ||| 64).toNat = x.toNat % 64 + 64 := by
  have table : ∀ i : Fin 256,
      (i.val.toUInt8 &&& 248).toNat = i.val / 8 * 8 ∧
        ((i.val.toUInt8 &&& 63) ||| 64).toNat = i.val % 64 + 64 := by decide +kernel
  have h := table ⟨x.toNat,x.toNat_lt⟩
  have id : x.toNat.toUInt8 = x := UInt8.ofNat_toNat
  simpa only [id] using h

/-- Agreement with pruning the two endpoint bytes in place. -/
theorem prune_bytes (a b : UInt8) (xs : List UInt8) (len : xs.length = 30) :
    prune (little (a :: (xs ++ [b]))) =
      little ((a &&& 248) :: (xs ++ [((b &&& 63) ||| 64)])) := by
  rw [prune,little_cons,little_cons,little_append,little_append,len,
    (endpoints a).1,(endpoints b).2]
  have bound := (SeedHash.exact_bytes xs.reverse).1
  rw [List.length_reverse,len] at bound
  change little xs < 256^30 at bound
  have small := a.toNat_lt
  omega

theorem bytes (seed : Seed) :
    ∃ a b xs, xs.length = 30 ∧
      (SeedHash.digest seed).take 32 = a :: (xs ++ [b]) ∧
      scalar seed = little ((a &&& 248) :: (xs ++ [((b &&& 63) ||| 64)])) := by
  have len : ((SeedHash.digest seed).take 32).length = 32 := by
    rw [List.length_take,SeedHash.digest_length]; rfl
  cases e : (SeedHash.digest seed).take 32 with
  | nil => rw [e] at len; contradiction
  | cons a rest =>
    rw [e,List.length_cons] at len
    have h : 30 < rest.length := by omega
    have eq : rest = rest.take 30 ++ [rest[30]] := by
      rw [← List.take_succ_eq_append_getElem h,List.take_of_length_le (by omega)]
    have size : (rest.take 30).length = 30 := by rw [List.length_take]; omega
    refine ⟨a,rest[30],rest.take 30,size,congrArg (List.cons a) eq,?_⟩
    rw [scalar,raw,e,congrArg (List.cons a) eq]
    exact prune_bytes _ _ _ size

def pack (x y : Nat) := 2^255 * (x % 2) + y % 2^255

def encode (x y : Nat) : Seed :=
  ⟨(SeedHash.encode 32 (pack x y)).reverse,
    by rw [List.length_reverse,SeedHash.encode_length]⟩

theorem stored (x y : Nat) : little (encode x y).val = pack x y := by
  have sized : pack x y < 2^256 := by unfold pack; omega
  rw [little,encode,List.reverse_reverse,SeedHash.decode_encode sized]

theorem split {x y : Nat} (bound : y < 2^255) :
    little (encode x y).val % 2^255 = y ∧ little (encode x y).val / 2^255 = x % 2 := by
  rw [stored,pack,Nat.mod_eq_of_lt bound,Nat.mul_add_mod,Nat.mul_add_div (by decide),
    Nat.mod_eq_of_lt bound,Nat.div_eq_of_lt bound,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem encoded_bit {x y : Nat} (h : y < 2^255) (i : Nat) :
    (little (encode x y).val).testBit i =
      if i < 255 then y.testBit i else if i = 255 then x.testBit 0 else false := by
  rw [stored,pack,Nat.mod_eq_of_lt h,Nat.testBit_two_pow_mul_add _ h]
  by_cases lo : i < 255
  · rw [ite_eq_left lo,ite_eq_left lo]
  rw [ite_eq_right lo,ite_eq_right lo]
  by_cases hi : i = 255
  · subst i
    simp [Nat.testBit_zero]
  · have bit : x % 2 < 2^(i-255) :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 2))
        (Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 1 ≤ i-255))
    rw [ite_eq_right hi,Nat.testBit_lt_two_pow bit]

/-- Every 32-byte string has a unique y payload and sign bit. Curve
    membership and field canonicality are separate checks. -/
theorem reencode (k : Seed) :
    encode (little k.val / 2^255) (little k.val % 2^255) = k := by
  have h := SeedHash.exact_bytes k.val.reverse
  rw [List.length_reverse,k.property] at h
  have bit : little k.val / 2^255 < 2 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr h.1
  apply Subtype.ext
  have eq : pack (little k.val / 2^255) (little k.val % 2^255) = little k.val := by
    rw [pack,Nat.mod_eq_of_lt bit,Nat.mod_mod,Nat.div_add_mod]
  simp only [encode,eq]
  rw [little,h.2,List.reverse_reverse]

theorem encode_eq {x y x' y' : Nat} (h : y < 2^255) (k : y' < 2^255) :
    encode x y = encode x' y' ↔ y = y' ∧ x % 2 = x' % 2 := by
  constructor
  · intro eq
    have first := split (x := x) h
    have second := split (x := x') k
    rw [eq] at first
    exact ⟨first.1.symm.trans second.1,first.2.symm.trans second.2⟩
  · rintro ⟨rfl,parity⟩
    apply Subtype.ext
    simp only [encode,pack,parity]

theorem vector_scalar : scalar SeedHash.vector = 0x4fe94d9006f020a5a3c080d96827fffd3c010ac0f12e7a42cb33284f86837c30 := by
  rw [scalar,raw,SeedHash.vector_digest]
  decide +kernel

end SoraSwap.EdBytes
