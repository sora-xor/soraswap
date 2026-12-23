/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
Base conversion for the 50-byte Iroha account ID. Give big-endian lists a
natural number interpretation. The decoder accumulates little-endian
u32 limbs. I105Horner proves the grouped encoder against these digits.
-/
namespace SoraSwap.I105Radix

def value (b : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d * b ^ ds.length + value b ds

def digits (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => digits b n (x / b) ++ [x % b]

variable {b n x : Nat} {ds : List Nat}

theorem length_digits (b n x : Nat) : (digits b n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [digits, ih]

theorem digits_lt (pos : 0 < b) (n x : Nat) : ∀ d ∈ digits b n x, d < b := by
  induction n generalizing x with
  | zero => simp [digits]
  | succ n ih =>
    intro d mem
    rw [digits] at mem
    rcases List.mem_append.mp mem with m | m
    · exact ih _ _ m
    · cases List.mem_singleton.mp m
      exact Nat.mod_lt _ pos

theorem value_append (b : Nat) (left right : List Nat) :
    value b (left ++ right) = value b left * b ^ right.length + value b right := by
  induction left with
  | nil => simp [value]
  | cons d ds ih =>
    simp [value, ih, Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem value_digits (pos : 0 < b) (fit : x < b ^ n) : value b (digits b n x) = x := by
  induction n generalizing x with
  | zero =>
    rw [Nat.pow_zero] at fit
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ fit)).symm
  | succ n ih =>
    have smaller : x / b < b ^ n := (Nat.div_lt_iff_lt_mul pos).mpr (by
      rw [← Nat.pow_succ]; exact fit)
    rw [digits, value_append, ih smaller]
    simpa [value, Nat.mul_comm] using Nat.div_add_mod x b

theorem value_lt (good : ∀ d ∈ ds, d < b) : value b ds < b ^ ds.length := by
  induction ds with
  | nil => simp [value]
  | cons d ds ih =>
    have step := Nat.mul_le_mul_right (b ^ ds.length) (show d + 1 ≤ b from good d (.head _))
    rw [value, List.length_cons, Nat.pow_succ, Nat.mul_comm _ b]
    apply Nat.lt_of_lt_of_le _ step
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (ih (fun a h => good a (.tail _ h))) _

theorem digits_value (pos : 0 < b) (good : ∀ d ∈ ds, d < b) :
    digits b ds.length (value b ds) = ds := by
  have rev (ys : List Nat) (ok : ∀ d ∈ ys.reverse, d < b) :
      digits b ys.reverse.length (value b ys.reverse) = ys.reverse := by
    induction ys with
    | nil => rfl
    | cons d ys ih =>
      rw [List.reverse_cons] at ok ⊢
      have hd := ok d (List.mem_append_right _ (.head _))
      have rest := ih (fun z mem => ok z (List.mem_append_left _ mem))
      rw [List.length_append, List.length_singleton, digits, value_append]
      have last : value b [d] = d := by simp [value]
      rw [List.length_singleton, Nat.pow_one, last, Nat.mul_comm _ b,
        Nat.mul_add_div pos, Nat.div_eq_of_lt hd, Nat.add_zero, rest,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  simpa using rev ds.reverse (by simpa using good)

def number (bs : List UInt8) := value 256 (bs.map UInt8.toNat)

def bytes (x : Nat) : List UInt8 := (digits 256 50 x).map Nat.toUInt8

theorem number_lt (bs : List UInt8) : number bs < 256 ^ bs.length := by
  have good : ∀ d ∈ bs.map UInt8.toNat, d < 256 := by
    intro d mem
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp mem
    exact c.toNat_lt
  simpa [number] using value_lt good

theorem bytes_number (bs : List UInt8) (size : bs.length = 50) : bytes (number bs) = bs := by
  have good : ∀ d ∈ bs.map UInt8.toNat, d < 256 := by
    intro d mem
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp mem
    exact c.toNat_lt
  have eq := digits_value (by decide) good
  rw [List.length_map, size] at eq
  simp [bytes, number, eq, List.map_map, Function.comp_def]

theorem number_cons (d : UInt8) (ds : List UInt8) :
    number (d :: ds) = d.toNat * 256 ^ ds.length + number ds := by
  simp [number, value]

/-- Each input digit updates little-endian u32 limbs with a u64 product. -/
def push (carry : Nat) : List UInt32 → List UInt32
  | [] => if carry = 0 then [] else [carry.toUInt32]
  | limb :: rest =>
    let v := limb.toNat * 105 + carry
    v.toUInt32 :: push (v / 2^32) rest

def little : List UInt32 → Nat
  | [] => 0
  | a :: rest => a.toNat + 2^32 * little rest

theorem multiply_bounds (d : UInt32) {r : Nat} (small : r < 105) :
    d.toNat * 105 + r < 2^64 ∧ (d.toNat * 105 + r) / 2^32 < 105 := by
  have := d.toNat_lt
  omega

theorem push_eq (ls : List UInt32) {r : Nat} (small : r < 105) :
    little (push r ls) = little ls * 105 + r := by
  induction ls generalizing r with
  | nil =>
    unfold push
    split
    · subst r; rfl
    · have exactWord : r.toUInt32.toNat = r :=
        Nat.mod_eq_of_lt (show r < 2^32 by omega)
      simp [little, exactWord]
  | cons d rest ih =>
    let v := d.toNat * 105 + r
    have word : v.toUInt32.toNat = v % 2^32 := rfl
    rw [push, little, word, ih (multiply_bounds d small).2, little]
    unfold v
    omega

def limbs (ds : List Nat) := ds.foldl (fun ls d => push d ls) []

theorem limbs_eq (good : ∀ d ∈ ds, d < 105) : little (limbs ds) = value 105 ds := by
  suffices h : ∀ ls, little (ds.foldl (fun ws d => push d ws) ls) =
      little ls * 105 ^ ds.length + value 105 ds by
    simpa [limbs, little] using h []
  induction ds with
  | nil => simp [value]
  | cons d ds ih =>
    intro ls
    rw [List.foldl_cons, ih (fun x h => good x (.tail _ h)),
      push_eq _ (good d (.head _)), List.length_cons, Nat.pow_succ, value, Nat.add_mul,
      Nat.mul_assoc, Nat.mul_comm 105, Nat.add_assoc]

end SoraSwap.I105Radix
