/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.I105

/-!
Faithful successful payload decoding without a re-encoding check. The
native converter preserves one zero byte for each leading zero digit and
then strips the leading zero bytes of the big-endian limb output. Its
checksum and header tests imply canonical spelling.
-/
namespace SoraSwap.I105Payload

open SigningFiles (Bytes)
open I105Radix I105Symbols I105.Projection

namespace Projection

def word (w : UInt32) : Bytes := (digits 256 4 w.toNat).map Nat.toUInt8

def unpack (ws : List UInt32) := ws.reverse.flatMap word

def decode (ds : List Nat) : Bytes :=
  let zeros := (ds.takeWhile (· == 0)).length
  let significant := ds.dropWhile (· == 0)
  List.replicate zeros 0 ++ (unpack (limbs significant)).dropWhile (· == 0)

def check (ds : List Nat) : Option Bytes :=
  let bodyDigits := ds.take (ds.length - 6)
  let id := decode bodyDigits
  if valid id = true ∧ ds.drop (ds.length - 6) = checksum id then some id else none

def native (chain : UInt16) (s : String) : Option Bytes :=
  if s.toList.take (sentinel chain).length = sentinel chain then
    (read (s.toList.drop (sentinel chain).length)).bind check
  else none

end Projection

open Projection

variable {ds : List Nat} {a : Bytes} {b : Nat}

theorem word_size (w : UInt32) : (word w).length = 4 := by
  rw [word, List.length_map, length_digits]

theorem word_number (w : UInt32) : number (word w) = w.toNat := by
  have exactDigits : ((digits 256 4 w.toNat).map Nat.toUInt8).map UInt8.toNat =
      digits 256 4 w.toNat := by
    rw [List.map_map]
    apply List.map_congr_left (g := id)
    intro x mem
    exact Nat.mod_eq_of_lt (digits_lt (by decide) _ _ _ mem)
  rw [number, word, exactDigits, value_digits (by decide) (show w.toNat < 256^4 from w.toNat_lt)]

theorem unpack_number (ws : List UInt32) : number (unpack ws) = little ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have join (left right : Bytes) : number (left ++ right) =
        number left * 256^right.length + number right := by
      simp only [number, List.map_append, value_append, List.length_map]
    rw [unpack, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      join, word_size, word_number, ← unpack, ih, little, Nat.add_comm, Nat.mul_comm]

theorem trim_number (bs : Bytes) : number (bs.dropWhile (· == 0)) = number bs := by
  induction bs with
  | nil => rfl
  | cons d ds ih =>
    rw [List.dropWhile_cons]
    split
    · rename_i zero
      rw [beq_iff_eq] at zero
      rw [ih, number_cons, zero]; simp
    · rfl

theorem trim_zero (bs : Bytes) : (bs.dropWhile (· == 0)).head? ≠ some 0 := by
  intro bad
  have h := List.head?_dropWhile_not (· == 0) bs
  rw [bad] at h
  contradiction

theorem expands (ds : List Nat) : decode (0 :: ds) = 0 :: decode ds := by
  simp [decode, List.replicate_succ]

theorem significant (h : ds.head? ≠ some 0) :
    decode ds = (unpack (limbs ds)).dropWhile (· == 0) := by
  cases ds with
  | nil => rfl
  | cons x xs =>
    have ne : x ≠ 0 := fun eq => h (congrArg some eq)
    simp [decode, ne]

theorem decode_number (good : ∀ d ∈ ds, d < 105) : number (decode ds) = value 105 ds := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x = 0
    · subst x
      rw [expands, number_cons, value, ih (fun d m => good d (.tail _ m))]
      simp
    · rw [significant (by simp [e]), trim_number, unpack_number, limbs_eq good]

private theorem normalized {xs : List Nat} (canonical : xs.head? ≠ some 0)
    (positive : 0 < value b xs) : b^(xs.length - 1) ≤ value b xs := by
  cases xs with
  | nil => contradiction
  | cons d ds =>
    have nonzero : d ≠ 0 := fun eq => canonical (congrArg some eq)
    rw [value, List.length_cons, Nat.add_sub_cancel]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_right _ _)

theorem same_size {xs : List Nat} {n : Nat} (base : 0 < b)
    (canonical : xs.head? ≠ some 0) (good : ∀ d ∈ xs, d < b)
    (lo : b^(n-1) ≤ value b xs) (hi : value b xs < b^n) : xs.length = n := by
  have small := value_lt good
  have lower := normalized canonical (Nat.lt_of_lt_of_le (Nat.pow_pos base) lo)
  rcases Nat.lt_trichotomy xs.length n with short | eq | long
  · exact False.elim (Nat.not_le_of_lt small
      (Nat.le_trans (Nat.pow_le_pow_right base (by omega)) lo))
  · exact eq
  · exact False.elim (Nat.not_le_of_lt hi
      (Nat.le_trans (Nat.pow_le_pow_right base (by omega)) lower))

theorem no_zero {xs : List Nat} (good : ∀ d ∈ xs, d < b)
    (lo : b^(xs.length - 1) ≤ value b xs) : xs.head? ≠ some 0 := by
  cases xs with
  | nil => simp
  | cons x xs =>
    intro bad
    have eq : x = 0 := Option.some.inj bad
    have lt := value_lt (ds := xs) (b := b) (fun d mem => good d (.tail _ mem))
    rw [value, eq, Nat.zero_mul, Nat.zero_add, List.length_cons, Nat.add_sub_cancel] at lo
    exact Nat.not_le_of_lt lt lo

theorem decode_body (ok : valid a = true) : decode (body a) = a := by
  have nonzero := no_zero (I105.body_lt a) (by
    rw [I105.body_value ok, I105.body_length]
    exact (I105.range ok).1)
  have count := decode_number (I105.body_lt a)
  rw [I105.body_value ok] at count
  have canonical : (decode (body a)).head? ≠ some 0 := by
    rw [significant nonzero]
    exact trim_zero _
  have size : (decode (body a)).length = 50 := by
    rw [← List.length_map (f := UInt8.toNat)]
    refine same_size (b := 256) (by decide) ?_ ?_ ?_ ?_
    · rw [List.head?_map]
      cases h : (decode (body a)).head? with
      | none => simp
      | some v =>
        have ne : v ≠ 0 := fun eq => canonical (h.trans (congrArg some eq))
        exact fun eq => ne (UInt8.toNat_inj.mp (Option.some.inj eq))
    · intro d mem
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp mem
      exact v.toNat_lt
    · change _ ≤ number _
      rw [count]
      exact Nat.le_trans (by decide) (I105.bounds ok).2.1
    · change number _ < _
      rw [count]
      exact Nat.lt_trans (I105.bounds ok).2.2 (by decide)
  exact (bytes_number _ size).symm.trans
    ((congrArg bytes count).trans (bytes_number _ (I105.bounds ok).1))

theorem body_decode (good : ∀ d ∈ ds, d < 105) (ok : valid (decode ds) = true) :
    body (decode ds) = ds := by
  have canonical : ds.head? ≠ some 0 := by
    cases ds with
    | nil => simp
    | cons x xs =>
      intro eq
      have zero : x = 0 := Option.some.inj eq
      rw [zero, expands] at ok
      cases h : decode xs <;> simp [h, valid] at ok
  have limits := I105.range ok
  rw [decode_number good] at limits
  have size := same_size (by decide) canonical good limits.1 limits.2
  rw [body, ← size, decode_number good, digits_value (by decide) good]

theorem check_iff (good : ∀ d ∈ ds, d < 105) :
    check ds = some a ↔ valid a = true ∧ ds = body a ++ checksum a := by
  constructor
  · intro accepted
    dsimp only [check] at accepted
    split at accepted
    · rename_i success
      have bounded : ∀ d ∈ ds.take (ds.length - 6), d < 105 :=
        fun d h => good d (List.mem_of_mem_take h)
      rw [← Option.some.inj accepted]
      exact ⟨success.1, by
        rw [body_decode bounded success.1, ← success.2, List.take_append_drop]⟩
    · contradiction
  · rintro ⟨ok, rfl⟩
    simp only [check, List.length_append, checksum_length, Nat.add_sub_cancel, List.take_left,
      List.drop_left, decode_body ok, ok, and_self, ite_true]

theorem native_iff {chain : UInt16} {s : String} :
    native chain s = some a ↔ valid a = true ∧ render chain a = s := by
  constructor
  · intro matched
    unfold native at matched
    split at matched
    · rename_i prefixEq
      obtain ⟨ds, found, ok⟩ := Option.bind_eq_some_iff.mp matched
      obtain ⟨bounded, exactText⟩ := read_ok found
      obtain ⟨accepted, spelling⟩ := (check_iff bounded).mp ok
      refine ⟨accepted, ?_⟩
      have join := List.take_append_drop (sentinel chain).length s.toList
      rw [prefixEq] at join
      rw [render, ← spelling, exactText, join, String.ofList_toList]
    · contradiction
  · rintro ⟨ok, rfl⟩
    have bounded : ∀ d ∈ body a ++ checksum a, d < 105 := by
      intro d mem
      exact (List.mem_append.mp mem).elim (I105.body_lt a d) (checksum_lt a d)
    simp only [native, render, String.toList_ofList, List.take_left, ite_true, List.drop_left]
    exact Option.bind_eq_some_iff.mpr ⟨_, read_symbols _ bounded, (check_iff bounded).mpr ⟨ok, rfl⟩⟩

theorem native_eq (chain : UInt16) (s : String) : native chain s = parse chain s := by
  exact Option.ext fun _ => native_iff.trans I105.parse_iff.symm

end SoraSwap.I105Payload
