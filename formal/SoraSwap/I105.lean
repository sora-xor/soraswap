/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.I105Radix
import SoraSwap.I105Symbols
import SoraSwap.AccountHeader

/-!
I105 text of a current Iroha account. Cover single-key, multisignature and
protocol classes. The expected chain is supplied to the parser. Its final
canonical spelling check validates the prefix, body and checksum together.
The proof below shows that even a numeric prefix cannot admit a second
valid reading. Error precedence and allocation failures are outside scope.
-/
namespace SoraSwap.I105

open I105Symbols I105Radix
open SigningFiles (Bytes)

namespace Projection

def valid : Bytes → Bool
  | h :: curve :: rest =>
    decide (rest.length = 48 ∧ ((h = 4 ∧ curve ≠ 0) ∨ ((h = 12 ∨ h = 20) ∧ curve = 0)))
  | _ => false

def sentinel (chain : UInt16) : List Char :=
  if chain.toNat = 753 then "sora".toList
  else if chain.toNat = 369 then "test".toList
  else if chain.toNat = 0 then "dev".toList
  else 'n' :: chain.toNat.repr.toList

def width (id : Bytes) := if number id < 105^59 then 59 else 60

def body (id : Bytes) := digits 105 (width id) (number id)

def render (chain : UInt16) (id : Bytes) : String :=
  String.ofList (sentinel chain ++ symbols (body id ++ checksum id))

def parse (chain : UInt16) (s : String) : Option Bytes := do
  let payload := s.toList.drop (sentinel chain).length
  if payload.length ≠ 65 ∧ payload.length ≠ 66 then none else
  let ds ← read payload
  let id := bytes (little (limbs (ds.take (ds.length - 6))))
  if valid id = true ∧ render chain id = s then some id else none

end Projection

open Projection

variable {a b : Bytes} {d e : UInt16} {s : String}

theorem ed_valid (pk : Bytes) : valid (AccountHeader.identifier pk) = true := by
  simp [AccountHeader.identifier, valid, AccountHeader.digest_size]

theorem bounds (ok : valid a = true) :
    a.length = 50 ∧ 4 * 256^49 ≤ number a ∧ number a < 21 * 256^49 := by
  match a with
  | [] | [_] => contradiction
  | h :: curve :: rest =>
    rw [valid, decide_eq_true_eq] at ok
    have size : (curve :: rest).length = 49 := by rw [List.length_cons, ok.1]
    have tail := number_lt (curve :: rest)
    rw [size] at tail
    rw [List.length_cons, size, number_cons, size]
    refine ⟨rfl, ?_⟩
    rcases ok.2 with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> simp only [UInt8.toNat_ofNat] <;> omega

theorem body_length (id : Bytes) : (body id).length = width id := by
  rw [body, length_digits]

theorem widths (id : Bytes) : (body id).length = 59 ∨ (body id).length = 60 := by
  rw [body_length, width]
  split <;> simp

theorem body_lt (id : Bytes) : ∀ x ∈ body id, x < 105 := by
  rw [body]
  exact digits_lt (by decide) _ _

theorem range (ok : valid a = true) :
    105 ^ (width a - 1) ≤ number a ∧ number a < 105 ^ width a := by
  obtain ⟨_, lo, hi⟩ := bounds ok
  rw [width]
  split
  · exact ⟨Nat.le_trans (by decide) lo, by assumption⟩
  · exact ⟨Nat.le_of_not_lt (by assumption), Nat.lt_trans hi (by decide)⟩

theorem body_value (ok : valid a = true) : value 105 (body a) = number a := by
  rw [body, value_digits (by decide) (range ok).2]

theorem ed_width (pk : Bytes) : (body (AccountHeader.identifier pk)).length = 59 := by
  rw [body_length, width]
  have hi : number (AccountHeader.identifier pk) < 5 * 256^49 := by
    let tail := (1 : UInt8) :: AccountHeader.blake AccountHeader.personal (AccountHeader.preimage pk)
    have len : tail.length = 49 := by simp [tail, AccountHeader.digest_size]
    have small := number_lt tail
    rw [len] at small
    change number (4 :: tail) < _
    rw [number_cons, len]
    simp only [UInt8.toNat_ofNat]
    omega
  rw [ite_eq_left (Nat.lt_trans hi (show 5 * 256^49 < 105^59 by decide))]

private theorem decode_body (ok : valid a = true) :
    bytes (little (limbs (body a))) = a := by
  rw [limbs_eq (body_lt _), body_value ok, bytes_number _ (bounds ok).1]

theorem round_trip (chain : UInt16) (ok : valid a = true) :
    parse chain (render chain a) = some a := by
  have size := widths a
  have good : ∀ x ∈ body a ++ checksum a, x < 105 := by
    intro x mem
    exact (List.mem_append.mp mem).elim (body_lt a x) (checksum_lt a x)
  have len : ¬ ((symbols (body a ++ checksum a)).length ≠ 65 ∧
      (symbols (body a ++ checksum a)).length ≠ 66) := by
    rw [symbols_length, List.length_append, checksum_length]
    omega
  simp only [parse, render, String.toList_ofList, List.drop_left, ite_eq_right len]
  refine Option.bind_eq_some_iff.mpr ⟨_, read_symbols _ good, ?_⟩
  simp [checksum_length, decode_body ok, ok]

private theorem accept {id : Bytes}
    (ok : (if valid id = true ∧ render d id = s then some id else none) = some a) :
    valid a = true ∧ render d a = s := by
  split at ok
  · rw [← Option.some.inj ok]
    assumption
  · contradiction

theorem parse_iff : parse d s = some a ↔ valid a = true ∧ render d a = s := by
  constructor
  · intro ok
    dsimp only [parse] at ok
    split at ok
    · contradiction
    obtain ⟨ds, _, result⟩ := Option.bind_eq_some_iff.mp ok
    exact accept (id := bytes (little (limbs (ds.take (ds.length - 6))))) result
  · rintro ⟨ok, rfl⟩
    exact round_trip _ ok

private def chainNumber : List Char → Option Nat
  | ['s', 'o', 'r', 'a'] => some 753
  | ['t', 'e', 's', 't'] => some 369
  | ['d', 'e', 'v'] => some 0
  | 'n' :: ds => (String.ofList ds).toNat?
  | _ => none

private theorem sentinel_number (d : UInt16) :
    chainNumber (sentinel d) = some d.toNat := by
  unfold sentinel
  split
  · rename_i eq; rw [eq]; rfl
  split
  · rename_i eq; rw [eq]; rfl
  split
  · rename_i eq; rw [eq]; rfl
  · rw [chainNumber, String.ofList_toList, Nat.toNat?_repr]

theorem sentinel_injective (eq : sentinel d = sentinel e) : d = e := by
  apply UInt16.toNat_inj.mp
  exact Option.some.inj ((sentinel_number d).symm.trans
    ((congrArg chainNumber eq).trans (sentinel_number e)))

private theorem tails {p q : List Char} {xs ys : List Nat} (eq : p ++ symbols xs = q ++ symbols ys)
    (lx : ∀ x ∈ xs, x < 105) (ly : ∀ y ∈ ys, y < 105) (len : xs.length = ys.length) :
    xs = ys := by
  have count := congrArg List.length eq
  simp only [List.length_append, symbols_length] at count
  have same := List.append_inj_right eq (by omega)
  exact Option.some.inj ((read_symbols xs lx).symm.trans
    ((congrArg I105Symbols.read same).trans (read_symbols ys ly)))

/-- A 59-digit ID cannot be the suffix of a 60-digit ID, regardless of
    checksum. A leading zero is noncanonical. Any positive extra digit
    would require a header above the largest accepted class. -/
theorem no_extra_digit (first : valid a = true) (second : valid b = true)
    (short : (body a).length = 59) (long : (body b).length = 60)
    (p q : List Char) : p ++ symbols (body a) ≠ q ++ symbols (body b) := by
  intro same
  cases h : body b with
  | nil => simp [h] at long
  | cons x xs =>
    have len : xs.length = 59 := by rw [h, List.length_cons] at long; omega
    have bounded : ∀ y ∈ xs, y < 105 := by
      intro y mem
      exact body_lt b y (by rw [h]; exact .tail _ mem)
    have suffix : body a = xs := by
      rw [h, show x :: xs = [x] ++ xs from rfl, symbols_append, ← List.append_assoc] at same
      exact tails same (body_lt _) bounded (short.trans len.symm)
    have step : number b = x * 105^59 + number a := by
      rw [← body_value second, h, value, len, ← suffix, body_value first]
    by_cases zero : x = 0
    · have lo := (range second).1
      have hi := (range first).2
      rw [body_length] at short long
      rw [long] at lo
      rw [short] at hi
      rw [zero, Nat.zero_mul, Nat.zero_add] at step
      exact Nat.not_le_of_lt hi (step ▸ lo)
    · have pos : 105^59 ≤ x * 105^59 := Nat.le_mul_of_pos_left _ (by omega)
      have over : 21 * 256^49 < 105^59 + 4 * 256^49 := by decide
      have bad := Nat.lt_of_lt_of_le over (Nat.add_le_add pos (bounds first).2.1)
      rw [← step] at bad
      exact Nat.lt_asymm bad (bounds second).2.2

/-- Sentinels may share decimal prefixes. Equal text still forces the
    same discriminant and ID for all three supported account classes. -/
theorem unique (first : valid a = true) (second : valid b = true)
    (text : render d a = render e b) : d = e ∧ a = b := by
  have parts := String.ofList_injective text
  simp only [symbols_append, ← List.append_assoc] at parts
  have size := congrArg List.length parts
  simp only [List.length_append, symbols_length, checksum_length] at size
  have main := List.append_inj_left parts (by
    simp only [List.length_append, symbols_length]; omega)
  have widthEq : (body a).length = (body b).length := by
    rcases widths a with ha | ha <;> rcases widths b with hb | hb
    · exact ha.trans hb.symm
    · exact False.elim (no_extra_digit first second ha hb _ _ main)
    · exact False.elim (no_extra_digit second first hb ha _ _ main.symm)
    · exact ha.trans hb.symm
  have network := sentinel_injective (List.append_inj_left main (by omega))
  subst e
  exact ⟨rfl, Option.some.inj ((round_trip d first).symm.trans
    ((congrArg (parse d) text).trans (round_trip d second)))⟩

theorem parse_render_iff (ok : valid a = true) :
    parse d (render e a) = some b ↔ d = e ∧ b = a := by
  constructor
  · intro parsed
    exact unique (parse_iff.mp parsed).1 ok (parse_iff.mp parsed).2
  · rintro ⟨rfl, rfl⟩
    exact round_trip _ ok

theorem wrong_chain (ok : valid a = true) (wrong : d ≠ e) :
    parse d (render e a) = none := by
  cases result : parse d (render e a) with
  | none => rfl
  | some id => exact False.elim (wrong ((parse_render_iff ok).mp result).1)

end SoraSwap.I105
