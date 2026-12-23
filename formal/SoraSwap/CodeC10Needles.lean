/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Boundary

/-!
The finite set of patterns needed for each view of a C10 byte stream.
Text comes from the same selected credentials and codecs as ClientEcho.
Only hexadecimal seed checks compare against the ASCII-folded view.
-/
namespace SoraSwap.CodeC10Needles

open CodeC10Boundary (Forbidden Clean)
open ClientEcho (Credentials utf8)
open ClientEcho.Projection (selected expanded)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)
open SigningBoundary (der)
open SeedEcho.Projection (lower base64)

structure Inventory where
  plain : List Bytes
  folded : List Bytes

def inventory (c : Codecs) (k : Credentials) : Inventory :=
  let keys := (selected c k).filterMap (SigningKeys.Projection.parse .secret)
  ⟨(expanded c k).map utf8 ++ keys.flatMap (fun key =>
      [key.val, (base64 key.val).dropLast, base64 (der key)]),
   keys.map (fun key => CanonicalRequest.hex key.val)⟩

variable {c : Codecs} {k : Credentials} {f : UInt8 → UInt8} {n x : Bytes}

theorem enumerated :
    Forbidden c k f n ↔
      (f = id ∧ n ∈ (inventory c k).plain) ∨ (f = lower ∧ n ∈ (inventory c k).folded) := by
  simp only [inventory, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filterMap,
    ClientEcho.covered_iff, ClientEcho.seeds_iff, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    cases h with
    | text ht => exact .inl ⟨rfl, .inl ⟨_, ht, rfl⟩⟩
    | raw hk => exact .inl ⟨rfl, .inr ⟨_, hk, .inl rfl⟩⟩
    | unpadded hk => exact .inl ⟨rfl, .inr ⟨_, hk, .inr (.inl rfl)⟩⟩
    | envelope hk => exact .inl ⟨rfl, .inr ⟨_, hk, .inr (.inr rfl)⟩⟩
    | hex hk => exact .inr ⟨rfl, _, hk, rfl⟩
  · rintro (⟨rfl, ⟨_, ht, rfl⟩ | ⟨_, hk, rfl | rfl | rfl⟩⟩ | ⟨rfl, _, hk, rfl⟩)
    · exact .text ht
    · exact .raw hk
    · exact .unpadded hk
    · exact .envelope hk
    · exact .hex hk

/-- A match crossing a boundary has at least one byte on the right. -/
def width (c : Codecs) (k : Credentials) : Nat :=
  let ns := inventory c k
  (ns.plain ++ ns.folded).foldr (fun needle w => max needle.length w) 0 - 1

private theorem longest_le (xs : List Bytes) (m : Nat) :
    xs.foldr (fun needle w => max needle.length w) 0 ≤ m ↔ ∀ n ∈ xs, n.length ≤ m := by
  induction xs with
  | nil => simp
  | cons head tail ih => simp [Nat.max_le, ih]

/-- This is the least bound derived solely from the enumerated lengths,
    with zero history for an empty inventory or one-byte patterns. -/
theorem width_le {m : Nat} :
    width c k ≤ m ↔ ∀ f n, Forbidden c k f n → n.length ≤ m + 1 := by
  rw [width, Nat.sub_le_iff_le_add, longest_le]
  constructor
  · intro fits f n h
    apply fits n
    rcases enumerated.mp h with ⟨_, member⟩ | ⟨_, member⟩
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ member
  · intro fits n member
    rcases List.mem_append.mp member with plain | folded
    · exact fits id n (enumerated.mpr (.inl ⟨rfl, plain⟩))
    · exact fits lower n (enumerated.mpr (.inr ⟨rfl, folded⟩))

theorem fits (h : Forbidden c k f n) : n.length ≤ width c k + 1 :=
  width_le.mp (Nat.le_refl _) f n h

def clear (c : Codecs) (k : Credentials) (x : Bytes) : Bool :=
  let ns := inventory c k
  let folded := x.map lower
  !(ns.plain.any fun n => decide (List.IsInfix n x)) &&
  !(ns.folded.any fun n => decide (List.IsInfix n folded))

theorem clear_iff : clear c k x = true ↔ Clean c k x := by
  simp only [clear, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
  constructor
  · rintro ⟨plain, folded⟩ f n h
    rcases enumerated.mp h with ⟨rfl, member⟩ | ⟨rfl, member⟩
    · rw [List.map_id]
      exact plain n member
    · exact folded n member
  · intro ok
    constructor
    · intro n h
      simpa only [List.map_id] using ok id n (enumerated.mpr (.inl ⟨rfl, h⟩))
    · exact fun n h => ok lower n (enumerated.mpr (.inr ⟨rfl, h⟩))

theorem nonempty (h : Forbidden c k f n) : n ≠ [] := by
  intro nil
  have zero := congrArg List.length nil
  cases h with
  | text ht =>
    simp only [utf8, Array.length_toList, List.length_nil] at zero
    exact ht.1 (String.utf8ByteSize_eq_zero_iff.mp zero)
  | @raw key _ => simp [key.property] at zero
  | @unpadded key _ => simp [(SeedEcho.padding key).2] at zero
  | @envelope key _ =>
    simp only [base64, List.length_map, String.length_toList, (SignatureEncoding.shape _).1,
      SigningBoundary.der_length, List.length_nil] at zero
    contradiction
  | @hex key _ =>
    have eq : key.val = [] := CanonicalRequest.hex_inj nil
    have size := key.property
    rw [eq] at size
    contradiction

theorem empty : Clean c k [] := by
  intro f n h seen
  exact nonempty h (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero seen.length_le))

end SoraSwap.CodeC10Needles
