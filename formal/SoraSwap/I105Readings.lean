/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.I105Payload

/-!
Iroha I105 sentinel search. A named sentinel fixes the reading. The numeric
path tries each canonical decimal prefix of one through five digits. Check
the resource bound on every candidate before resolving a unique decoded ID.
Long conversions that only distinguish errors are omitted. This model assumes
successful allocation and forgets error codes and their precedence.
-/
namespace SoraSwap.I105Readings

open SigningFiles (Bytes)
open I105.Projection (sentinel render)
open I105Payload.Projection (native check)
open I105Symbols (read)

namespace Projection

/-- A successful decimal parse must reproduce the exact ASCII sentinel.
    Consequently counting scalars instead of bytes cannot change success. -/
def numeric (rest : List Char) (k : Nat) : Option UInt16 := do
  if k > rest.length then none else
  let text := rest.take k
  let n ← (String.ofList text).toNat?
  let d := UInt16.ofNat n
  if n < 65536 ∧ sentinel d = 'n' :: text then some d else none

def candidates (s : String) : List UInt16 :=
  match s.toList with
  | 's' :: 'o' :: 'r' :: 'a' :: _ => [753]
  | 't' :: 'e' :: 's' :: 't' :: _ => [369]
  | 'd' :: 'e' :: 'v' :: _ => [0]
  | 'n' :: rest => (List.range' 1 5).filterMap (numeric rest)
  | _ => []

def payload (d : UInt16) (s : String) := s.toList.drop (sentinel d).length

def reading (s : String) (d : UInt16) : Option (UInt16 × Bytes) :=
  let cs := payload d s
  if 6 < cs.length ∧ cs.length ≤ 66 then
    ((read cs).bind check).map (d, ·)
  else none

def resolve (s : String) : Option (UInt16 × Bytes) :=
  let choices := candidates s
  if choices.all (fun d => (payload d s).length ≤ 16384) then
    match choices.filterMap (reading s) with
    | [pair] => some pair
    | _ => none
  else none

def decode (expected : UInt16) (s : String) : Option Bytes := do
  let (d, a) ← resolve s
  if d = expected then some a else none

end Projection

open Projection

variable {d e : UInt16} {a b : Bytes} {s : String}

theorem decimal_size (d : UInt16) :
    1 ≤ d.toNat.repr.toList.length ∧ d.toNat.repr.toList.length ≤ 5 := by
  rw [String.length_toList]
  refine ⟨Nat.length_repr_pos, (Nat.length_repr_le_iff (by decide)).mpr ?_⟩
  exact Nat.lt_trans d.toNat_lt (by decide)

theorem sentinel_size (d : UInt16) :
    2 ≤ (sentinel d).length ∧ (sentinel d).length ≤ 6 := by
  unfold sentinel
  split
  · decide
  split
  · decide
  split
  · decide
  rw [List.length_cons]
  have := decimal_size d
  omega

private theorem numeric_shape {rest : List Char} {k : Nat}
    (ok : numeric rest k = some d) :
    sentinel d = 'n' :: rest.take k ∧ (sentinel d).length = k + 1 := by
  unfold numeric at ok
  split at ok
  · contradiction
  rename_i enough
  obtain ⟨n, _, eq⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at eq
  split at eq
  · rename_i good
    rw [← Option.some.inj eq, good.2, List.length_cons, List.length_take,
      Nat.min_eq_left (Nat.le_of_not_gt enough)]
    exact ⟨rfl, rfl⟩
  · contradiction

theorem candidates_nodup (s : String) : (candidates s).Nodup := by
  unfold candidates
  split
  · simp
  · simp
  · simp
  · rename_i rest _
    refine List.Pairwise.filterMap (numeric rest) ?_ (List.nodup_range' (s := 1) (n := 5))
    rintro i j ne x hi y hj rfl
    exact ne (Nat.succ.inj ((numeric_shape hi).2.symm.trans (numeric_shape hj).2))
  · simp

theorem candidate_prefix (mem : d ∈ candidates s) :
    s.toList.take (sentinel d).length = sentinel d := by
  unfold candidates at mem
  split at mem
  · rw [List.mem_singleton] at mem
    rw [mem, ‹s.toList = _›]
    rfl
  · rw [List.mem_singleton] at mem
    rw [mem, ‹s.toList = _›]
    rfl
  · rw [List.mem_singleton] at mem
    rw [mem, ‹s.toList = _›]
    rfl
  · obtain ⟨k, _, ok⟩ := List.mem_filterMap.mp mem
    rw [‹s.toList = _›, (numeric_shape ok).2, (numeric_shape ok).1]
    rfl
  · contradiction

private theorem numeric_self (d : UInt16) (tail : List Char)
    (num : sentinel d = 'n' :: d.toNat.repr.toList) :
    d ∈ (List.range' 1 5).filterMap (numeric (d.toNat.repr.toList ++ tail)) := by
  refine List.mem_filterMap.mpr ⟨d.toNat.repr.toList.length, ?_, ?_⟩
  · have := decimal_size d
    rw [List.mem_range'_1]
    omega
  · have fit : d.toNat < 65536 := d.toNat_lt
    have enough : ¬d.toNat.repr.toList.length > (d.toNat.repr.toList ++ tail).length := by
      rw [List.length_append]; omega
    simp only [numeric, ite_eq_right enough, List.take_left, String.ofList_toList,
      Nat.toNat?_repr, Option.bind_eq_bind, Option.bind_some, UInt16.ofNat_toNat, fit, num,
      and_self, ite_true]

theorem candidate_iff :
    d ∈ candidates s ↔ s.toList.take (sentinel d).length = sentinel d := by
  refine ⟨candidate_prefix, fun starts => ?_⟩
  let tail := payload d s
  have whole : s.toList = sentinel d ++ tail := by
    unfold tail payload
    exact ((congrArg (· ++ s.toList.drop (sentinel d).length) starts.symm).trans
      (List.take_append_drop _ _)).symm
  rw [candidates, whole]
  by_cases sora : d.toNat = 753
  · have eq : d = 753 := UInt16.toNat_inj.mp sora
    rw [eq]
    exact List.mem_singleton.mpr rfl
  by_cases test : d.toNat = 369
  · have eq : d = 369 := UInt16.toNat_inj.mp test
    rw [eq]
    exact List.mem_singleton.mpr rfl
  by_cases dev : d.toNat = 0
  · have eq : d = 0 := UInt16.toNat_inj.mp dev
    rw [eq]
    exact List.mem_singleton.mpr rfl
  have num : sentinel d = 'n' :: d.toNat.repr.toList := by simp [sentinel, sora, test, dev]
  rw [num]
  exact numeric_self d tail num

theorem rendered_candidate (d : UInt16) (a : Bytes) : d ∈ candidates (render d a) := by
  rw [candidate_iff, render, String.toList_ofList, List.take_left]

theorem candidate_bounds (ok : native d s = some a) :
    ((payload d s).length = 65 ∨ (payload d s).length = 66) ∧
    ∀ e ∈ candidates s, (payload e s).length ≤ 70 ∧ (payload e s).length ≤ 16384 := by
  obtain ⟨_, rfl⟩ := I105Payload.native_iff.mp ok
  have width := I105.widths a
  constructor
  · rw [payload, render, String.toList_ofList, List.drop_left, I105Symbols.symbols_length,
      List.length_append, I105Symbols.checksum_length]
    omega
  · intro e _
    have hi := (sentinel_size d).2
    have lo := (sentinel_size e).1
    rw [payload, List.length_drop, render, String.toList_ofList, List.length_append,
      I105Symbols.symbols_length, List.length_append, I105Symbols.checksum_length]
    omega

/-- The Rust converter can spend one extra conversion on a payload longer
    than 66 symbols. No such conversion can produce a successful reading. -/
theorem reading_iff (mem : d ∈ candidates s) :
    reading s d = some (e, a) ↔ d = e ∧ native d s = some a := by
  have via : native d s = (read (payload d s)).bind check := by
    rw [native, ite_eq_left (candidate_prefix mem)]
    rfl
  simp only [reading, ← via]
  split
  · simp [Option.map_eq_some_iff]
    exact and_comm
  · rename_i bad
    simp only [reduceCtorEq, false_iff]
    rintro ⟨_, ok⟩
    have := (candidate_bounds ok).1
    omega

theorem mem_readings :
    (d, a) ∈ (candidates s).filterMap (reading s) ↔ native d s = some a := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, mem, found⟩
    obtain ⟨rfl, ok⟩ := (reading_iff mem).mp found
    exact ok
  · intro ok
    have mem : d ∈ candidates s := by
      rw [← (I105Payload.native_iff.mp ok).2]
      exact rendered_candidate _ _
    exact ⟨d, mem, (reading_iff mem).mpr ⟨rfl, ok⟩⟩

private theorem reading_first (ok : reading s d = some (e, a)) : d = e := by
  dsimp only [reading] at ok
  split at ok
  · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp ok
    exact congrArg Prod.fst eq
  · contradiction

theorem readings_nodup (s : String) : ((candidates s).filterMap (reading s)).Nodup := by
  refine List.Pairwise.filterMap (reading s) ?_ (candidates_nodup s)
  rintro i j ne ⟨x, a⟩ hi y hj rfl
  exact ne ((reading_first hi).trans (reading_first hj).symm)

theorem unique_reading (ok : native d s = some a) :
    (candidates s).filterMap (reading s) = [(d, a)] := by
  have mem := mem_readings.mpr ok
  have same : ∀ pair ∈ (candidates s).filterMap (reading s), pair = (d, a) := by
    rintro ⟨e, b⟩ found
    obtain ⟨good, text⟩ := I105Payload.native_iff.mp (mem_readings.mp found)
    obtain ⟨good', text'⟩ := I105Payload.native_iff.mp ok
    obtain ⟨rfl, rfl⟩ := I105.unique good good' (text.trans text'.symm)
    rfl
  have once := readings_nodup s
  generalize (candidates s).filterMap (reading s) = pairs at mem same once ⊢
  cases pairs with
  | nil => contradiction
  | cons first rest =>
    have firstEq := same first (.head _)
    cases rest with
    | nil => rw [firstEq]
    | cons next tail =>
      have eq := firstEq.trans (same next (.tail _ (.head _))).symm
      exact False.elim ((List.nodup_cons.mp once).1 (eq ▸ List.mem_cons_self))

theorem resolve_iff : resolve s = some (d, a) ↔ native d s = some a := by
  constructor
  · intro ok
    dsimp only [resolve] at ok
    split at ok
    · split at ok
      · rename_i pair eq
        apply mem_readings.mp
        rw [eq, Option.some.inj ok]
        exact .head _
      · contradiction
    · contradiction
  · intro ok
    have room : ∀ e ∈ candidates s, (payload e s).length ≤ 16384 :=
      fun e h => ((candidate_bounds ok).2 e h).2
    simp only [resolve, List.all_eq_true, decide_eq_true_eq, ite_eq_left room,
      unique_reading ok]

theorem decode_eq (d : UInt16) (s : String) : decode d s = native d s := by
  apply Option.ext
  intro a
  rw [decode, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨e, b⟩, ok, eq⟩
    dsimp only at eq
    split at eq
    · rename_i same
      rw [← same, ← Option.some.inj eq]
      exact resolve_iff.mp ok
    · contradiction
  · intro ok
    exact ⟨(d, a), resolve_iff.mpr ok, by simp⟩

end SoraSwap.I105Readings
