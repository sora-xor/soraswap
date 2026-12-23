/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-! Reuse of clause indexes when comparing two concrete path prefixes.
    The ordered keys for a single lookup are the possible clauses, negated
    disjunctions or paired exclusions, in the order of the verifier's set.
    A cached posting is a search aid. Only the current paths supply facts. -/
namespace SoraSwap.ClauseIndex

structure Key where
  fact : Nat
  companion : Option Nat := none
  deriving DecidableEq, Repr

abbrev Path := List Nat

def eligible (here other : Path) (k : Key) : Bool :=
  here.contains k.fact && match k.companion with
    | none => true
    | some g => here.contains g || other.contains g

/-- All postings from facts indexed so far, restricted to one query.
    The order of the universe depends on the key, never insertion order. -/
def postings (keys : List Key) (seen : Path) :=
  keys.filter (fun k => seen.contains k.fact)

def lookup (keys : List Key) (seen here other : Path) :=
  (postings keys seen).filter (eligible here other)

theorem active {k : Key} {here other : Path} (h : eligible here other k) :
    k.fact ∈ here ∧ ∀ g, k.companion = some g → g ∈ here ∨ g ∈ other := by
  rw [eligible,Bool.and_eq_true,List.contains_iff_mem] at h
  refine ⟨h.1, ?_⟩
  intro g hg
  simpa [hg] using h.2

theorem restrict (keys : List Key) (seen here other : Path)
    (contains : ∀ f ∈ here, f ∈ seen) :
    lookup keys seen here other = keys.filter (eligible here other) := by
  unfold lookup postings
  rw [List.filter_filter]
  apply List.filter_congr
  intro k _
  by_cases h : eligible here other k
  · have mem := contains _ (active h).1
    simp [mem,h]
  · simp [h]

/-- Every eligible key survives, in its original position relative to
    the other eligible keys. This covers a search that skips a candidate
    and tries a later clause after checking the other disjuncts. -/
theorem same (keys : List Key) (past here other : Path) :
    lookup keys (past ++ here) here other = lookup keys here here other := by
  rw [restrict _ _ _ _ (by simp_all), restrict _ _ _ _ (by simp)]

theorem first (keys : List Key) (past here other : Path) (tryKey : Key → Bool) :
    (lookup keys (past ++ here) here other).find? tryKey =
      (lookup keys here here other).find? tryKey := by
  rw [same]

theorem local_pair (keys : List Key) (seen here other : Path) (k : Key)
    (found : k ∈ lookup keys seen here other) :
    k.fact ∈ here ∧ ∀ g, k.companion = some g → g ∈ here ∨ g ∈ other :=
  active (List.mem_filter.mp found).2

def index (seen : Path) : Path → Path
  | [] => seen
  | f :: fs => index (if seen.contains f then seen else f :: seen) fs

theorem indexed (seen path : Path) (f : Nat) :
    f ∈ index seen path ↔ f ∈ seen ∨ f ∈ path := by
  induction path generalizing seen with
  | nil => simp [index]
  | cons x xs ih =>
    rw [index,ih]
    by_cases h : x ∈ seen
    · simp [h]
      grind
    · simp [h,or_assoc,or_comm,or_left_comm]

theorem repeated (keys : List Key) (past : List Path) (here other : Path) :
    lookup keys (index (past.foldl index []) here) here other =
      lookup keys here here other := by
  rw [restrict _ _ _ _ (by intro f hf; exact (indexed ..).mpr (.inr hf)),
    restrict _ _ _ _ (by simp)]

/-- Moving a clause onto the opposite path is insufficient. A companion
    may come from either current path, never from an earlier comparison. -/
theorem controls :
    let keys : List Key := [⟨1, none⟩, ⟨2, some 3⟩]
    lookup keys [1,2,3] [2] [1] = [] ∧
    lookup keys [1,2,3] [2] [1,3] = [⟨2, some 3⟩] ∧
    lookup keys [1,2,3] [2,3] [1] = [⟨2, some 3⟩] ∧
    lookup keys [1,2,3] [2,3,1] [] = keys := by decide +kernel

end SoraSwap.ClauseIndex
