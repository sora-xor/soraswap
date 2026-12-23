/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-! Reusing the Kotodama scope walk on shared formulas.
    A graph is a topological numbering of interned terms, maps and formulas.
    A node records the checks made at this vertex and its dependencies.
    The numbering and the extraction of the checks from Rust remain trusted. -/
namespace SoraSwap.ScopeCache

structure Node where
  /-- A quantified variable must itself be a bound-variable term. -/
  valid : Bool := true
  /-- A bound-variable term checks its own ID in the ambient scope. -/
  needs : List Nat := []
  /-- A universal node adds these IDs while visiting its body. -/
  binds : List Nat := []
  refs : List Nat := []

abbrev Graph := Nat → Option Node
abbrev Memo := Nat → Option Bool
def empty : Memo := fun _ => none

/-- Scope is a set for membership and emptiness. Invalid forward edges fail. -/
def walk (g : Graph) (m : Memo) (scope : List Nat) (i : Nat) : Bool :=
  match if scope.isEmpty then m i else none with
  | some answer => answer
  | none =>
    match g i with
    | none => false
    | some n => n.valid && n.needs.all scope.contains &&
      n.refs.all fun j =>
        if j < i then walk g m (n.binds ++ scope) j else false
termination_by i

def Correct (g : Graph) (m : Memo) (size : Nat) :=
  ∀ i b, m i = some b → i < size ∧ walk g empty [] i = b

variable {g h : Graph} {m : Memo} {size : Nat}

theorem replay (ok : Correct g m size) (scope : List Nat) (i : Nat) :
    walk g m scope i = walk g empty scope i := by
  induction i using Nat.strongRecOn generalizing scope with
  | ind i ih =>
    by_cases hit : (if scope.isEmpty then m i else none).isSome
    · cases scope with
      | cons => simp at hit
      | nil =>
        cases e : m i with
        | none => simp [e] at hit
        | some b =>
          rw [(ok i b e).2,walk]
          simp [e]
    have miss : (if scope.isEmpty then m i else none) = none := by simpa using hit
    rw [walk,walk,miss]
    simp only [empty,ite_self]
    cases g i with
    | none => rfl
    | some n =>
      simp only
      congr 2
      funext j
      split
      · exact ih j (by assumption) _
      rfl

def Prefix (g h : Graph) (size : Nat) := ∀ i, i < size → g i = h i

theorem unchanged (same : Prefix g h size) (scope : List Nat) (i : Nat) (live : i < size) :
    walk g empty scope i = walk h empty scope i := by
  induction i using Nat.strongRecOn generalizing scope with
  | ind i ih =>
    rw [walk,walk,same i live]
    simp only [empty,ite_self]
    cases h i with
    | none => rfl
    | some n =>
      simp only
      congr 2
      funext j
      split
      · exact ih j (by assumption) _ (by omega)
      rfl

theorem grow (ok : Correct g m size) (same : Prefix g h size)
    {larger : Nat} (le : size ≤ larger) : Correct h m larger := by
  intro i b hit
  obtain ⟨live,result⟩ := ok i b hit
  exact ⟨by omega,(unchanged same [] i live).symm.trans result⟩

def record (g : Graph) (m : Memo) (scope : List Nat) (i : Nat) : Memo :=
  if scope.isEmpty then fun j => if j = i then some (walk g m scope i) else m j
  else m

theorem insert (ok : Correct g m size) (scope : List Nat) (i : Nat) (live : i < size) :
    Correct g (record g m scope i) size := by
  cases scope with
  | cons => exact ok
  | nil =>
    intro j b hit
    by_cases eq : j = i
    · subst j
      simp [record,replay ok] at hit
      exact ⟨live,hit⟩
    simp [record,eq] at hit
    exact ok j b hit

def run (g : Graph) (requests : List (List Nat × Nat)) : Memo :=
  requests.foldl (fun m r => record g m r.1 r.2) empty

theorem replay_all {requests : List (List Nat × Nat)}
    (live : ∀ r ∈ requests, r.2 < size) (scope : List Nat) (i : Nat) :
    walk g (run g requests) scope i = walk g empty scope i := by
  apply replay (size := size)
  unfold run
  suffices ∀ m, Correct g m size →
      Correct g (requests.foldl (fun c r => record g c r.1 r.2) m) size by
    exact this empty (by simp [Correct,empty])
  induction requests with
  | nil => exact fun _ ok => ok
  | cons r rs ih =>
    intro m ok
    exact ih (fun s hs => live s (by simp [hs])) _ (insert ok _ _ (live r (by simp)))

def exampleGraph (bound : Bool) : Graph
  | 0 => some {}
  | 1 => some {needs := if bound then [1] else []}
  | 2 => some {binds := [1],refs := [1]}
  | _ => none

theorem controls :
    walk (exampleGraph true) (run (exampleGraph true) [([],1)]) [] 2 = true ∧
    walk (exampleGraph true) (run (exampleGraph true) [([1],1)]) [] 1 = false ∧
    walk (exampleGraph true) (run (exampleGraph false) [([],1)]) [] 1 = true ∧
    walk (exampleGraph true) empty [] 1 = false := by decide +kernel

end SoraSwap.ScopeCache
