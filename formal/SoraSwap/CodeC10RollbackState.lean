/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10RollbackHost

/-! One journal is updated at every active depth, including during
a grandchild write. A rollback changes the working state but leaves
older journals populated. Paths, authorizations and write records
are abstract. An absent overlay entry differs from a deletion. -/
namespace SoraSwap.CodeC10RollbackState
open CodeC10RollbackHost (Outcome)

structure Cell (A : Type) where
  overlay : Option (Option (List UInt8))
  authorization : Option A

structure State (K A W : Type) where
  cells : K → Cell A
  keys : String → Bool
  writes : List W

structure Journal (K A : Type) where
  original : K → Option (Cell A)
  fresh : String → Bool
  len : Nat

inductive Change (K A W : Type) where
  | update (key : K) (value : Option (List UInt8)) (authority : A)
  | insert (key : String)
  | record (w : W)

variable {K A W : Type}

def beginFrame (s : State K A W) : Journal K A :=
  ⟨fun _ => none,fun _ => false,s.writes.length⟩

def restore (j : Journal K A) (s : State K A W) : State K A W :=
  ⟨fun k => (j.original k).getD (s.cells k),
   fun k => s.keys k && !j.fresh k, s.writes.take j.len⟩

def close (how : Outcome) (j : Journal K A) (s : State K A W) :=
  if how = .commit then s else restore j s

def clear : State K A W := ⟨fun _ => ⟨none,none⟩,fun _ => false,[]⟩

structure Tracks (base s : State K A W) (j : Journal K A) : Prop where
  cells : ∀ k, (j.original k).getD (s.cells k) = base.cells k
  keys : ∀ k, (s.keys k && !j.fresh k) = base.keys k
  len : j.len = base.writes.length
  prior : List.IsPrefix base.writes s.writes

def Extends (j l : Journal K A) :=
  (∀ k, j.original k ≠ none → l.original k ≠ none) ∧
  (∀ k, j.fresh k → l.fresh k)

variable {b s t : State K A W} {j l : Journal K A}

theorem initial (s : State K A W) : Tracks s s (beginFrame s) :=
  ⟨fun _ => rfl,fun _ => by simp [beginFrame],rfl,List.prefix_refl _⟩

theorem rewind (h : Tracks b s j) : restore j s = b := by
  obtain ⟨more,eq⟩ := h.prior
  have writes : s.writes.take j.len = b.writes := by rw [h.len,← eq,List.take_left]
  simp only [restore,funext h.cells,funext h.keys,writes]

theorem completed (h : Tracks b s j) (how : Outcome) :
    close how j s = if how = .commit then s else b := by
  simp only [close,rewind h]

/-- Reverting a child may leave a first-write record in the parent
even when the corresponding key has disappeared from the overlay. -/
theorem resume (prior : Tracks b s j) (later : Tracks b t l)
    (extendsLog : Extends j l) : Tracks b s l := by
  refine ⟨?_,?_,later.len,prior.prior⟩
  · intro k
    cases eq : l.original k with
    | some a => simpa [eq] using later.cells k
    | none =>
      have no : j.original k = none := by
        exact Classical.byContradiction fun h => extendsLog.1 k h eq
      simpa [no] using prior.cells k
  · intro k
    have old := prior.keys k
    have new := later.keys k
    have grows := extendsLog.2 k
    cases hj : j.fresh k <;> cases hl : l.fresh k <;>
      simp_all

variable [DecidableEq K]

def applyChange (s : State K A W) : Change K A W → State K A W
  | .update k value auth =>
    {s with cells := fun x => if x = k then ⟨some value,some auth⟩ else s.cells x}
  | .insert k => {s with keys := fun x => if x = k then true else s.keys x}
  | .record w => {s with writes := s.writes ++ [w]}

def remember (s : State K A W) (j : Journal K A) : Change K A W → Journal K A
  | .update k _ _ =>
    {j with original := fun x => if x = k then some ((j.original k).getD (s.cells k)) else j.original x}
  | .insert k => {j with fresh := fun x => if x = k ∧ s.keys k = false then true else j.fresh x}
  | .record _ => j

theorem step (h : Tracks b s j) (c : Change K A W) :
    Tracks b (applyChange s c) (remember s j c) ∧ Extends j (remember s j c) := by
  cases c with
  | update k v a =>
    refine ⟨⟨?_,h.keys,h.len,h.prior⟩,?_,fun _ => id⟩
    · intro x
      by_cases e : x = k
      · subst x
        cases old : j.original k <;> simpa [applyChange,remember,old] using h.cells k
      · simpa [applyChange,remember,e] using h.cells x
    · intro x old
      by_cases e : x = k
      · subst x; simp [remember]
      · simpa [remember,e] using old
  | insert k =>
    refine ⟨⟨h.cells,?_,h.len,h.prior⟩,fun _ => id,?_⟩
    · intro x
      by_cases e : x = k
      · subst x
        cases old : s.keys k <;> simpa [applyChange,remember,old] using h.keys k
      · simpa [applyChange,remember,e] using h.keys x
    · intro x old; simp [remember,old]
  | record w =>
    exact ⟨⟨h.cells,h.keys,h.len,h.prior.trans ⟨[w],rfl⟩⟩,fun _ => id,fun _ => id⟩

inductive Script (K A W : Type) where
  | endFrame
  | stage (c : Change K A W) (rest : Script K A W)
  | child (how : Outcome) (inside rest : Script K A W)

-- The second component acts on each live journal, including the
-- child's own new journal. It is independent of the stack depth.
def run : Script K A W → State K A W → State K A W × (Journal K A → Journal K A)
  | .endFrame, s => (s,id)
  | .stage c rest, s =>
    let (t,f) := run rest (applyChange s c)
    (t,fun j => f (remember s j c))
  | .child how inside rest, s =>
    let (u,f) := run inside s
    let (t,g) := run rest (close how (f (beginFrame s)) u)
    (t,g ∘ f)

omit [DecidableEq K] in
theorem grows {a c d : Journal K A} (x : Extends a c) (y : Extends c d) : Extends a d :=
  ⟨fun k h => y.1 k (x.1 k h), fun k h => y.2 k (x.2 k h)⟩

theorem nested (p : Script K A W) (prior : Tracks b s j) :
    Tracks b (run p s).1 ((run p s).2 j) ∧ Extends j ((run p s).2 j) := by
  induction p generalizing b s j with
  | endFrame => exact ⟨prior,fun _ => id,fun _ => id⟩
  | stage c rest ih =>
    obtain ⟨ok,larger⟩ := step prior c
    obtain ⟨next,added⟩ := ih ok
    exact ⟨next,grows larger added⟩
  | child how inside rest sub tail =>
    obtain ⟨left,larger⟩ := sub prior
    have child := (sub (initial s)).1
    have mid : Tracks b (close how ((run inside s).2 (beginFrame s)) (run inside s).1)
        ((run inside s).2 j) := by
      rw [completed child]
      split
      · exact left
      · exact resume prior left larger
    obtain ⟨next,added⟩ := tail mid
    exact ⟨next,grows larger added⟩

theorem rollback (p : Script K A W) (s : State K A W) {how : Outcome} (stop : how ≠ .commit) :
    close how ((run p s).2 (beginFrame s)) (run p s).1 = s := by
  rw [completed (nested p (initial s)).1,ite_eq_right stop]

end SoraSwap.CodeC10RollbackState
