/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10RollbackCatalog

/-! Nested host finalization. A missing return denotes failure before
publication. For a validated schema, the optional tag models a word
read from an aligned, owned sum handle. An absent tag cannot pass a
Result check. Deferral or failed host cleanup never certifies a call. -/
namespace SoraSwap.CodeC10RollbackHost
open CodeC10RollbackCatalog (Mode)
open CodeC10Queue (Queue Change Valid push rollback lookup empty)

inductive Outcome where
  | commit | preserveReads | rollbackAll
  deriving DecidableEq, Repr

def returned (outer : Nat) (tag : Option Nat) : Option Bool :=
  if outer ≠ 3 then some false else
    match tag with
    | some 0 => some true
    | some 1 => some false
    | _ => none

def outcome (mode : Mode) (published : Option Bool) (custody : Bool) :=
  if !custody then Outcome.rollbackAll else
    match published with
    | none => Outcome.rollbackAll
    | some err => if mode == .view || err then Outcome.preserveReads else Outcome.commit

def finished (how : Outcome) (hostOK : Bool) :=
  hostOK && how != .rollbackAll

theorem success {m : Mode} {res : Option Bool} {custody hostOK : Bool} :
    finished (outcome m res custody) hostOK ↔ hostOK ∧ custody ∧ res.isSome := by
  cases custody <;> cases res <;> cases m <;> simp [finished,outcome] <;>
    split <;> simp

theorem published {m : Mode} {err : Bool} :
    outcome m (some err) true = (if m = .view ∨ err then .preserveReads else .commit) := by
  simp [outcome]

-- Keep the dedicated principal budget separate from read accounting.
variable {α : Type}

def finish (how : Outcome) (len : Nat) (after : Queue α) :=
  if how = .commit then after else rollback after len

def root (err : Bool) (after : Queue α) := if err then empty else after

theorem unchanged {q : Queue α} {change : Change α} (valid : Valid change q) (how : Outcome) :
    finish how q.items.length q = q := by
  simp [finish,rollback,Nat.min_eq_left valid.1]

theorem rejected {q t : Queue α} {change : Change α} (before : Valid change q)
    (later : Valid change t) (prior : List.IsPrefix q.items t.items)
    {how : Outcome} (revert : how ≠ .commit) :
    let back := finish how q.items.length t
    back.items = q.items ∧ Valid change back ∧ ∀ state, lookup change state back = lookup change state q := by
  simp only [finish,revert,↓reduceIte]
  have result (s : CodeC10Queue.Catalog) := CodeC10Queue.restored (s := s) before later prior
  exact ⟨(result (s := fun _ => none)).1,CodeC10Queue.rolled later _,fun s => (result (s := s)).2.2⟩

theorem rootError (after : Queue α) (change : Change α) (state : CodeC10Queue.Catalog) :
    (root true after).items = [] ∧ (root true after).mark = 0 ∧
      Valid change (root true after) ∧ lookup change state (root true after) = state :=
  ⟨rfl,rfl,CodeC10Queue.initial _,rfl⟩

theorem appendValid {q : Queue α} {change : Change α} (start : Valid change q) (xs : List α) :
    Valid change (xs.foldl (push change) q) ∧
      (xs.foldl (push change) q).items = q.items ++ xs := by
  induction xs generalizing q with
  | nil => exact ⟨start,by simp⟩
  | cons x xs ih =>
    obtain ⟨v,e⟩ := ih (CodeC10Queue.pushed start x)
    exact ⟨v,by simpa [push] using e⟩

/-- All descendants share the append-only queue. Even a successful
inner commit and subsequent parent writes vanish on outer rollback. -/
theorem ancestor {q : Queue α} {change : Change α} (start : Valid change q)
    (left child right : List α) (inner outer : Outcome) (stop : outer ≠ .commit) :
    let before := left.foldl (push change) q
    let next := finish inner before.items.length (child.foldl (push change) before)
    let back := finish outer q.items.length (right.foldl (push change) next)
    back.items = q.items ∧ Valid change back ∧
      ∀ state, lookup change state back = lookup change state q := by
  intro before next back
  obtain ⟨v,e⟩ := appendValid start left
  obtain ⟨w,f⟩ := appendValid v child
  have mid : Valid change next ∧ List.IsPrefix q.items next.items := by
    by_cases keep : inner = .commit
    · exact ⟨by simpa [next,finish,keep,before] using w,
        ⟨left ++ child,by simp [next,finish,keep,before,f,e]⟩⟩
    obtain ⟨same,valid,_⟩ := rejected v w ⟨child,f.symm⟩ keep
    exact ⟨valid,⟨left,(same.trans e).symm⟩⟩
  obtain ⟨good,endEq⟩ := appendValid mid.1 right
  obtain ⟨middle,eq⟩ := mid.2
  exact rejected start good ⟨middle ++ right,by rw [← List.append_assoc,eq,endEq]⟩ stop

end SoraSwap.CodeC10RollbackHost
