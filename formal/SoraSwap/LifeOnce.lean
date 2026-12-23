/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LifeRun

/-! A new definition has a unique creating operation, including when
a later payment has the same asset, amount and signer as an earlier one. -/
namespace SoraSwap.LifeOnce
open StateRoot (Bytes)
open StateJournal (Image)
open LifeRun (Context Row run endState issue apply created origin paid atStep)

def births (k : Bytes) (rows : List Row) :=
  rows.filterMap fun a => match a.action with
    | .birth t => if a.key = k then some (a,t) else none
    | _ => none

variable {ctx : Context} {db : Image} {rows left right : List Row}
  {x : Row} {k v : Bytes} {time j : Nat}

theorem split (k : Bytes) (l r : List Row) :
    births k (l ++ r) = births k l ++ births k r := by simp [births]

theorem noneBefore (out : endState ctx db rows k = none) : births k rows = [] := by
  induction rows generalizing db with
  | nil => rfl
  | cons a rest ih =>
    have later := ih (db := apply ctx db a) out
    rw [show a :: rest = [a] ++ rest from rfl,split,later,List.append_nil]
    cases h : a.action with
    | birth u =>
      by_cases same : a.key = k
      · subst k
        have stay (tail : List Row) (s : Image) (p : (s a.key).isSome = true) :
            (endState ctx s tail a.key).isSome = true := by
          induction tail generalizing s with
          | nil => exact p
          | cons b bs ih =>
            apply ih
            cases hb : b.action <;> simp [apply,hb,StateJournal.update]
            all_goals first | exact p | split <;> simp [p]
        have exist := stay rest (apply ctx db a) (by simp [apply,h,StateJournal.update])
        change (endState ctx db (a::rest) a.key).isSome = true at exist
        simp [out] at exist
      · simp [births,h,same]
    | _ => simp [births,h]

theorem noneAfter (ok : run ctx db rows = true) (prior : db k = some v) : births k rows = [] := by
  induction rows generalizing db with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp ok
    have after : apply ctx db a k = some v :=
      LifeRun.kept (rows := [a]) (by simp [run,first]) prior
    rw [show a :: rest = [a] ++ rest from rfl,split,ih later after,List.append_nil]
    cases h : a.action with
    | birth u =>
      have different : a.key ≠ k := by
        intro eq
        subst k
        simp [LifeRun.accept,h,prior] at first
      simp [births,h,different]
    | _ => simp [births,h]

theorem once (ok : run ctx db (left ++ x :: right) = true) (h : x.action = .birth time) :
    births x.key (left ++ x :: right) = [(x,time)] := by
  have opening := (created ok h).2.1
  have tail := (atStep ok).2.2
  have later := noneAfter (k := x.key) (v := issue ctx x time) tail
    (by simp [apply,h,StateJournal.update])
  rw [split,noneBefore opening,show x :: right = [x] ++ right from rfl,split,later]
  simp [births,h]

theorem previous (ok : run ctx db (left ++ x :: right) = true) (action : x.action = .payment j v) :
    (db x.key = some v ∧ births x.key (left ++ x :: right) = []) ∨
    (db x.key = none ∧ ∃ l a t r, left = l ++ a :: r ∧ a.key = x.key ∧ a.action = .birth t ∧
      issue ctx a t = v ∧ births x.key (left ++ x :: right) = [(a,t)]) := by
  rcases origin (atStep ok).1 (paid ok action).1 with prior | ⟨l,a,t,r,eq,key,h,fresh,value⟩
  · exact .inl ⟨prior,noneAfter ok prior⟩
  refine .inr ⟨fresh,l,a,t,r,eq,key,h,value,?_⟩
  rw [eq,List.append_assoc,List.cons_append] at ok ⊢
  rw [← key]
  exact once ok h

end SoraSwap.LifeOnce
