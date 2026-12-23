/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
For a single balance or supply cell, pay each debit before receiving
that operation's credit. A summary stores the least opening amount that
works, and the corresponding closing amount. A prefix's surplus can fund
a suffix. A later credit cannot fund an earlier debit.
-/
namespace SoraSwap.FundingPlan

structure Flow where
  need : Nat
  left : Nat
  deriving DecidableEq, Repr

def empty : Flow := ⟨0,0⟩

def join (x y : Flow) : Flow :=
  ⟨x.need + (y.need - x.left), y.left + (x.left - y.need)⟩

def close (x : Flow) (start : Nat) := start - x.need + x.left

def total {α : Type} (f : α → Flow) : List α → Flow
  | [] => empty
  | x :: xs => join (f x) (total f xs)

variable {α : Type} {f : α → Flow} {x y z : Flow} {s t : Nat}
  {xs ys : List α}

theorem associative (x y z : Flow) : join (join x y) z = join x (join y z) := by
  simp only [join,Flow.mk.injEq]
  omega

theorem append (f : α → Flow) (xs ys : List α) :
    total f (xs ++ ys) = join (total f xs) (total f ys) := by
  induction xs with
  | nil => simp [total,empty,join]
  | cons x xs ih => rw [List.cons_append,total,total,ih,associative]

theorem funded : (join x y).need ≤ s ↔ x.need ≤ s ∧ y.need ≤ close x s := by
  simp only [join,close]
  omega

theorem settle (enough : (join x y).need ≤ s) :
    close (join x y) s = close y (close x s) := by
  simp only [join,close] at *
  omega

theorem exact (ok : x.need ≤ s) :
    close x s = t ↔ t + x.need = s + x.left := by
  unfold close
  omega

def paid (f : α → Flow) (xs : List α) := (xs.map fun a => (f a).need).sum
def received (f : α → Flow) (xs : List α) := (xs.map fun a => (f a).left).sum

theorem net (f : α → Flow) (xs : List α) :
    (total f xs).left + paid f xs = (total f xs).need + received f xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [paid,received,total,join,List.map_cons,List.sum_cons] at *
    omega

theorem equation (ok : (total f xs).need ≤ s) :
    close (total f xs) s + paid f xs = s + received f xs := by
  have := net f xs
  unfold close
  omega

/-- Each test compares the current debit and all earlier debits to
    the opening balance plus strictly earlier credits. -/
def Prefixes (f : α → Flow) (s : Nat) (xs : List α) : Prop :=
  ∀ l a r, xs = l ++ a :: r → paid f l + (f a).need ≤ s + received f l

theorem prefixes : (total f xs).need ≤ s ↔ Prefixes f s xs := by
  constructor
  · intro enough l a r eq
    rw [eq,append,funded] at enough
    have before := equation enough.1
    have here := (funded.mp enough.2).1
    omega
  · induction xs generalizing s with
    | nil => exact fun _ => Nat.zero_le _
    | cons a xs ih =>
      intro ok
      rw [total,funded]
      have first : (f a).need ≤ s := by simpa [paid,received] using ok [] a xs rfl
      refine ⟨first,ih ?_⟩
      intro l b r eq
      have next := ok (a :: l) b r (by rw [eq]; rfl)
      simp only [paid,received,List.map_cons,List.sum_cons,close] at *
      omega

theorem shortfall : s < (total f xs).need ↔
    ∃ l a r, xs = l ++ a :: r ∧ s + received f l < paid f l + (f a).need := by
  rw [← Nat.not_le,prefixes]
  simp [Prefixes]

theorem tight (positive : 0 < (total f xs).need) :
    ∃ l a r, xs = l ++ a :: r ∧
      paid f l + (f a).need = (total f xs).need + received f l := by
  have low : (total f xs).need - 1 < (total f xs).need := by omega
  obtain ⟨l,a,r,cut,bad⟩ := shortfall.mp low
  have good := prefixes.mp (Nat.le_refl (total f xs).need) l a r cut
  exact ⟨l,a,r,cut,by omega⟩

/-- Splitting a batch at any boundary preserves its funding requirement. -/
theorem split (f : α → Flow) (s : Nat) (xs ys : List α) :
    (total f (xs ++ ys)).need ≤ s ↔
      (total f xs).need ≤ s ∧ (total f ys).need ≤ close (total f xs) s := by
  rw [append,funded]

end SoraSwap.FundingPlan
