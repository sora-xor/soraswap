/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueStore

/-! Model the State generation sampled before and after an optimistic
reader. Individual field reads may be separated by arbitrary writer
steps. A writer must reserve both increments before entering. -/
namespace SoraSwap.QueueClock

def modulus : Nat := 2 ^ 64

def beginWrite (g : Nat) :=
  if g % 2 = 0 ∧ g + 2 < modulus then some (g + 1) else none

def stable (before after : Nat) := before == after && after % 2 == 0

def valid (g : Nat) := g + g % 2 < modulus

variable {α : Type}

structure Clock (α : Type) where
  generation : Nat
  value : α

inductive Tick : Clock α → Clock α → Prop
  | wait (x) : Tick x x
  | start {g h v} : beginWrite g = some h → Tick ⟨g,v⟩ ⟨h,v⟩
  | install {g v w} : g % 2 = 1 → Tick ⟨g,v⟩ ⟨g,w⟩
  | close {g v} : g % 2 = 1 → Tick ⟨g,v⟩ ⟨g+1,v⟩

inductive Path : Clock α → Clock α → Prop
  | refl (x) : Path x x
  | cons {x y z} : Tick x y → Path y z → Path x z

variable {x y z : Clock α} {g h : Nat}

theorem enter : beginWrite g = some h ↔
    g % 2 = 0 ∧ g + 2 < modulus ∧ h = g + 1 := by
  simp [beginWrite,eq_comm,and_assoc]

theorem exhausted (last : modulus ≤ g + 2) : beginWrite g = none := by
  simp [beginWrite,Nat.not_lt.mpr last]

theorem accepted : stable g h = true ↔ g = h ∧ h % 2 = 0 := by
  simp [stable]

theorem append (left : Path x y) (right : Path y z) : Path x z := by
  induction left with
  | refl => exact right
  | cons t _ ih => exact .cons t (ih right)

theorem advance (step : Tick x y) (ok : valid x.generation) :
    valid y.generation ∧ x.generation ≤ y.generation := by
  cases step with
  | wait => exact ⟨ok,Nat.le_refl _⟩
  | install => exact ⟨ok,Nat.le_refl _⟩
  | start h =>
    have started := enter.mp h
    simp only [valid] at ok ⊢
    omega
  | close odd =>
    simp only [valid] at ok ⊢
    omega

theorem monotone (steps : Path x y) (ok : valid x.generation) :
    valid y.generation ∧ x.generation ≤ y.generation := by
  induction steps with
  | refl => exact ⟨ok,Nat.le_refl _⟩
  | cons t _ ih =>
    obtain ⟨next,le⟩ := advance t ok
    exact ⟨(ih next).1,Nat.le_trans le (ih next).2⟩

theorem unchanged (steps : Path x y) (ok : valid x.generation)
    (seen : stable x.generation y.generation) : x = y := by
  induction steps with
  | refl => rfl
  | @cons x u y t steps ih =>
    obtain ⟨next,le⟩ := advance t ok
    have tail := (monotone steps next).2
    obtain ⟨same,even⟩ := accepted.mp seen
    have eq : x = u := by
      cases t with
      | wait => rfl
      | start h =>
        have start := enter.mp h
        simp only at le tail same
        omega
      | install odd | close odd =>
        simp only at le tail same
        omega
    subst u
    exact ih next seen

theorem between (left : Path x y) (right : Path y z) (ok : valid x.generation)
    (seen : stable x.generation z.generation) : x = y ∧ y = z := by
  obtain ⟨next,le⟩ := monotone left ok
  have tail := (monotone right next).2
  have eq := accepted.mp seen
  exact ⟨unchanged left ok (accepted.mpr (by omega)),unchanged right next (accepted.mpr (by omega))⟩

theorem retry (left : Path x y) (right : Path y z) (ok : valid x.generation)
    (busy : y.generation % 2 = 1) : stable x.generation z.generation = false := by
  apply Bool.eq_false_iff.mpr
  intro same
  have endEven := (accepted.mp same).2
  rw [(between left right ok same).2] at busy
  omega

end SoraSwap.QueueClock
