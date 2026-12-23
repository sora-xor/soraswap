/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10TargetFlow

/-!
Construct histories for the positive entrypoint/site pairs. The ordinary
static graph counts a call's continuation as a possible successor. Here a
call must enter its callee and every return consumes the saved address.
The destination can itself be inside a private helper.
-/
namespace SoraSwap.CodeC10Steps
open CodeFlow (Text edges)
open CodeC10Control (instruction)
open CodeC10Flow (Step)
open CodeC10TargetFlow (Reach History)

def advance (t : Text) (pc : Nat) (stack : List Nat) (j : Nat) : Option (List Nat) :=
  match instruction t pc with
  | .call dst => if j = dst then some ((pc+1)::stack) else none
  | .ret => match stack with
    | [] => none
    | head :: rest => if j = head then some rest else none
  | op => if (edges pc op).contains j then some stack else none

def walk (t : Text) (goal pc : Nat) (stack : List Nat) : List Nat → Bool
  | [] => pc == goal
  | j :: path =>
    match advance t pc stack j with
    | none => false
    | some next => walk t goal j next path

def Visit (t : Text) (start goal : Nat) :=
  ∃ stack prior, History t start ⟨goal,stack⟩ prior

variable {t : Text} {start goal pc j : Nat} {stack next path prior : List Nat}

theorem step (ok : advance t pc stack j = some next) : Step t ⟨pc,stack⟩ ⟨j,next⟩ := by
  cases h : instruction t pc with
  | call dst =>
    simp [advance,h] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact .enter h
  | ret =>
    cases stack with
    | nil => simp [advance,h] at ok
    | cons head rest =>
      simp [advance,h] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact .leave h
  | _ =>
    simp [advance,h] at ok
    obtain ⟨mem,rfl⟩ := ok
    exact .ordinary (by simp [h]) (by rw [h]; exact mem)

theorem visited (ok : walk t goal pc stack path = true)
    (before : History t start ⟨pc,stack⟩ prior) : Visit t start goal := by
  induction path generalizing pc stack prior with
  | nil =>
    simp [walk] at ok
    exact ⟨_,_,ok ▸ before⟩
  | cons i rest ih =>
    cases h : advance t pc stack i with
    | none => simp [walk,h] at ok
    | some after =>
      exact ih (by simpa [walk,h] using ok) (.more before (step h))

theorem reached (visit : Visit t start goal) : Reach t start goal := by
  obtain ⟨_,_,path⟩ := visit
  exact (CodeC10TargetFlow.stack (CodeC10TargetFlow.run path)).1

end SoraSwap.CodeC10Steps
