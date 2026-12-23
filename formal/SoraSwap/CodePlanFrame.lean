/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanStep

/-!
Memory preserved by the planner control interpreter. Offsets are
relative to the 368-byte frame after the prologue. The temporary
option record uses two separate words at 512 and 520. A call returns
one word at 360, whereas a service changes only registers.
-/
namespace SoraSwap.CodePlanFrame
open CodePlanFetch (Program)
open CodePlanMachine (State Flags allow run)

def Protected (i : Nat) : Prop :=
  i < 56 ∨ i = 88 ∨ (168 ≤ i ∧ i < 240) ∨ (248 ≤ i ∧ i < 328) ∨
    (368 ≤ i ∧ i ≠ 512 ∧ i ≠ 520) ∨ i % 8 ≠ 0

variable {s t : State} {c : Flags} {i w pc : Nat}

theorem disjoint (safe : Protected i) : ¬allow pc i ∧ i ≠ 360 := by
  simp [allow,Protected] at *
  omega

theorem service (ok : CodePlanMachine.service c s w = some t) : t.mem = s.mem := by
  unfold CodePlanMachine.service at ok
  split at ok <;> obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok <;> cases eq <;> rfl

theorem call (ok : CodePlanMachine.call c s pc = some t) (away : i ≠ 360) :
    t.mem i = s.mem i := by
  unfold CodePlanMachine.call at ok
  obtain ⟨_,_,body⟩ := Option.bind_eq_some_iff.mp ok
  split at body <;> try contradiction
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp result
  cases eq
  exact ite_eq_right (Ne.symm away)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem step (ok : CodePlanMachine.step c s w = some t)
    (blocked : ¬allow s.pc i) (away : i ≠ 360) : t.mem i = s.mem i := by
  unfold CodePlanMachine.step at ok
  dsimp only [Option.pure_def,Option.bind_eq_bind] at ok
  repeat' first
    | split at ok
    | (rw [Option.bind_eq_some_iff] at ok; obtain ⟨_,h,ok⟩ := ok)
    | contradiction
  all_goals first
    | (rw [Option.some.injEq] at ok; subst t; try rfl)
    | (have eq := call ok away; exact eq)
    | (have eq := service ok; exact congrFun eq i)
  unfold guard at h
  split at h
  · rename_i valid
    simp only [State.store]
    apply ite_eq_right
    intro eq
    exact blocked (eq ▸ valid.1)
  · contradiction

variable {code : Program} {ends : List Nat} {fuel : Nat}

theorem preserved (ok : run code ends c s fuel = some t) (safe : Protected i) :
    t.mem i = s.mem i := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    rw [run] at ok
    split at ok
    · cases ok
      rfl
    · obtain ⟨word,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨u,instruction,done⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨blocked,away⟩ := disjoint (pc := s.pc) safe
      exact (ih done).trans (step instruction blocked away)

structure Same (s t : State) : Prop where
  arguments : ∀ i, i < 56 → t.mem i = s.mem i
  handle : t.mem 88 = s.mem 88
  saved : ∀ i, 248 ≤ i → i < 328 → t.mem i = s.mem i
  outside : ∀ i, 368 ≤ i → i ≠ 512 → i ≠ 520 → t.mem i = s.mem i

theorem frame (ok : run code ends c s fuel = some t) : Same s t := by
  constructor
  · intro i low
    exact preserved ok (.inl low)
  · exact preserved ok (.inr (.inl rfl))
  · intro i lo hi
    exact preserved ok (by unfold Protected; omega)
  · intro i lo first second
    exact preserved ok (by unfold Protected; omega)

end SoraSwap.CodePlanFrame
