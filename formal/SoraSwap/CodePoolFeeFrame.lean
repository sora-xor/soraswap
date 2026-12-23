/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillCredit

/-!
Frame preservation for the fee helper, including the two getters and
the paths that signal a zero divisor. No condition on fee values or on
the caller's other stack contents is needed.
-/
namespace SoraSwap.CodePoolFeeFrame
open FillCredit (State Cell Conditions Outcome dispatch move finish run reg)

variable {s t : State} {w k : Nat} {c : Conditions}

set_option maxHeartbeats 1200000 in
theorem service (ok : dispatch s w c = some t) : t.memory = s.memory := by
  unfold dispatch at ok
  dsimp only [Option.pure_def] at ok
  repeat' first | split at ok | (cases ok <;> rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem instruction (ok : move s w c = some t)
    (lo : 176 ≤ k) (hi : k < 400) (outside : k ≠ 368) :
    t.memory k = s.memory k := by
  unfold move at ok
  dsimp only [Option.pure_def,Option.bind_eq_bind] at ok
  repeat' first
    | split at ok
    | (simp only [Option.bind_eq_some_iff] at ok; obtain ⟨_,_,ok⟩ := ok)
    | exact congrFun (service ok) k
  all_goals simp only [Option.some.injEq,reduceCtorEq] at ok
  all_goals first | exact False.elim ok | rw [← ok]
  all_goals simp only [FillCredit.put]
  all_goals split <;> first | rfl | omega

/-- Keep the terminal machine state as well as the original outcome. -/
def replay (c : Conditions) (code : Nat → Option Nat) (s : State) :
    Nat → Option (Outcome × State)
  | 0 => none
  | fuel + 1 => do
    if s.fault then return (.zeroDivisor s.log,s)
    let word ← code s.pc
    if word = 0x48004000 ∧ reg s 1 = .raw 6867 then
      return (← finish s,s)
    replay c code (← move s word c) fuel

def Same (s t : State) :=
  ∀ n, n < 224 → n ≠ 192 → t.memory (176+n) = s.memory (176+n)

theorem terminal (code : Nat → Option Nat) {fuel : Nat} {out : Outcome}
    (ok : run c code s fuel = some out) :
    ∃ final, replay c code s fuel = some (out,final) ∧ Same s final := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    rw [run] at ok
    rw [replay]
    by_cases fault : s.fault = true
    · simp only [fault,ite_true,Option.pure_def,Option.some.injEq] at ok
      exact ⟨s,by simp [fault,ok],fun _ _ _ => rfl⟩
    simp only [ite_eq_right fault,Option.bind_eq_bind] at ok ⊢
    obtain ⟨word,fetch,rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [fetch,Option.bind_some]
    by_cases ret : word = 0x48004000 ∧ reg s 1 = .raw 6867
    · rw [ite_eq_left ret] at rest ⊢
      exact ⟨s,by rw [rest,Option.bind_some]; rfl,fun _ _ _ => rfl⟩
    rw [ite_eq_right ret] at rest ⊢
    obtain ⟨next,step,done⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨final,endState,same⟩ := ih done
    refine ⟨final,by rw [step,Option.bind_some,endState],fun n limit other => ?_⟩
    exact (same n limit other).trans (instruction step (by omega) (by omega) (by omega))

theorem recorded (c : Conditions) :
    ∃ final, replay c FillCredit.program FillCredit.initial 256 =
      some (FillCredit.expected c,final) ∧ Same FillCredit.initial final :=
  terminal _ (FillCredit.trace c)

end SoraSwap.CodePoolFeeFrame
