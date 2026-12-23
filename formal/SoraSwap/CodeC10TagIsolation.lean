/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10TagMachine

/-! Noninterference for the data projection, including failed tag checks,
reservation refusals, writes that split private intervals, and loads that
overwrite their own base register. -/
namespace SoraSwap.CodeC10TagIsolation
open CodeC10TagMachine (Event address fetch save receive step run ready replay)
open CodeC10TagStage (Stage Pair files replaced push together)
open CodeC10TagRegisters (write written)
open CodeC10Region (Store)
open CodeC10ScrubState (Image)

inductive Matching : Event → Event → Prop where
  | fixed (e : Event) : Matching e e
  | input {w v : Store} {slots : Nat} : w.range = v.range →
      Matching (.receive w slots) (.receive v slots)

inductive Parallel : List Event → List Event → Prop where
  | nil : Parallel [] []
  | cons {e f es fs} : Matching e f → Parallel es fs → Parallel (e::es) (f::fs)

variable {p q : Stage} {s t : Image} {a x r d slots : Nat} {k : Int}
    {w v : Store} {e f : Event} {es fs : List Event}

theorem publicWord (h : Pair p q)
    (ok : CodeC10TagMemory.load true p.vm.labels p.vm.layout.top a 8 = some false) :
    CodeC10WordMemory.load p.vm.mem a = CodeC10WordMemory.load q.vm.mem a := by
  have free := ((CodeC10TagMemory.clear h.ordered).mp ok).2
  apply CodeC10WordMemory.sameLoad
  intro i hit
  simp only [CodeC10Region.inside,CodeC10WordMemory.window,Bool.and_eq_true] at hit
  exact h.same.live i (free i (of_decide_eq_true hit.1) (of_decide_eq_true hit.2))

theorem fetched (h : Pair p q) :
    Option.Rel Pair (fetch p d x k) (fetch q d x k) := by
  by_cases pub : p.vm.regs.tags x = false
  · have addr : address p x k = address q x k := CodeC10TagRegisters.address (files h) pub k
    simp only [fetch,← addr,← h.same.tags,← h.same.labels,← h.same.layout]
    split
    · rename_i ok
      cases pass : CodeC10TagMemory.load true p.vm.labels p.vm.layout.top (address p x k) 8 with
      | none => exact .none
      | some tag =>
        refine .some (replaced h (written (files h) ok.1 ?_))
        intro off
        rw [off] at pass
        exact publicWord h pass
    · exact .none
  · simp only [fetch,← h.same.tags,pub,Bool.true_eq_false,false_and,and_false,ite_false]
    exact .none

theorem saved (h : Pair p q) :
    Option.Rel Pair (save p r x k slots) (save q r x k slots) := by
  by_cases pub : p.vm.regs.tags x = false
  · have addr : address p x k = address q x k := CodeC10TagRegisters.address (files h) pub k
    simp only [save,← addr,← h.same.tags,← h.same.layout]
    split
    · apply together h
      · simp only [CodeC10WordMemory.deposit,CodeC10TagRegisters.address (files h) pub k]
        rfl
      · intro off
        simp only [CodeC10WordMemory.deposit,CodeC10TagRegisters.address (files h) pub k,
          CodeC10TagRegisters.reads (files h) off]
    · exact .none
  · simp only [save,← h.same.tags,pub,Bool.true_eq_false,false_and,and_false,ite_false]
    exact .none

theorem received (h : Pair p q) (span : w.range = v.range) :
    Option.Rel Pair (receive p w slots) (receive q v slots) := by
  simp only [receive,h.same.layout,h.same.tags,span]
  split
  · have go := together (slots := slots) (tag := true) h span (by simp)
    generalize push p w true slots = l, push q v true slots = r' at *
    cases go with
    | none => exact .none
    | some eq => exact .some (replaced eq (written (files eq) (by decide) (by simp)))
  · exact .none

theorem fixed (h : Pair p q) (e : Event) : Option.Rel Pair (step p e) (step q e) := by
  cases e with
  | binary op d x y =>
    simp only [step]
    split
    · rename_i ok
      exact .some (replaced h (CodeC10TagRegisters.joined (files h) ok.1 op x y))
    · exact .none
  | immediate op d x k =>
    simp only [step]
    split
    · rename_i ok
      exact .some (replaced h (CodeC10TagRegisters.unary (files h) ok.1 op x k))
    · exact .none
  | constant d v =>
    simp only [step]
    split
    · rename_i ok
      exact .some (replaced h (written (files h) ok fun _ => rfl))
    · exact .none
  | load => exact fetched h
  | store => exact saved h
  | receive => exact received h rfl
  | publish => exact together h rfl (fun _ => rfl)
  | requirePublic =>
    simp only [step,h.same.tags]
    split
    · exact .some h
    · exact .none

theorem related (h : Pair p q) (events : Matching e f) :
    Option.Rel Pair (step p e) (step q f) := by
  cases events with
  | fixed e => exact fixed h e
  | input span => exact received h span

theorem paired (h : Pair p q) (events : Parallel es fs) :
    Option.Rel Pair (run p es) (run q fs) := by
  induction events generalizing p q with
  | nil => exact .some h
  | @cons e f es fs event _ ih =>
    rw [run,run]
    have same := related h event
    generalize step p e = l, step q f = r' at *
    cases same with
    | none => exact .none
    | some eq => exact ih eq

def Same (s t : Image) :=
  s.zk = t.zk ∧ CodeC10ScrubIsolation.Same s t

theorem readyTogether (h : Same s t) : ready s = ready t := by
  have equal : CodeC10ScrubState.accept s = CodeC10ScrubState.accept t := by
    apply Bool.eq_iff_iff.mpr
    rw [CodeC10ScrubState.accepted,CodeC10ScrubState.accepted,CodeC10ScrubIsolation.valid h.2]
  simp only [ready,CodeC10ScrubReplay.withinBounds,equal,h.1,h.2.layout,h.2.size,h.2.labels]

theorem isolated (h : Same s t) (events : Parallel es fs) :
    Option.Rel Pair (replay s es) (replay t fs) := by
  rw [replay,replay,← readyTogether h]
  split
  · rename_i ok
    exact paired ⟨h.2,CodeC10TagMachine.ordered (CodeC10TagMachine.opened ok)⟩ events
  · exact .none

end SoraSwap.CodeC10TagIsolation
