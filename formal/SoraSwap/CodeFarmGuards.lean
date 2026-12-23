/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmSelect
import SoraSwap.CodeFarmReplay
import SoraSwap.CodeFarmTrace

/-! Replay from the snapshot and arguments. The caller supplies neither
a path nor a transcript to the interpreter. -/
namespace SoraSwap.CodeFarmGuards
open CodeFarmMachine (Host answer)
open CodeFarmQuestions (required ask Question)
open CodeFarmSelect
open CodePolicy (Loaded)
open CodeFarmSpec (spec)

def reply (f : Input) : Host := fun v => (ask v).map (evaluate f)

def satisfies (f : Input) (p : CodeFarmMachine.Path) :=
  ((Question.fixed,true) :: required p).all fun (q,b) => decide (evaluate f q = b)

set_option maxHeartbeats 2000000

theorem ready (f : Input) : satisfies f (select f) = true := by
  cases act : f.method
  case' root a => cases a
  all_goals simp only [select,act,advance,accrue]
  all_goals try solve | simp [satisfies,required,evaluate,Input.present,act]
  all_goals try solve | cases h : f.owner <;> simp [satisfies,required,evaluate,Input.present,act,h]
  all_goals try solve | cases h : f.definition <;> simp [satisfies,required,evaluate,Input.present,act,h]
  all_goals repeat' split
  all_goals simp [satisfies,required,evaluate,Input.present, *,CodeFarmQuestions.advance,
    CodeFarmQuestions.accrue]
  all_goals first | omega | grind

theorem answers (f : Input) :
    ∀ v ∈ (spec (select f)).log, answer (select f) v = reply f v := by
  apply CodeFarmQuestions.agrees
  intro q b mem
  exact of_decide_eq_true (List.all_eq_true.mp (ready f) (q,b) mem)

def inspect (file : CodeImage.File) (f : Input) :=
  CodeFarmMachine.invoke (CodeFarmBlocks.load file) f.method (reply f)

theorem actual {x : Loaded} (ok : CodeFarmImage.Checked x) (f : Input) :
    inspect x.file f = some (spec (select f)) := by
  have result := CodeFarmTrace.image ok (select f)
  unfold CodeFarmMachine.interpret CodeFarmMachine.execute at result
  rw [frame] at result
  exact (CodeFarmReplay.replay result).2 (answers f)

end SoraSwap.CodeFarmGuards
