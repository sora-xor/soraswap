/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillResult
import SoraSwap.CodePoolExecution

/-!
Interpret the recovered private plan call and the fill action before
running either transfer. Projection agrees with the original receipt
semantics whenever the fill interpreter accepts the returned handle.
-/
namespace SoraSwap.CodeFillResume
open CodeImage (File)
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodePoolExecution (Snapshot)
open CodePoolEval (Receipt Planner inner execute prepend)
open CodePoolMachine (extract)
open CodePoolPublic (request one)
open CodeQuoteEval (Inputs eval put)
open CodeFillRun (Result)
open CodeBinWalk (Trace)
open SwapIntent (Venue)

abbrev Reader := Nat → Option Result

def resume (f : File) (e : Inputs) (p : Planner) (args : List Nat) (read : Reader) :
    Option (Receipt × Result) := do
  let .invoke pc dest xs (.fills ptr tail) ← extract f CodePoolABI.direction | none
  guard (pc = 6790 ∧ dest = 7134)
  let call := inner f e p
  let r ← call pc dest (xs.map (eval e args e.scratch))
  guard (r.values.length = 3 ∧ r.actions = [])
  let t := put e.scratch pc r.values
  let handle := eval e args t ptr
  let posted ← read handle
  let paid ← execute e call args none tail t
  return (prepend [.fills handle] paid,posted)

def project (read : Reader) (r : Receipt) : Option (Receipt × Result) := do
  let .fills ptr :: _ := r.actions | none
  return (r,← read ptr)

def submit {n : Nat} (f : File) (e : Inputs) (v : Venue n) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) (read : Reader) : Option (Receipt × Result) := do
  let (paid,posted) ← resume f e (CodePoolWalk.planner f e v.pool handle)
    (request e q m full v.base) read
  return (← one paid,posted)

variable {f : File} {n : Nat} {x : Loaded} {e : Inputs} {i : Fin n} {v : Venue n}

theorem silent {p : Planner} {args : List Nat} {r : Receipt}
    (ok : CodePoolEval.planner p args = some r) :
    r.values.length = 3 ∧ r.actions = [] := by
  unfold CodePoolEval.planner at ok
  split at ok
  · split at ok
    · obtain ⟨words,_,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact ⟨rfl,rfl⟩
    · contradiction
  · contradiction

theorem paired (ok : CodePoolTable.Verified f) (e : Inputs) (p : Planner)
    (args : List Nat) (read : Reader) :
    resume f e p args read = (CodePoolEval.settle f e p args).bind (project read) := by
  rw [resume,CodePoolEval.settle,ok.internal]
  unfold CodePoolTable.settle
  generalize CodePoolMachine.Program.branch _ _ _ = continuation
  simp only [Option.bind_eq_bind,Option.bind_some,execute,
    inner,guard,ite_true,true_and,Option.pure_def]
  generalize h : CodePoolEval.planner p _ = answer
  cases answer with
  | none => rfl
  | some r =>
    obtain ⟨width,clean⟩ := silent h
    simp only [width,clean,ite_true,and_self,Option.bind_some]
    generalize execute _ _ _ _ _ _ = tail
    cases tail with
    | none => simp
    | some paid =>
      simp only [Option.bind_some,prepend,List.nil_append,List.cons_append,project,Option.bind_eq_bind,Option.pure_def]

theorem checked (image : Checked x) (snap : Snapshot v e i)
    (handle : Trace → Nat) (q m : Nat) (full : Bool) (read : Reader) :
    submit x.file e v handle q m full read =
      (CodePoolExecution.submit x.file e v handle q m full).bind (project read) := by
  rw [submit,paired image.programs,CodePoolExecution.expanded image snap]
  cases CodePoolEval.settle x.file e (CodePoolWalk.planner x.file e v.pool handle)
      (request e q m full v.base) with
  | none => rfl
  | some r =>
    obtain ⟨values,actions⟩ := r
    by_cases width : values.length = 1
    all_goals
      cases actions with
      | nil => simp [project,one,width]
      | cons a tail =>
        cases a with
        | transfer => simp [project,one,width]
        | fills ptr =>
          cases yes : read ptr <;> simp [project,one,width,yes]

end SoraSwap.CodeFillResume
