/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanExecution
import SoraSwap.CodeFillPlan

/-!
Run the private call once at the extracted instruction. Use its actual
heap for the fill action and its returned words in the continuation.
The caller supplies a fresh region, independently of the trace.
-/
namespace SoraSwap.CodePlanInvoke
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodeImage (File)
open CodeQuoteEval (Inputs eval put)
open CodePoolEval (Receipt Planner inner execute prepend)
open CodePoolMachine (extract)
open CodeBinWalk (Trace)
open CodePoolPublic (request one)
open FillHeap (Allocated Heap)
open FillReader (Reg)
open SwapExecution (Pool)
open SwapFees (Inventory)
open SwapIntent (Venue)
open CodePlanExecution (plan)

def planner (f : File) (p : Pool) (b : Nat) (old : Heap) : Planner :=
  fun q m full base =>
    if base = p.cfg.baseInput then (plan f p b q m full old).map Prod.fst else none

def run {n : Nat} (f : File) (e : Inputs) (v : Venue n) (b q m : Nat) (full : Bool)
    (old : Heap) (r : Reg) (s : Inventory) : Option (Receipt × CodeFillRun.Result) := do
  let args := request e q m full v.base
  let .invoke pc dest xs (.fills ptr tail) ← extract f CodePoolABI.direction | none
  guard (pc = 6790 ∧ dest = 7134 ∧
    xs.map (eval e args e.scratch) = [q,m,if full then 1 else 0,if v.base then 1 else 0])
  let ((used,paid,handle),heap) ← plan f v.pool b q m full old
  let t := put e.scratch pc [used,paid,handle]
  let addr := eval e args t ptr
  let posted ← CodeFillRun.execute f v.base heap (FillReader.put r 6 (.raw addr)) v.pool.active s
  let receipt ← execute e (inner f e (planner f v.pool b old)) args none tail t
  return (← one (prepend [.fills addr] receipt),posted)

variable {n : Nat} {x : Loaded} {p : Pool} {v : Venue n} {b : Nat}
    (image : Checked x) (region : Allocated b)
include image region

theorem aligned (links : BinIndex.Valid p.ids p.active p.step) (e : Inputs) (old : Heap) :
    planner x.file p b old = CodePoolWalk.planner x.file e p (fun _ => b) := by
  funext q m full base
  rw [planner,CodePoolWalk.planner,CodePlanExecution.exact image region links,
    CodePoolWalk.exact image e links]
  cases SwapExecution.execute p q m full <;> rfl

theorem quoted (links : BinIndex.Valid v.pool.ids v.pool.active v.pool.step)
    (e : Inputs) (old : Heap) (q m : Nat) (full : Bool) :
    CodePoolEval.view x.file e (planner x.file v.pool b old) q (if v.base then 1 else 0) m full =
      (SwapExecution.execute v.pool q m full).map fun z => ⟨[z.2],[]⟩ := by
  rw [aligned image region links e,CodePoolExecution.quoted image links]

theorem agrees (links : BinIndex.Valid v.pool.ids v.pool.active v.pool.step)
    (e : Inputs) (old : Heap) (q m : Nat) (full : Bool) (r : Reg) (s : Inventory) :
    run x.file e v b q m full old r s =
      CodeFillPlan.run x.file e v (fun _ => b) q m full old r s := by
  rw [run,aligned image region links e,CodePlanExecution.exact image region links,
    CodeFillPlan.run,CodeFillResume.submit,CodeFillResume.resume,image.programs.internal]
  have published := (CodePlanWrites.planned v.pool q old region).1
  unfold CodePoolTable.settle
  generalize CodePoolMachine.Program.branch _ _ _ = tail
  simp only [request,CodeFillPlan.reader,Option.bind_eq_bind,Option.bind_some,
    List.map_cons,List.map_nil,eval,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,guard,ite_true,and_self,Option.pure_def]
  simp only [inner,CodePoolEval.planner,CodePoolWalk.planner,CodePoolWalk.exact image e links]
  cases base : v.base <;> cases full <;>
    simp [Venue.base] at base <;> simp [base]
  all_goals
    cases SwapExecution.execute v.pool q m _ <;> simp [CodePoolEval.result,CodePoolDebit.attach,
      put,published,Option.bind_assoc]

end SoraSwap.CodePlanInvoke
