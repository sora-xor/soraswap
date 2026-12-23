/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanIsolation
import SoraSwap.CodePlanSettlement
import SoraSwap.CodeFillIsolation

/-!
Extend independence from unobservable records to the continuation and
decoded ledger proposal. The only write list consumed here comes from
posting. A reconstructed trace passed to the transfer decoder does not
contribute any reserve values.
-/
namespace SoraSwap.CodePlanEnvironment
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodeQuoteEval (Inputs)
open CodePoolEval (Receipt)
open CodeBinWalk (Trace)
open CodePlanInvoke (run planner)
open CodePlanSettlement (prepare)
open SwapArithmetic (Snapshot)
open SwapIntent (Venue)
open SwapFees (Inventory)
open FillHeap (Allocated Heap)
open FillReader (Reg)

variable {n : Nat} {x : Loaded} {v : Venue n} {b : Nat}
  {read : Int → Snapshot} {step : Int → Int}

def replace (v : Venue n) (read : Int → Snapshot) (step : Int → Int) : Venue n :=
  {v with pool := {v.pool with read,step}}

def stage (i : Fin n) (b : Nat) (t : Trace) (r : Receipt) (posted : CodeFillRun.Result) :
    Option (FillRoute.Changes n) := do
  let d ← CodePoolLedger.decode n (fun _ => b) t r
  return ⟨(d.ops.map fun o => Ledger.debit i o.action).sum,d.result,
    fun k => some (posted.cursor,posted.inventory k),d.ops⟩

theorem decoded (i : Fin n) (b : Nat) (t u : Trace) (r : Receipt) (z : CodeFillRun.Result) :
    stage i b t r z = stage i b u r z := by
  unfold stage CodePoolLedger.decode
  simp only [Option.bind_eq_bind,Option.pure_def]
  split <;> try rfl
  split <;> try rfl
  simp only [Option.bind_assoc,Option.bind_some]

variable (image : Checked x) (region : Allocated b)
  (prices : ∀ k ∈ v.pool.ids, read k = v.pool.read k)
  (links : ∀ k, k ∈ v.pool.ids ∨ k = v.pool.active → step k = v.pool.step k)
include image region prices links

theorem invoked (e : Inputs) (q m : Nat) (full : Bool) (old : Heap) (r : Reg) (s : Inventory) :
    run x.file e (replace v read step) b q m full old r s = run x.file e v b q m full old r s := by
  have eq : planner x.file (replace v read step).pool b old = planner x.file v.pool b old := by
    funext a l g d
    simp only [planner,replace,CodePlanIsolation.independent prices links image region]
  have single := CodePlanIsolation.independent prices links image region q m full old
  simp only [run,eq,image.programs.internal,CodePoolTable.settle,Option.bind_eq_bind,Option.bind_some]
  simp only [replace,single,Venue.base,CodePoolPublic.request,CodeQuoteEval.eval,List.map_cons,
    List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    and_self,guard,ite_true,Option.pure_def,Option.bind_some]
  rfl

theorem prepared (e : Inputs) (i : Fin n) (q m : Nat) (full : Bool) (old : Heap) (r : Reg)
    (s : Inventory) :
    prepare x.file e (replace v read step) i b q m full old r s =
      prepare x.file e v i b q m full old r s := by
  simp only [prepare,invoked image region prices links,Option.bind_eq_bind]
  apply congrArg (Option.bind (run x.file e v b q m full old r s))
  funext pair
  exact decoded i b (CodePoolWalk.trace (replace v read step).pool q)
    (CodePoolWalk.trace v.pool q) pair.1 pair.2

end SoraSwap.CodePlanEnvironment
