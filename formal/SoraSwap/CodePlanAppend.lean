/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanDecisions
import SoraSwap.CodePlanWrites

/-!
Run the candidate block from the image on the current heap. Feed its
returned balance and output directly into the next iteration. Visits,
deposit totals and the logical list are proof observations.
-/
namespace SoraSwap.CodePlanAppend
open CodeImage (File)
open CodePlanImage (Verified)
open CodePlanFetch (read select)
open CodeBinWalk (Trace)
open CodeBinAccumulator (push)
open CodePlanHeap (produce stores)
open FillHeap (Allocated Heap)
open FillShape (applyStores)
open SwapExecution (Pool Write)

def execute (f : File) (p : Pool) (b : Nat) (m : Heap) (s : Trace)
    (k : Int) (gross out : Nat) : Option (Trace × Heap) := do
  let x : FillPublish.Candidate := ⟨k,gross,out,s.plan.remaining,s.plan.output⟩
  let .raw n := m b | none
  let .accepted ops left paid ← FillPush.run (select (read f CodePlanFetch.push))
    (CodePlanWrites.tests p x n) FillPush.initial 320 | none
  let rem ← FillPublish.values p x left
  let acc ← FillPublish.values p x paid
  let writes ← ops.mapM (CodePlanWrites.resolve p x b n)
  let t := push p s k gross out
  return ({t with plan := {t.plan with remaining := rem, output := acc}}, applyStores m writes)

theorem extend (b i : Nat) (ws : List Write) (w : Write) :
    stores b i (ws ++ [w]) = stores b i ws ++ FillShape.writes b (i + ws.length) w := by
  induction ws generalizing i with
  | nil => simp [stores]
  | cons v vs ih =>
    simp only [List.cons_append,stores,ih,List.length_cons,List.append_assoc]
    rw [show i + 1 + vs.length = i + (vs.length+1) by omega]

theorem appended (b : Nat) (old : Heap) (ws : List Write) (w : Write) :
    produce b old (ws ++ [w]) =
      applyStores (produce b old ws) (FillShape.writes b ws.length w) := by
  simp only [produce,extend,Nat.zero_add,applyStores,List.foldl_append]

theorem executed {f : File} (image : Verified f) {b : Nat} (region : Allocated b) (p : Pool)
    (old : Heap) (s : Trace) (k : Int) (gross out : Nat) (room : s.changes.length ≤ 64) :
    let t := push p s k gross out
    execute f p b (produce b old s.changes) s k gross out =
      if 64 < t.changes.length then none else some (t,produce b old t.changes) := by
  have count := (CodePlanHeap.produced region old room).rep.count
  simp only [execute,CodePlanFetch.exact image (blocks := CodePlanFetch.push) (by decide +kernel),
    CodePlanFetch.push_eq,count,FillPush.trace,FillPush.expected,CodePlanWrites.tests,
    Bool.and_eq_true,decide_eq_true_eq]
  by_cases trade : 0 < gross ∧ 0 < out
  · by_cases space : s.changes.length < 64
    · have fits : ¬64 < s.changes.length + 1 := by omega
      simp [push,trade.1,trade.2,space,FillPublish.values,CodePlanWrites.physical,appended,fits]
    · have over : 64 < s.changes.length + 1 := by omega
      simp [push,trade.1,trade.2,space,over]
  · simp [push,trade,FillPublish.values,applyStores,Nat.not_lt.mpr room]

end SoraSwap.CodePlanAppend
