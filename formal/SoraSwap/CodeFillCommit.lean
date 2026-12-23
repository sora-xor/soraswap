/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillPlan
import SoraSwap.CodePoolFills

/-!
Use the cursor and inventory returned by executing the posting block.
Derive the movements separately by decoding the emitted transfer words.
Commit both together, including the case of a rejected later payment.
-/
namespace SoraSwap.CodeFillCommit
open CodeImage (File)
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodePoolExecution (Snapshot receipt)
open CodeFillPlan (run changes)
open CodePoolLedger (decode plan)
open CodePoolWalk (trace)
open CodePoolFills (stage views)
open CodeQuoteEval (Inputs)
open CodeBinWalk (Trace)
open FillHeap (Heap Allocated)
open FillReader (Reg)
open FillRoute (commit opening)
open SwapIntent (Venue)
open SwapFees (Inventory Linked)
open SwapExecution (execute posted)

variable {n : Nat} {x : Loaded} {v : Venue n} {i : Fin n} {e : Inputs} {s : Inventory}
  {q m used paid : Nat} {full : Bool}

def prepare (f : File) (e : Inputs) (v : Venue n) (i : Fin n) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) (old : Heap) (r : Reg) (s : Inventory) :
    Option (FillRoute.Changes n) := do
  let (paid,posted) ← run f e v handle q m full old r s
  let decoded ← decode n handle (trace v.pool q) paid
  return ⟨(decoded.ops.map fun o => Ledger.debit i o.action).sum,decoded.result,
    fun k => some (posted.cursor,posted.inventory k),decoded.ops⟩

theorem prepared (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) (old : Heap) (r : Reg) (linked : Linked v.pool s)
    (region : Allocated (handle (trace v.pool q))) :
    prepare x.file e v i handle q m full old r s =
      (CodePoolLedger.prepare x.file e v handle q m full).map (stage v i s) := by
  rw [prepare,CodeFillPlan.complete image snap handle q m full old r linked region,
    CodePoolLedger.prepared image snap]
  cases execute v.pool q m full with
  | none => rfl
  | some pair =>
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,CodePoolLedger.decoded]
    rfl

theorem committed (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) (old : Heap) (r : Reg) (linked : Linked v.pool s)
    (region : Allocated (handle (trace v.pool q)))
    (auth : Ledger.Admit n) (l : Ledger.State n) (prior : List SwapExecution.Write) :
    let final := CodePoolLedger.commit auth l prior (CodePoolLedger.prepare x.file e v handle q m full)
    commit auth (opening v.pool s l) (prepare x.file e v i handle q m full old r s) =
      ⟨final.1,views v s (final.2.drop prior.length)⟩ := by
  rw [prepared image snap handle q m full old r linked region,
    CodePoolFills.agree image snap handle q m full s old region]
  exact CodePoolFills.committed image snap handle q m full s old region auth l prior

theorem uncharged (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (old : Heap) (r : Reg) (region : Allocated (handle (trace v.pool q)))
    (price : execute v.pool q m full = some (used,paid))
    (bad : ∃ w ∈ posted v.pool q, w.fee ≠ 0 ∧ (s w.key v.base).total = 0)
    (auth : Ledger.Admit n) (l : Ledger.State n) :
    run x.file e v handle q m full old r s = none ∧
      commit auth (opening v.pool s l) (prepare x.file e v i handle q m full old r s) =
        opening v.pool s l := by
  have failed : run x.file e v handle q m full old r s = none := by
    rw [CodeFillPlan.filled image snap handle old r s price,CodeFillPlan.produced image region]
    cases status : CodeFillRun.process v.pool.cfg.baseInput (handle (trace v.pool q)) 0
        v.pool.active s (posted v.pool q) with
    | none => rfl
    | some z =>
      obtain ⟨w,mem,fee,empty⟩ := bad
      have live := ((CodeFillResult.exact _ _ _).mp status).1 w mem
      exact False.elim (Nat.ne_of_gt (live.resolve_left fee) empty)
  exact ⟨failed,by rw [prepare,failed]; rfl⟩

end SoraSwap.CodeFillCommit
