/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanInvoke
import SoraSwap.CodeFillEvidence

/-!
The reconstructed private plan supplies the exact physical records
consumed by posting. On ledger rejection even an already-prepared
inventory and cursor are discarded with the payment instructions.
-/
namespace SoraSwap.CodePlanSettlement
open CodeImage (File)
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodePoolExecution (Snapshot)
open CodePoolLedger (decode)
open CodePoolWalk (trace)
open CodeQuoteEval (Inputs)
open FillHeap (Heap Allocated)
open FillReader (Reg)
open FillRoute (commit opening)
open SwapIntent (Venue)
open SwapFees (Inventory Linked)
open CodePlanInvoke (run)
open SwapExecution (execute posted)
open CodeFillBatch (Payment)
open CodePoolSettlement (venue)
open CodePoolApproval (caller)
open SwapHistory (turn)

variable {n : Nat} {x : Loaded} {v : Venue n} {i : Fin n} {e : Inputs} {s : Inventory}
  {b q m used paid : Nat} {full : Bool}

def prepare (f : File) (e : Inputs) (v : Venue n) (i : Fin n) (b q m : Nat)
    (full : Bool) (old : Heap) (r : Reg) (s : Inventory) : Option (FillRoute.Changes n) := do
  let (paid,posted) ← run f e v b q m full old r s
  let decoded ← decode n (fun _ => b) (trace v.pool q) paid
  return ⟨(decoded.ops.map fun o => Ledger.debit i o.action).sum,decoded.result,
    fun k => some (posted.cursor,posted.inventory k),decoded.ops⟩

theorem prepared (image : Checked x) (snap : Snapshot v e i) (region : Allocated b)
    (q m : Nat) (full : Bool) (old : Heap) (r : Reg) (s : Inventory) :
    prepare x.file e v i b q m full old r s =
      CodeFillCommit.prepare x.file e v i (fun _ => b) q m full old r s := by
  rw [prepare,CodePlanInvoke.agrees image region snap.links]
  rfl

theorem committed (image : Checked x) (snap : Snapshot v e i) (region : Allocated b)
    (q m : Nat) (full : Bool) (old : Heap) (r : Reg) (linked : Linked v.pool s)
    (auth : Ledger.Admit n) (l : Ledger.State n) (prior : List SwapExecution.Write) :
    let final := CodePoolLedger.commit auth l prior (CodePoolLedger.prepare x.file e v (fun _ => b) q m full)
    commit auth (opening v.pool s l) (prepare x.file e v i b q m full old r s) =
      ⟨final.1,CodePoolFills.views v s (final.2.drop prior.length)⟩ := by
  rw [prepared image snap region]
  exact CodeFillCommit.committed image snap _ q m full old r linked region auth l prior

theorem uncharged (image : Checked x) (snap : Snapshot v e i) (region : Allocated b)
    (old : Heap) (r : Reg) (price : execute v.pool q m full = some (used,paid))
    (bad : ∃ w ∈ posted v.pool q, w.fee ≠ 0 ∧ (s w.key v.base).total = 0)
    (auth : Ledger.Admit n) (l : Ledger.State n) :
    run x.file e v b q m full old r s = none ∧
      commit auth (opening v.pool s l) (prepare x.file e v i b q m full old r s) =
        opening v.pool s l := by
  rw [prepared image snap region,CodePlanInvoke.agrees image region snap.links]
  exact CodeFillCommit.uncharged image snap (fun _ => b) old r region price bad auth l

def stage (a : Payment) :=
  let v := venue a.h a.s
  (prepare a.x.file a.e v (caller v a.s.route a.s.amounts) (a.handle a.t)
    a.s.amounts.amount a.s.amounts.minimum a.s.route.full a.old a.r (turn v.base a.u.inventory)).map
    (CodePoolReceipt.wrap v a.s.route a.s.amounts)

theorem settled (a : Payment) :
    let v := venue a.h a.s
    (∃ draft, stage a = some draft ∧ draft.ops = a.s.call.inv.ops ∧
      draft.used = a.s.amounts.used ∧ draft.paid = a.s.amounts.paid) ∧
    commit a.h.pool.market.auth (FillRoute.observe v.base a.u) (stage a) = FillRoute.observe v.base a.z ∧
    (∀ auth, Ledger.run auth a.u.ledger a.s.call.inv.ops = none →
      commit auth (FillRoute.observe v.base a.u) (stage a) = FillRoute.observe v.base a.u) := by
  simp only [stage,prepared a.image a.snap a.region]
  exact CodeFillJournal.settled a.image a.result a.snap (fun _ => a.handle a.t) a.old a.r a.region

end SoraSwap.CodePlanSettlement
