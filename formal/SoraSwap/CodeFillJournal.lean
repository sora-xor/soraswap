/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillCommit
import SoraSwap.CodePoolDisclosure

/-!
Replay the authenticated history entry with the compiled posting loop.
Each fee is funded by the opening books. The same invocation supplies
the emitted instructions, visited bins and new ledger and inventory.
-/
namespace SoraSwap.CodeFillJournal
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodeRouteAttribution (History Source)
open CodePoolSettlement (Result venue)
open CodeQuoteEval (Inputs)
open CodeBinWalk (Trace)
open CodeBinTranscript (Row)
open CodePoolExecution (Snapshot)
open CodePoolApproval (caller)
open CodePoolReceipt (wrap prepared)
open CodePoolWalk (trace)
open FillHeap (Heap Allocated)
open FillReader (Reg)
open FillRoute (commit observe)
open SwapHistory (turn)

variable {p : SignerTimeline.Population} {n : Nat} {h : History p n}
  {x router : Loaded} {s : Source p n} {u z : SwapHistory.State n} {host : CodeBinEval.Host}
  {e : Inputs} {t : Trace} {rows : List Row}

def stage (x : Loaded) (h : History p n) (s : Source p n) (u : SwapHistory.State n)
    (e : Inputs) (handle : Trace → Nat) (old : Heap) (r : Reg) :=
  let v := venue h s
  (CodeFillCommit.prepare x.file e v (caller v s.route s.amounts) handle
    s.amounts.amount s.amounts.minimum s.route.full old r (turn v.base u.inventory)).map
      (wrap v s.route s.amounts)

theorem linked (result : Result x router host h s u z t rows) :
    SwapFees.Linked (venue h s).pool (turn (venue h s).base u.inventory) := by
  have current := SwapHistory.inventory result.before.2.1 result.applied.fresh.market.snapshot
  exact current

theorem funded (result : Result x router host h s u z t rows) :
    CodeFillResult.Funded (venue h s).base (turn (venue h s).base u.inventory) t.changes := by
  rw [result.replayed.writes]
  exact CodeFillPlan.witness (linked result) result.replayed.report

theorem identity (image : Checked x) (result : Result x router host h s u z t rows) :
    t = trace (venue h s).pool s.amounts.amount := by
  have valid : BinIndex.Valid (venue h s).pool.ids (venue h s).pool.active (venue h s).pool.step :=
    result.applied.fresh.valid result.before.2.1
  have first := result.cursor
  rw [CodePoolWalk.simulated image.arithmetic] at first
  unfold CodeBinForward.simulate at first
  split at first
  · rw [CodeBinForward.folded valid] at first
    exact (Option.some.inj first).symm
  · contradiction

theorem staged (image : Checked x) (result : Result x router host h s u z t rows)
    (snap : Snapshot (venue h s) e (caller (venue h s) s.route s.amounts))
    (handle : Trace → Nat) (old : Heap) (r : Reg) (region : Allocated (handle t)) :
    stage x h s u e handle old r = some (prepared (venue h s) s u) := by
  rw [identity image result] at region
  have ready := result.replay.proposed e handle snap
  unfold CodePoolApproval.proposal at ready
  simp only [stage,CodeFillCommit.prepared image snap handle _ _ _ old r (linked result) region]
  unfold venue
  rw [ready]
  rfl

theorem settled (image : Checked x) (result : Result x router host h s u z t rows)
    (snap : Snapshot (venue h s) e (caller (venue h s) s.route s.amounts))
    (handle : Trace → Nat) (old : Heap) (r : Reg) (region : Allocated (handle t)) :
    let v := venue h s
    let action := stage x h s u e handle old r
    (∃ draft, action = some draft ∧ draft.ops = s.call.inv.ops ∧
      draft.used = s.amounts.used ∧ draft.paid = s.amounts.paid) ∧
    commit h.pool.market.auth (observe v.base u) action = observe v.base z ∧
    (∀ auth, Ledger.run auth u.ledger s.call.inv.ops = none →
      commit auth (observe v.base u) action = observe v.base u) := by
  obtain ⟨ops,used,paid,after⟩ := CodePoolReceipt.accepted result
  dsimp only
  rw [staged image result snap handle old r region]
  refine ⟨⟨_,rfl,ops,used,paid⟩,after,fun auth fail => ?_⟩
  apply FillRoute.rollback
  intro change eq
  cases eq
  rw [ops]
  exact fail

end SoraSwap.CodeFillJournal
