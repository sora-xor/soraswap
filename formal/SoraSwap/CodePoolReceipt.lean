/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolFills
import SoraSwap.CodePoolSettlement

/-!
Commit one draft for both the direct and routed cases. A routed call
encloses the two pool movements with the trader's debit and credit.
Use the handle from the same proposal to recover the ordered writes
and the resulting inventory in the signed history.
-/
namespace SoraSwap.CodePoolReceipt
open CodePolicy (Loaded)
open CodeQuoteEval (Inputs)
open CodeBinWalk (Trace)
open CodeBinTranscript (Row)
open CodePoolSettlement (Result venue)
open CodePoolApproval (caller expected)
open CodePoolExecution (Snapshot)
open CodePoolFills (stage selector)
open CodeRouteAttribution (History Source)
open FillRoute (observe)
open SwapHistory (turn)
open SwapIntent (Route Quote Venue)

variable {p : SignerTimeline.Population} {n : Nat} {h : History p n}
  {x router : Loaded} {s : Source p n} {u z : SwapHistory.State n} {host : CodeBinEval.Host}
  {e : Inputs} {t : Trace} {rows : List Row}

def wrap (v : Venue n) (r : Route) (q : Quote n) (a : FillRoute.Changes n) : FillRoute.Changes n :=
  {a with ops := CodePoolApproval.enclose v r q ⟨a.paid,[],a.ops⟩}

def draft (v : Venue n) (s : Source p n) (u : SwapHistory.State n) (base : Nat) (old : FillHeap.Heap) :=
  (FillRoute.prepare v.pool (CodePoolFills.caller v (caller v s.route s.amounts))
    (selector v s.route.full) s.amounts.amount s.amounts.minimum base
    (turn v.base u.inventory) old).map (wrap v s.route s.amounts)

def prepared (v : Venue n) (s : Source p n) (u : SwapHistory.State n) :=
  wrap v s.route s.amounts (stage v (caller v s.route s.amounts) (turn v.base u.inventory)
    (expected v s.route s.amounts))

theorem accepted (result : Result x router host h s u z t rows) :
    let v := venue h s
    let d := prepared v s u
    d.ops = s.call.inv.ops ∧ d.used = s.amounts.used ∧ d.paid = s.amounts.paid ∧
      FillRoute.commit h.pool.market.auth (observe v.base u) (some d) = observe v.base z := by
  dsimp only
  have ops : (prepared (venue h s) s u).ops = s.call.inv.ops := result.replay.ordered
  have different : caller (venue h s) s.route s.amounts ≠ (venue h s).vault := by
    unfold caller
    split
    · rename_i via
      exact (result.applied.priced.middle via).2
    · exact result.applied.priced.outside
  refine ⟨ops,?_,rfl,?_⟩
  · simp only [prepared,wrap,expected,CodePoolFills.staged different]
    rfl
  · have posting := FillRoute.observed u (venue h s).pool s.amounts.amount z.ledger
    have update : z = SwapHistory.swapped u (venue h s).pool s.amounts.amount z.ledger :=
      result.applied.update
    rw [← update] at posting
    have run : Ledger.run h.pool.market.auth u.ledger s.call.inv.ops = some z.ledger :=
      result.applied.ledger
    rw [FillRoute.commit,ops]
    change (match Ledger.run h.pool.market.auth u.ledger s.call.inv.ops with
      | none => observe (venue h s).base u
      | some l => ⟨l,(prepared (venue h s) s u).reads⟩) = _
    rw [run]
    exact posting.symm

theorem published (image : CodePoolBundle.Checked x)
    (result : Result x router host h s u z t rows)
    (snap : Snapshot (venue h s) e (caller (venue h s) s.route s.amounts))
    (handle : Trace → Nat) (old : FillHeap.Heap)
    (region : FillHeap.Allocated (handle t)) :
    let v := venue h s
    let d := draft v s u (handle t) old
    d = some (prepared v s u) ∧
    FillRoute.commit h.pool.market.auth (observe v.base u) d = observe v.base z ∧
    ∃ memory, FillHeap.publish (handle t) (FillHeap.init (handle t) old) t.changes = some memory ∧
      FillHeap.Frame (handle t) t.changes.length old memory ∧
      ∀ r : FillReader.Reg, r 6 = .raw (handle t) →
        FillReader.collect memory r = some t.changes ∧
        FillPosting.project memory r v.pool (turn v.base u.inventory) = (observe v.base z).views := by
  dsimp only
  have proposed := result.replay.proposed e handle snap
  have run := result.applied.priced.executed
  change SwapExecution.execute (venue h s).pool _ _ _ = _ at run
  have code := CodePoolWalk.exact image e snap.links handle s.amounts.amount s.amounts.minimum s.route.full
  rw [run,Option.map_some] at code
  have first := (CodePoolWalk.paid image e snap.links handle _ _ _ _ _ _ code).1
  have same := Option.some.inj (result.cursor.symm.trans first)
  rw [same] at region
  obtain ⟨ready,mem,pub,frame,reads⟩ := CodePoolFills.ordered image snap handle _ _ _
    (turn (venue h s).base u.inventory) old region proposed
  have ok : draft (venue h s) s u (handle t) old = some (prepared (venue h s) s u) := by
    rw [draft,same,ready]
    rfl
  rw [ok]
  refine ⟨rfl,(accepted result).2.2.2,mem,?_,?_,?_⟩
  · rw [result.replayed.writes,same]
    exact pub
  · rw [result.replayed.writes,same]
    exact frame
  · intro r ptr
    rw [same] at ptr
    obtain ⟨collected,read⟩ := reads r ptr
    refine ⟨?_,?_⟩
    · rw [result.replayed.writes]
      exact collected
    · have posting := FillRoute.observed u (venue h s).pool s.amounts.amount z.ledger
      have update : z = SwapHistory.swapped u (venue h s).pool s.amounts.amount z.ledger :=
        result.applied.update
      rw [← update] at posting
      exact read.trans (congrArg FillRoute.Snapshot.views posting.symm)

end SoraSwap.CodePoolReceipt
