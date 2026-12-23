/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillJournal
import SoraSwap.CodeFillBounds

/-!
Read footprint and observable fields of the same payment. Absolute
pointer values are private to the interpreter. The payload offsets are
determined by the number of published rows, even on a relocated heap.
-/
namespace SoraSwap.CodeFillVisibility
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodeRouteAttribution (History Source)
open CodePoolSettlement (Result venue)
open CodePoolExecution (Snapshot)
open CodeQuoteEval (Inputs)
open CodeBinWalk (Trace)
open CodeBinTranscript (Row)
open CodePoolApproval (caller enclose)
open CodePoolPrivacy (Chunks chunks projected)
open CodePublicFrame (Names)
open CodeFillBounds (Safe relative)
open CodeFillJournal (linked)
open CodeFillPlan (run changes)
open FillHeap (Heap Allocated)
open FillReader (Reg)
open SwapHistory (turn)

variable {p : SignerTimeline.Population} {n : Nat} {h : History p n}
  {x router : Loaded} {s : Source p n} {u z : SwapHistory.State n} {host : CodeBinEval.Host}
  {e : Inputs} {t : Trace} {rows : List Row}

def interpret (x : Loaded) (h : History p n) (s : Source p n) (u : SwapHistory.State n)
    (e : Inputs) (handle : Trace → Nat) (old : Heap) (r : Reg) :=
  let v := venue h s
  run x.file e v handle s.amounts.amount s.amounts.minimum s.route.full old r
    (turn v.base u.inventory)

theorem receipt (image : Checked x) (result : Result x router host h s u z t rows)
    (snap : Snapshot (venue h s) e (caller (venue h s) s.route s.amounts))
    (handle : Trace → Nat) (old : Heap) (r : Reg) (region : Allocated (handle t)) :
    let v := venue h s
    let plan := changes v.pool s.amounts.amount (handle t) (turn v.base u.inventory)
    interpret x h s u e handle old r =
      some (CodePoolExecution.receipt v (caller v s.route s.amounts) (handle t)
        (s.amounts.used,s.amounts.paid),plan) ∧ Safe (handle t) t.changes plan := by
  dsimp only
  have ptr : FillReader.put r 6 (.raw (handle t)) 6 = .raw (handle t) := rfl
  have supply := linked result
  have funds := CodeFillJournal.funded result
  constructor
  · rw [CodeFillJournal.identity image result] at region ⊢
    have ok : SwapExecution.execute (venue h s).pool s.amounts.amount s.amounts.minimum s.route.full =
        some (s.amounts.used,s.amounts.paid) := result.applied.priced.executed
    rw [interpret,CodeFillPlan.complete image snap handle _ _ _ old r supply region,ok]
    rfl
  · obtain ⟨mem,_,rep,_⟩ := FillHeap.materialized (venue h s).pool s.amounts.amount (handle t) old
    rw [result.replayed.writes] at funds ⊢
    have checked := (CodeFillResult.accepted image.posting region ptr rep (venue h s).pool.active).mpr
      ⟨funds,rfl⟩
    exact CodeFillBounds.bounds image.posting region ptr rep checked

def disclose (x : Loaded) (h : History p n) (s : Source p n) (u : SwapHistory.State n)
    (e : Inputs) (handle : Trace → Nat) (old : Heap) (r : Reg)
    (names : Names n) (scope : String) : Option (Chunks × List Nat) := do
  let v := venue h s
  let (payment,posted) ← interpret x h s u e handle old r
  let .fills b :: _ := payment.actions | none
  let a ← CodePoolLedger.decode n handle (CodePoolWalk.trace v.pool s.amounts.amount) payment
  let ops := enclose v s.route s.amounts a
  return (chunks names scope v.base ops posted.rows a.result,(relative b posted).addresses)

theorem captured (image : Checked x) (result : Result x router host h s u z t rows)
    (snap : Snapshot (venue h s) e (caller (venue h s) s.route s.amounts))
    (handle : Trace → Nat) (old : Heap) (r : Reg) (region : Allocated (handle t))
    (names : Names n) (scope : String) :
    disclose x h s u e handle old r names scope =
      some (projected h s names scope,List.range' 16 (4*t.changes.length) 8) := by
  obtain ⟨paid,safe⟩ := receipt image result snap handle old r region
  have equal := CodeFillBounds.offsets safe
  have same := CodeFillJournal.identity image result
  rw [same] at paid equal ⊢
  simp only [disclose,paid,Option.bind_eq_bind,Option.bind_some]
  simp only [CodePoolExecution.receipt]
  have decoded := CodePoolLedger.decoded (venue h s) (caller (venue h s) s.route s.amounts)
    s.amounts.amount (s.amounts.used,s.amounts.paid) handle
  unfold CodePoolExecution.receipt at decoded
  rw [decoded,Option.bind_some,equal]
  change some (chunks names scope (venue h s).base
    (enclose _ _ _ (CodePoolApproval.expected (venue h s) s.route s.amounts)) _ _,_) = _
  have ops : enclose (venue h s) s.route s.amounts
      (CodePoolApproval.expected (venue h s) s.route s.amounts) = s.call.inv.ops := result.replay.ordered
  rw [ops]
  rfl

end SoraSwap.CodeFillVisibility
