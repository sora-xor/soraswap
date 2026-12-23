/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanSettlement

/-!
Join both ends of the heap. The emitted read trace must visit exactly
the payload words written by this call, once each and in order. Only
relative offsets, derived from the posts, enter the diagnostic.
-/
namespace SoraSwap.CodePlanReceipt
open CodeFillBatch (Payment)
open CodePoolSettlement (venue)
open CodePoolApproval (caller enclose)
open CodePoolPrivacy (Chunks chunks projected)
open CodeFillBounds (Safe relative)
open CodePlanHeap (Written produce payload stores)
open SwapHistory (turn)

def address (a : Payment) := a.handle a.t

def interpret (a : Payment) :=
  let v := venue a.h a.s
  CodePlanInvoke.run a.x.file a.e v (address a) a.s.amounts.amount a.s.amounts.minimum
    a.s.route.full a.old a.r (turn v.base a.u.inventory)

def heap (a : Payment) := produce (address a) a.old a.t.changes

def posts (a : Payment) :=
  let v := venue a.h a.s
  CodeFillPlan.changes v.pool a.s.amounts.amount (address a) (turn v.base a.u.inventory)

structure Matched (a : Payment) : Prop where
  returned : CodePlanExecution.plan a.x.file (venue a.h a.s).pool (address a)
    a.s.amounts.amount a.s.amounts.minimum a.s.route.full a.old =
      some ((a.s.amounts.used,a.s.amounts.paid,address a),heap a)
  written : Written (address a) a.old a.t.changes (heap a)
  consumed : let v := venue a.h a.s
    interpret a = some (CodePoolExecution.receipt v (caller v a.s.route a.s.amounts)
      (address a) (a.s.amounts.used,a.s.amounts.paid),posts a)
  safe : Safe (address a) a.t.changes (posts a)
  same : (posts a).addresses = payload (address a) (stores (address a) 0 a.t.changes)

theorem matched (a : Payment) : Matched a := by
  let v := venue a.h a.s
  have region : FillHeap.Allocated (address a) := a.region
  have priced : SwapExecution.execute v.pool a.s.amounts.amount a.s.amounts.minimum a.s.route.full =
      some (a.s.amounts.used,a.s.amounts.paid) := a.result.applied.priced.executed
  have ws : a.t.changes = SwapExecution.posted v.pool a.s.amounts.amount := a.result.replayed.writes
  have bound : a.t.changes.length ≤ 64 := by
    rw [ws]
    obtain ⟨_,_,len,room,_⟩ := FillBuffer.planned v.pool a.s.amounts.amount (fun _ => none)
    omega
  have stored := CodePlanHeap.produced region a.old bound
  obtain ⟨paid,safe⟩ := CodeFillVisibility.receipt a.image a.result a.snap
    (fun _ => address a) a.old a.r region
  refine ⟨?_,stored,?_,safe,safe.payload.trans stored.payload.symm⟩
  · rw [CodePlanExecution.exact a.image region a.snap.links,priced,heap,ws]
    rfl
  · simp only [interpret,CodePlanInvoke.agrees a.image region a.snap.links]
    exact paid

theorem independent (a b : Payment) (same : a.t.changes = b.t.changes) :
    heap a (address a) = heap b (address b) ∧
    heap a (address a+8) = heap b (address b+8) ∧
    (∀ i, i < a.t.changes.length →
      (FillReader.reads (address a) i).map (heap a) = (FillReader.reads (address b) i).map (heap b)) ∧
    (relative (address a) (posts a)).addresses = (relative (address b) (posts b)).addresses := by
  have right := (matched b).written.rep
  rw [← same] at right
  obtain ⟨count,cap,data⟩ := CodePlanHeap.independent (matched a).written.rep right
  refine ⟨count,cap,data,?_⟩
  rw [CodeFillBounds.offsets (matched a).safe,CodeFillBounds.offsets (matched b).safe,same]

def disclose (a : Payment) : Option (Chunks × List Nat) := do
  let v := venue a.h a.s
  let (payment,posted) ← interpret a
  let .fills b :: _ := payment.actions | none
  let plan ← CodePoolLedger.decode a.n (fun _ => address a)
    (CodePoolWalk.trace v.pool a.s.amounts.amount) payment
  let ops := enclose v a.s.route a.s.amounts plan
  return (chunks a.names a.scope v.base ops posted.rows plan.result,(relative b posted).addresses)

theorem captured (a : Payment) :
    disclose a = some (projected a.h a.s a.names a.scope,List.range' 16 (4*a.t.changes.length) 8) := by
  simp only [disclose,interpret,CodePlanInvoke.agrees a.image (b := address a) a.region a.snap.links]
  exact CodeFillVisibility.captured a.image a.result a.snap (fun _ => address a)
    a.old a.r a.region a.names a.scope

end SoraSwap.CodePlanReceipt
