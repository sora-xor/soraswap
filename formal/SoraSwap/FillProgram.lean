/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillExit
import SoraSwap.FillFrame

/-!
The lane selection, offer calculation and input alignment still use the
source model. Projected instructions populate the heap, test the final
conditions and consume the same image to construct one payment proposal.
-/
namespace SoraSwap.FillProgram

open SwapExecution (Pool posted keys execute)
open SwapArithmetic.Projection (inputTick plan)
open FillHeap (Heap)
open FillRoute (Changes Caller Selector entry)
open FillExit (exitCode)

def accept (amount remaining paid low : Nat) (full : Bool) : Bool :=
  let used := amount - remaining
  FillExit.run exitCode
    ⟨decide (0 < used),full,decide (used = amount),decide (low ≤ paid)⟩ == some .success

theorem guard (amount remaining paid low : Nat) (full : Bool) :
    accept amount remaining paid low full = true ↔
      0 < amount - remaining ∧ (full = true → amount - remaining = amount) ∧ low ≤ paid := by
  simp only [accept,FillExit.trace]
  cases full <;> by_cases positive : 0 < amount-remaining <;>
    by_cases eq : amount-remaining = amount <;> by_cases output : low ≤ paid <;>
    simp [FillExit.expected,positive,eq,output] <;> grind

def planner (p : Pool) (amount low base : Nat) (full : Bool) (old : Heap) :
    Option (Nat × Nat × Heap) := do
  if Pricing.down amount 1 (inputTick p.cfg) ≠ amount then none
  let (remaining,paid,m) ← FillPublish.walk p base (keys p amount) amount 0 (FillHeap.init base old)
  if accept amount remaining paid low full then return (amount-remaining,paid,m)
  none

theorem planned (p : Pool) (amount low base : Nat) (full : Bool) (old : Heap) :
    planner p amount low base full old = (do
      let (used,paid) ← execute p amount low full
      let m ← FillHeap.publish base (FillHeap.init base old) (posted p amount)
      return (used,paid,m)) := by
  obtain ⟨m,stored,_⟩ := FillHeap.materialized p amount base old
  unfold planner
  rw [FillPublish.scan _ _ _ _ (FillHeap.empty _ _),FillHeap.factor]
  unfold posted at stored
  by_cases aligned : Pricing.down amount 1 (inputTick p.cfg) = amount
  · simp [aligned,stored,guard,execute,SwapArithmetic.Projection.run,posted]
    split <;> rfl
  · simp [aligned,execute,SwapArithmetic.Projection.run]

variable {n : Nat}

def draft (p : Pool) (who : Caller n) (selector : Selector) (amount low base : Nat)
    (s : SwapFees.Inventory) (old : Heap) : Option (Changes n) := do
  let (full,r) ← FillRoute.bind p base (entry who selector)
  let (used,paid,m) ← planner p amount low base full old
  let (output,ops) ← FillPayments.proposal who.parties p.cfg.baseInput used paid
  return ⟨used,output,FillPosting.project m r p s,ops⟩

theorem refines (p : Pool) (who : Caller n) (selector : Selector) (amount low base : Nat)
    (s : SwapFees.Inventory) (old : Heap) :
    draft p who selector amount low base s old =
      FillRoute.prepare p who selector amount low base s old := by
  unfold draft FillRoute.prepare
  cases FillRoute.bind p base (entry who selector) with
  | none => rfl
  | some pair =>
    obtain ⟨full,r⟩ := pair
    simp only [Option.bind_eq_bind,Option.bind_some,planned]
    cases execute p amount low full with
    | none => rfl
    | some out =>
      obtain ⟨m,stored,_⟩ := FillHeap.materialized p amount base old
      simp [stored]

open SwapHistory (Market History Sound turn swapped)

/-- A successful instruction projection can follow the preceding history
    on the same ledger. No premise postulates an accepted source plan. -/
theorem history {p : Pool} {m : Market n} {start a : SwapHistory.State n} {actor : Fin n}
    {amount low base : Nat} {selector : Selector} {old : Heap} {d : Changes n}
    {after : Ledger.State n}
    (initial : Sound m start) (past : History m start a) (snap : SwapHistory.Snapshot m a p)
    (region : FillHeap.Allocated base)
    (ready : draft p (FillRoute.caller m actor) selector amount low base
      (turn p.cfg.baseInput a.inventory) old = some d)
    (grant : Ledger.run m.auth a.ledger d.ops = some after) :
    History m start (swapped a p amount after) ∧
    FillRoute.commit m.auth (FillRoute.observe p.cfg.baseInput a) (some d) =
      FillRoute.observe p.cfg.baseInput (swapped a p amount after) ∧
    low ≤ d.paid ∧ d.used ≤ amount ∧ (∀ b, selector = .direct b → d.used = amount) ∧
    ∀ k side, ((swapped a p amount after).inventory k side).positions =
      (start.inventory k side).positions := by
  rw [refines] at ready
  exact FillRoute.history initial past snap region ready grant

end SoraSwap.FillProgram
