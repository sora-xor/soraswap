/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanControl
import SoraSwap.CodePlanHelper
import SoraSwap.CodePoolWalk

/-!
Interpret the extracted control blocks using the comparison results of
the directed cache, decimal arithmetic and bounded cursor model. A dry
bin bypasses inverse pricing. A missing visited price is a rejection.
-/
namespace SoraSwap.CodePlanDecisions
open CodeImage (File)
open CodePlanFetch (read entry visit sidesAt tail)
open CodePlanControl (Action opening inspect liquidity advance)
open CodeBinWalk (Trace)
open CodeBinForward (outside)
open CodeBinCursor (cursor)
open SwapArithmetic.Projection (inputTick offer)
open SwapExecution (Pool impact)
open RouteBinQuote (payable)

open SwapArithmetic.Projection (reserveIn reserveOut floorOut)

def incoming (p : Pool) := if p.cfg.baseInput then p.cfg.baseScale else p.cfg.quoteScale
def outgoing (p : Pool) := if p.cfg.baseInput then p.cfg.quoteScale else p.cfg.baseScale

def start (f : File) (p : Pool) (amount : Nat) : Option Action := do
  let rounded ← CodePlanHelper.rounded f amount (incoming p)
  let distance ← CodePlanHelper.distance f (BinCache.orient p.cfg.baseInput (cursor p))
  opening (read f entry) p.cfg.baseInput (decide (rounded = amount))
    (decide (p.active ∈ p.ids)) (decide (distance ≤ 200000))

def check (f : File) (p : Pool) (k : Int) (again : Bool) :=
  inspect (read f visit) again (decide (k ∈ p.ids)) (decide (0 < p.impactCap))
    (decide ((p.read k).price < p.start)) (decide (p.impactCap < impact p.start (p.read k).price))

def limit (f : File) (p : Pool) (k : Int) (amount : Nat) : Option Nat := do
  if 0 < p.cfg.liquidityCap then
    let room ← CodePlanHelper.available f p.cfg.liquidityCap (reserveIn p.cfg (p.read k)) (incoming p)
    CodePoolInverse.dispatch f 3731 [amount,room]
  else some amount

def quote (f : File) (p : Pool) (k : Int) (amount : Nat) : Option (Nat × Nat) := do
  let available ← CodePlanHelper.available f (reserveOut p.cfg (p.read k)) (floorOut p.cfg) (outgoing p)
  match ← liquidity (read f sidesAt) p.cfg.baseInput (decide (0 < available))
      (decide (0 < p.cfg.liquidityCap)) with
  | .price => CodePoolInverse.runFill f p.cfg (p.read k) (← limit f p k amount) available
  | .dry => some (0,0)
  | _ => none

abbrev done (p : Pool) (k : Int) (s : Trace) := s.visits.length ≥ p.limit ∨ outside p k = true

def next (f : File) (p : Pool) (k : Int) (out : Nat) (t : Trace) :=
  advance (read f tail) (decide (t.plan.remaining = 0)) (decide (out < payable p.cfg (p.read k)))
    (decide (t.visits.length ≥ p.limit)) (outside p (p.step k))

variable {f : File} (planner : CodePlanImage.Verified f)
  (arithmetic : CodePoolInverse.check f = true) (p : Pool) (k : Int)
include planner

theorem starts (amount : Nat) :
    start f p amount = some
      (if Pricing.down amount 1 (inputTick p.cfg) ≠ amount then .reject 36
       else if outside p (cursor p) then .reject 13 else .allocate) := by
  simp only [start,CodePlanHelper.floor planner,CodePlanHelper.magnitude planner,
    CodePlanFetch.exact planner (blocks := entry) (by decide +kernel),CodePlanControl.beginPath,
    Option.bind_eq_bind,Option.bind_some]
  by_cases tick : Pricing.down amount 1 (inputTick p.cfg) = amount <;>
    simp [inputTick] at tick <;> simp [outside,inputTick,incoming,tick]

theorem checks (again : Bool) :
    check f p k again = some
      (if !again then .finish else if k ∉ p.ids then .reject 12
       else if !p.allowed k then .finish else .quoteBin) := by
  rw [check,CodePlanFetch.exact planner (by decide +kernel),CodePlanControl.guardPath]
  simp [Pool.allowed,Nat.pos_iff_ne_zero]

include arithmetic in
theorem limits (amount : Nat) :
    limit f p k amount = some (RouteBinQuote.limit p.cfg (p.read k) amount) := by
  unfold limit RouteBinQuote.limit
  split
  · rw [CodePlanHelper.payable planner,Option.bind_eq_bind,Option.bind_some,
      (CodePlanHelper.verifiedFile planner arithmetic).least]
    rfl
  · rfl

include arithmetic in
theorem quotes (amount : Nat) :
    quote f p k amount = some (offer p.cfg (p.read k) amount) := by
  have available := CodePlanHelper.payable planner (reserveOut p.cfg (p.read k))
    (floorOut p.cfg) (outgoing p)
  change _ = some (payable p.cfg (p.read k)) at available
  simp only [quote,available,CodePlanFetch.exact planner (blocks := sidesAt) (by decide +kernel),
    CodePlanControl.caps,Option.bind_eq_bind,Option.bind_some]
  by_cases dry : payable p.cfg (p.read k) = 0
  · simp only [dry]
    unfold offer SwapArithmetic.Projection.fill
    rw [← payable,ite_eq_left dry]
    rfl
  · have liquid := Nat.pos_of_ne_zero dry
    simp only [liquid,decide_true,ite_true,limits planner arithmetic,Option.bind_some]
    exact CodePoolInverse.offer arithmetic _ _ _

theorem advances (out : Nat) (t : Trace) :
    next f p k out t = some
      (if (t.plan.remaining = 0 ∨ out < payable p.cfg (p.read k)) ∨ done p (p.step k) t
       then .finish else .continueLoop) := by
  rw [next,CodePlanFetch.exact planner (by decide +kernel),CodePlanControl.advanced]
  simp [done,or_assoc]

end SoraSwap.CodePlanDecisions
