/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolBundle
import SoraSwap.CodePoolInverse
import SoraSwap.CodePoolDebit

/-!
Use the checked per-bin and final arithmetic in a forward cursor loop.
Cache reads, impact, limits, traversal, accumulation and the representation
of the list handle are supplied by the source model. For a dry bin the
totalized offer is (0,0), indistinguishable from bypassing the calculation.
-/
namespace SoraSwap.CodePoolWalk
open CodeImage (File)
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodeQuoteEval (Inputs)
open CodeBinWalk (Trace stop model)
open CodeBinForward (outside)
open CodeBinCursor (cursor)
open CodeBinAccumulator (push)
open CodePoolDebit (attach finish)
open SwapArithmetic.Projection (inputTick)
open SwapExecution (Pool keys)

def loop (f : File) (p : Pool) (amount : Nat) : Nat → Int → Trace → Option Trace
  | 0,_,s => some s
  | fuel+1,k,s =>
    if s.visits.length ≥ p.limit ∨ outside p k then some s
    else if s.plan.remaining > amount ∨ k ∉ p.ids then none
    else if !p.allowed k then some s
    else (CodePoolInverse.proposed f p.cfg (p.read k) s.plan.remaining).bind fun (gross,paid) =>
      let next := push p s k gross paid
      if s.plan.remaining < gross ∨ 64 < next.changes.length then none
      else if next.plan.remaining = 0 ∨ paid < RouteBinQuote.payable p.cfg (p.read k) then
        some next
      else loop f p amount fuel (p.step k) next

def simulate (f : File) (p : Pool) (amount : Nat) :=
  if 0 < amount ∧ Pricing.down amount 1 (inputTick p.cfg) = amount ∧ !outside p (cursor p) then
    loop f p amount 64 (cursor p) (stop amount)
  else none

def run (f : File) (e : Inputs) (p : Pool) (handle : Trace → Nat) (q m : Nat) (full : Bool) :=
  (simulate f p q).bind (finish f e q m full p.cfg.baseInput handle)

def planner (f : File) (e : Inputs) (p : Pool) (handle : Trace → Nat) : CodePoolEval.Planner :=
  fun q m full base => if base = p.cfg.baseInput then run f e p handle q m full else none

def trace (p : Pool) (amount : Nat) := model p (keys p amount) amount

variable {x : Loaded} {p : Pool} {f : File}

theorem iterations (verified : CodePoolInverse.check f = true) (p : Pool) (amount fuel : Nat)
    (k : Int) (s : Trace) :
    loop f p amount fuel k s = CodeBinForward.loop p amount fuel k s := by
  induction fuel generalizing k s with
  | zero => rfl
  | succ fuel ih =>
    rw [loop,CodeBinForward.loop,CodePoolInverse.offer verified,Option.bind_some]
    cases SwapArithmetic.Projection.offer p.cfg (p.read k) s.plan.remaining
    simp only [ih]

theorem simulated (verified : CodePoolInverse.check f = true) (p : Pool) (amount : Nat) :
    simulate f p amount = CodeBinForward.simulate p amount := by
  simp only [simulate,CodeBinForward.simulate,iterations verified]

theorem exact (image : Checked x) (e : Inputs) (valid : BinIndex.Valid p.ids p.active p.step)
    (handle : Trace → Nat) (q m : Nat) (full : Bool) :
    run x.file e p handle q m full =
      (SwapExecution.execute p q m full).map (attach (handle (trace p q))) := by
  rw [run,simulated image.arithmetic,← CodeBinForward.executed valid,CodeBinForward.run]
  cases status : CodeBinForward.simulate p q with
  | none => rfl
  | some t =>
    have h : t = trace p q := by
      unfold CodeBinForward.simulate at status
      split at status
      · rw [CodeBinForward.folded valid] at status
        exact (Option.some.inj status).symm
      · contradiction
    rw [h,Option.bind_some,Option.bind_some,CodePoolDebit.finished image.programs]

theorem paid (image : Checked x) (e : Inputs) (valid : BinIndex.Valid p.ids p.active p.step)
    (handle : Trace → Nat) (q m : Nat) (full : Bool) (used output id : Nat)
    (ok : run x.file e p handle q m full = some (used,output,id)) :
    simulate x.file p q = some (trace p q) ∧ handle (trace p q) = id ∧
    SwapExecution.Report p q m used output full := by
  have got := ok
  rw [CodePoolWalk.exact image e valid] at got
  obtain ⟨⟨a,b⟩,exec,eq⟩ := Option.map_eq_some_iff.mp got
  simp only [attach,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  refine ⟨?_,rfl,SwapExecution.execution valid exec⟩
  obtain ⟨t,sim,_⟩ := Option.bind_eq_some_iff.mp ok
  rw [simulated image.arithmetic] at sim ⊢
  unfold CodeBinForward.simulate at sim ⊢
  split at sim
  · rename_i yes
    rw [ite_eq_left yes,CodeBinForward.folded valid]
    rfl
  · contradiction

end SoraSwap.CodePoolWalk
