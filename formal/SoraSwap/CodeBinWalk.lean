/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinOffer

/-!
Reconstruct the pool's plan and writes from a sequence of compiled
router view results. This is an independent recomputation for a fixed
directed pool snapshot. The live router submits one request to the pool.
The recomputation never queries the pool's offer, scan or writes.
-/
namespace SoraSwap.CodeBinWalk
open CodeBinEval (Host)
open CodeBinBundle (Checked)
open CodeBinOffer (Scales Prices read)
open CodeImage (File)
open SwapExecution (Pool Write)
open SwapArithmetic.Projection (inputTick adjusted offer)

structure Trace where
  visits : List Int
  plan : Bins.Plan
  changes : List Write

def stop (amount : Nat) : Trace := ⟨[],⟨amount,0,0,0⟩,[]⟩

def trade (gross paid : Nat) := decide (0 < gross ∧ 0 < paid)

def left (amount gross paid : Nat) :=
  if trade gross paid then amount - gross else amount

def done (p : Pool) (k : Int) (remaining paid : Nat) :=
  decide (remaining = 0 ∨ paid < RouteBinQuote.payable p.cfg (p.read k))

def prepend (p : Pool) (k : Int) (gross paid : Nat) (tail : Trace) : Trace :=
  let keys := k :: tail.visits
  if trade gross paid then
    let net := adjusted p.cfg gross
    let fee := gross - net
    ⟨keys,⟨tail.plan.remaining,paid + tail.plan.output,net + tail.plan.reserves,fee + tail.plan.fees⟩,
      SwapExecution.record p k gross paid :: tail.changes⟩
  else {tail with visits := keys}

def walk (f : File) (e : Host) (p : Pool) (step : Int) :
    Nat → List Int → Nat → Option Trace
  | 0,_,amount | _,[],amount => some (stop amount)
  | fuel+1,k::ks,amount => do
    if !p.allowed k then return stop amount
    let (gross,paid) ← read f e p step k amount
    let rest := left amount gross paid
    let tail ← if done p k rest paid then some (stop rest) else walk f e p step fuel ks rest
    return prepend p k gross paid tail

def model (p : Pool) (ks : List Int) (amount : Nat) : Trace :=
  ⟨ks,SwapArithmetic.Projection.plan p.cfg (ks.map p.read) amount,
    SwapExecution.writes p ks amount⟩

theorem empty (p : Pool) (amount : Nat) : model p [] amount = stop amount := by rfl

theorem cons (p : Pool) (k : Int) (ks : List Int) (amount gross paid : Nat)
    (pair : offer p.cfg (p.read k) amount = (gross,paid)) :
    model p (k :: ks) amount = prepend p k gross paid (model p ks (left amount gross paid)) := by
  simp only [model,List.map_cons,SwapArithmetic.Projection.plan,SwapExecution.writes,pair,
    prepend,left,trade,decide_eq_true_eq,gt_iff_lt]
  split <;> rfl

theorem scanned (p : Pool) (fuel : Nat) (k : Int) (ks : List Int) (amount gross paid : Nat)
    (allowed : p.allowed k = true) (pair : offer p.cfg (p.read k) amount = (gross,paid)) :
    SwapExecution.scan p (fuel+1) (k::ks) amount = k ::
      (if done p k (left amount gross paid) paid then []
        else SwapExecution.scan p fuel ks (left amount gross paid)) := by
  simp only [SwapExecution.scan,allowed,ite_true,pair,done,left,trade,
    decide_eq_true_eq,RouteBinQuote.payable]

variable {p : Pool} {e : Host} {f : File} {step : Int}

theorem agreement (image : Checked f) (sc : Scales e p.cfg) (prices : Prices p step)
    (fuel : Nat) (ks : List Int) (amount : Nat) (live : ks ⊆ p.ids) (pos : 0 < amount)
    (aligned : inputTick p.cfg ∣ amount) :
    walk f e p step fuel ks amount = some (model p (SwapExecution.scan p fuel ks amount) amount) := by
  induction fuel generalizing ks amount with
  | zero => rfl
  | succ fuel ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      by_cases allowed : p.allowed k = true
      · have first := CodeBinOffer.recover image sc prices (k := k) (live List.mem_cons_self)
          pos aligned
        obtain ⟨gross,paid,pair⟩ : ∃ g v, offer p.cfg (p.read k) amount = (g,v) :=
          ⟨_,_,rfl⟩
        rw [pair] at first
        rw [scanned p fuel k ks amount gross paid allowed pair,cons _ _ _ _ _ _ pair,walk]
        simp only [allowed,Bool.not_true,Bool.false_eq_true,ite_false,first,
          Option.bind_eq_bind,Option.bind_some]
        by_cases endNow : done p k (left amount gross paid) paid = true
        · simp only [endNow,ite_true,empty]
          rfl
        have more : 0 < left amount gross paid := by
          simp only [done,decide_eq_true_eq,not_or] at endNow
          exact Nat.pos_of_ne_zero endNow.1
        have ticks : inputTick p.cfg ∣ left amount gross paid := by
          have div := CodeBinOffer.remaining p.cfg (p.read k) amount aligned
          rw [pair] at div
          unfold left
          split
          · exact div
          · exact aligned
        have tail := ih ks _ (fun _ mem => live (List.mem_cons_of_mem k mem)) more ticks
        simp only [endNow,tail,Option.bind_some]
        rfl
      · simp [walk,SwapExecution.scan,allowed,empty]

end SoraSwap.CodeBinWalk
