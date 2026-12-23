/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RejectionReceipt
import SoraSwap.FeeOwner

/-! The pipeline transfer is staged before attempting the Nexus burn.
If the second stage fails, the first stage is inaccessible to the
application of the fee overlay. There is no storage instruction here. -/
namespace SoraSwap.RejectionWrites

open RejectionSource (Source)
open FeeLimits (Bill row covers allowed)
open FeeLedger (Layout ops)
open Ledger (State Admit Op run)
open RejectionMeter (Work)

structure Preparation where
  receiptPending : Bool
  eventPending : Bool
  measured : Nat
  frame : Nat

def ready (x : Source) (r : Preparation) (b : Bill) :=
  b.nexusAmount == 0 || (!r.receiptPending && !r.eventPending &&
    r.measured == x.bytes && x.height != 0 && decide (r.frame ≤ RejectionBudget.portable))

variable {n : Nat}

def transfer (l : Layout n) (b : Bill) : List (Op n) :=
  if b.gasAmount = 0 then [] else [⟨l.index b.gasAsset,.transfer l.gasPayer l.receiver b.gasAmount⟩]

def burn (l : Layout n) (b : Bill) : List (Op n) :=
  if b.nexusAmount = 0 then [] else [⟨l.index b.nexusAsset,.burn l.nexusPayer b.nexusAmount⟩]

def pipeline (x : Source) (l : Layout n) (auth : Admit n) (s : State n) (b : Bill) :=
  if (row .pipelineGas b.gasAsset b.gasAmount).all (covers x.intent.limits) then
    run auth s (transfer l b)
  else none

def nexus (x : Source) (l : Layout n) (auth : Admit n) (u : State n) (b : Bill)
    (r : Preparation) :=
  if (row .nexus b.nexusAsset b.nexusAmount).all (covers x.intent.limits) && ready x r b then
    run auth u (burn l b)
  else none

def stage (x : Source) (l : Layout n) (auth : Admit n) (s : State n) (b : Bill)
    (r : Preparation) :=
  (pipeline x l auth s b).bind fun u => nexus x l auth u b r

variable {l : Layout n} {s u t : State n} {auth : Admit n} {x : Source}
  {b : Bill} {r : Preparation} {q : Nat} {w : Work}

theorem order (l : Layout n) (b : Bill) : ops l none b = transfer l b ++ burn l b := by
  simp [ops,transfer,burn]

theorem joined (auth : Admit n) (s : State n) (xs ys : List (Op n)) :
    run auth s (xs ++ ys) = (run auth s xs).bind (fun v => run auth v ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons o tail ih =>
    simp only [List.cons_append,run]
    cases h : Ledger.step auth s o <;> simp [ih]

theorem exact : stage x l auth s b r = some t ↔
    allowed x.intent.limits b = true ∧ ready x r b = true ∧ run auth s (ops l none b) = some t := by
  rw [stage,allowed,FeeLimits.charges,List.all_append,order,joined]
  unfold pipeline nexus
  by_cases a : (row .pipelineGas b.gasAsset b.gasAmount).all (covers x.intent.limits) = true
  · by_cases k : (row .nexus b.nexusAsset b.nexusAmount).all (covers x.intent.limits) = true
    · cases h : ready x r b <;> simp [a,k,Option.bind_eq_some_iff]
    · simp [a,k,Option.bind_eq_some_iff]
  · simp [a]

theorem discard (paid : pipeline x l auth s b = some u) (denied : nexus x l auth u b r = none) :
    stage x l auth s b r = none ∧ (stage x l auth s b r).getD s = s := by
  simp [stage,paid,denied]

theorem prior (old : r.receiptPending ∨ r.eventPending) (positive : 0 < b.nexusAmount) :
    stage x l auth s b r = none := by
  have nope : ready x r b = false := by
    rcases old with h | h <;> simp [ready,h,Nat.ne_of_gt positive]
  simp [stage,nexus,nope]

theorem evidence {receipt : RejectionReceipt.Receipt}
    (rates : FeeSchedule.policy x.rates) (payer : x.intent.sponsor = none)
    (real : RejectionPrice.plan x w q = .priced b) (staged : stage x l auth s b r = some t)
    (paid : RejectionReceipt.emitted x w q b = some receipt) :
    RejectionReceipt.Valid x r.frame receipt ∧ receipt.space = x.owner.space ∧
      receipt.lane = x.owner.lane ∧ receipt.rates = x.rates ∧ receipt.gas = q ∧
      receipt.instructions = w.count ∧ receipt.value = b.nexusAmount ∧ receipt.asset = b.nexusAsset := by
  obtain ⟨covered,h,_⟩ := exact.mp staged
  have positive := (RejectionReceipt.present.mp paid).1
  simp [ready,Nat.ne_of_gt positive] at h
  exact ⟨RejectionReceipt.exact.mp (RejectionReceipt.accepted real rates covered payer
      (by omega) h.2 paid),RejectionReceipt.fields paid⟩

end SoraSwap.RejectionWrites
