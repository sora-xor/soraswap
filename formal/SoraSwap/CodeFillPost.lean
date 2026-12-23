/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillRead
import SoraSwap.CodeFillCredit
import SoraSwap.CodePoolIsolation

/-!
Interpret the posting block and private fee call before advancing the
reader. Require the index, increment, length, pointer and bin key to be
live on entry to the helper. Recover the callee saves at the return.
-/
namespace SoraSwap.CodeFillPost
open CodeFillBlocks (Loop expected)
open CodeFillImage (Fees helpers)
open CodePoolFeeFrame (replay Same)
open SwapExecution (Write)
open SwapFees (Inventory)
open FillCredit (Conditions State reg finish)
open CodeImage (File)

def reserved (a : Loop) (d : Bool) (w : Write) (s : Inventory) : Option Inventory := do
  let (6867,[first,second,.call 2304 .key .fee .direction],
      [.field .index,.field .increment,.field .size,.field .pointer,.field .key,.stack 0]) ←
    FillPosting.trace a.update | none
  let left ← FillPosting.applyAt w d w.key (s w.key) first
  let right ← FillPosting.applyAt w d w.key left second
  return fun k => if w.key = k then right else s k

def step (a : Loop) (fees : Fees) (d : Bool) (w : Write) (s : Inventory) : Option Inventory := do
  let next ← reserved a d w s
  let (.returned log,_) ← replay (FillCredit.conditions w d next true true)
    fees.program FillCredit.initial 256 | none
  let after ← log.foldlM (FillCredit.applyAt w w.key) (next w.key)
  return fun k => if w.key = k then after else s k

theorem stores (d : Bool) (w : Write) (s : Inventory) :
    reserved expected d w s = CodeFillCredit.reserve d w s := by
  simp only [reserved,expected,CodeFillCredit.reserve,FillPosting.dispatch]
  rfl

theorem canonical (d : Bool) (w : Write) (s : Inventory) :
    step expected helpers d w s = CodeFillCredit.step d w s := by
  rw [step,stores]
  rfl

theorem image {f : File} (ok : CodeFillImage.Verified f) (d : Bool) (w : Write) (s : Inventory) :
    step (CodeFillBlocks.capture f) (CodeFillImage.read f) d w s = CodeFillCredit.step d w s := by
  rw [ok.loop,ok.calls,canonical]

def Returned (t : State) :=
  reg t 31 = .addr 176 ∧ reg t 1 = .raw 6867 ∧
  reg t 10 = .addr 368 ∧ reg t 11 = .raw 1 ∧ t.memory 368 = .raw 0 ∧
  ∀ k ∈ [2,3,4,5,6,7,8,9,23,24], reg t k = .saved k

theorem callee {code : Nat → Option Nat} {s t : State} {fuel : Nat}
    {log : List FillCredit.Access} {c : Conditions}
    (ran : replay c code s fuel = some (.returned log,t)) :
    Returned t ∧ Same s t ∧ t.log = log := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    rw [replay] at ran
    split at ran
    · cases ran
    obtain ⟨word,_,go⟩ := Option.bind_eq_some_iff.mp ran
    split at go
    · obtain ⟨out,stop,done⟩ := Option.bind_eq_some_iff.mp go
      cases done
      unfold finish at stop
      split at stop
      · rename_i ok
        cases stop
        simp only [List.all_eq_true,beq_iff_eq] at ok
        exact ⟨ok,fun _ _ _ => rfl,rfl⟩
      · cases stop
    obtain ⟨next,move,endState⟩ := Option.bind_eq_some_iff.mp go
    obtain ⟨ret,prior,eq⟩ := ih endState
    exact ⟨ret,fun k small ne => (prior k small ne).trans
      (CodePoolFeeFrame.instruction move (by omega) (by omega) (by omega)),eq⟩

theorem resumed {a : Loop} {fees : Fees} {d : Bool} {w : Write} {s u : Inventory}
    (ok : step a fees d w s = some u) :
    ∃ next t, reserved a d w s = some next ∧
      replay (FillCredit.conditions w d next true true) fees.program FillCredit.initial 256 =
        some (.returned t.log,t) ∧ Returned t ∧ Same FillCredit.initial t := by
  obtain ⟨next,start,run⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨out,t⟩,done,success⟩ := Option.bind_eq_some_iff.mp run
  cases out with
  | zeroDivisor => contradiction
  | returned log =>
    obtain ⟨ret,prior,equal⟩ := callee done
    exact ⟨next,t,start,by rw [equal]; exact done,ret,prior⟩

end SoraSwap.CodeFillPost
