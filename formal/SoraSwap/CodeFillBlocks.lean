/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolABI
import SoraSwap.FillFrame

/-!
Cut the contiguous fill loop out of the submitted pool. Keep the
instruction words at the data-dependent branch and the backward jump
in the certificate. The only accepted handoff is the list, debit and
payout returned by this call to swap_plan.
-/
namespace SoraSwap.CodeFillBlocks
open CodeImage (File text)
open CodeQuoteIR (State get top)
open CodePoolABI (direction)
open FillReader (setup guardWords loadWords advance back)
open FillPosting (cursorInit block cursorSave)

def slice (f : File) (pc count : Nat) : List Nat :=
  (List.range count).map fun i => CodeFlow.fetch (text f) (pc+i)

structure Loop where
  readCursor : List Nat
  count : List Nat
  initial : List Nat
  branch : List Nat
  load : List Nat
  update : List Nat
  bump : List Nat
  save : List Nat
  jump : Nat
  publish : List Nat
  deriving DecidableEq

def capture (f : File) : Loop :=
  ⟨slice f 6796 6,slice f 6802 4,slice f 6806 2,slice f 6808 1,
   slice f 6809 15,slice f 6824 43,slice f 6867 2,slice f 6869 2,
   CodeFlow.fetch (text f) 6871,slice f 6872 9⟩

def expected : Loop :=
  ⟨FillEntry.directionCode.drop 38,setup,cursorInit,guardWords,loadWords,
   block,advance,cursorSave,back,FillPayments.debitCode.take 9⟩

def Loop.words (a : Loop) :=
  a.readCursor ++ a.count ++ a.initial ++ a.branch ++ a.load ++ a.update ++
    a.bump ++ a.save ++ [a.jump] ++ a.publish

def frame := top - direction.bytes

def Live (s : State) : Prop :=
  s.reg 31 = .frame frame ∧ s.reg 6 = .value (.result 6790 2) ∧
  get s.stack (frame+40) = .value (.arg 5) ∧
  get s.stack (frame+48) = .value (.result 6790 0) ∧
  get s.stack (frame+56) = .value (.result 6790 1)

instance (s : State) : Decidable (Live s) := by unfold Live; infer_instance

def gate (f : File) (s : State) :=
  decide (6881 ≤ (text f).size ∧ capture f = expected ∧ Live s)

theorem joined (f : File) : (capture f).words = slice f 6796 85 := by
  rfl

theorem checked {f : File} {s : State} (ok : gate f s = true) :
    6881 ≤ (text f).size ∧ capture f = expected ∧ Live s ∧
    slice f 6796 85 = expected.words := by
  obtain ⟨bound,code,live⟩ := of_decide_eq_true ok
  exact ⟨bound,code,live,by rw [← joined,code]⟩

end SoraSwap.CodeFillBlocks
