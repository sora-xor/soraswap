/- SPDX-License-Identifier: Apache-2.0 -/
import C10FramePayments
import SoraSwap.CodeC10OwnerEvidence

/-! Execute the compiled reserve payment with ordinary memory permissions,
a reset OUTPUT and the synthetic replies, decoder and balances of GuestWrite. -/
namespace OwnerPayments
open SoraSwap
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10Region (Memory)
open CodeC10OwnerMachine (Limits layout)
open CodeC10OwnerIsolation (Fresh)
open CodeC10OwnerReset (reset)
open CodeC10OwnerJournal (calls done Verified At)
open GuestWrite (funding paymentCheck identified payment paid settleFunding)

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def cfg : Limits := ⟨0x50000,0x50000⟩

def selected (accept : Bool) (m : Memory) : Invocation :=
  {funding accept with mem := reset m}

def Same (accept : Bool) (m : Memory) :=
  ∀ d, CodeC10Guest.setup (GuestWrite.context accept) GuestWrite.root GuestWrite.start = some d →
    Fresh (layout cfg (GuestWrite.context accept)) d GuestWrite.initial m

theorem accepted : (done cfg (selected true GuestWrite.initial)).isSome = true := by
  decide +kernel

theorem rejected : done cfg (selected false GuestWrite.initial) = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

theorem short : done {cfg with allocated := 0x1000} (selected true GuestWrite.initial) = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

theorem decoded : paymentCheck (selected true GuestWrite.initial) = some payment :=
  identified _ (by decide +kernel)

theorem transfer : (selected true GuestWrite.initial).calls.any GuestWrite.onlyTransfer := by
  decide +kernel

theorem preserved {accept : Bool} {m : Memory} (same : Same accept m) :
    done cfg (selected accept GuestWrite.initial) = done cfg (selected accept m) ∧
    calls cfg (selected accept GuestWrite.initial) = calls cfg (selected accept m) := by
  obtain ⟨d,init,_⟩ := FramePayments.admitted accept
  have h : Fresh (layout cfg (GuestWrite.context accept)) d (reset GuestWrite.initial) (reset m) := by
    intro i ok low away
    simp only [reset,same d init i ok low away]
  exact ⟨CodeC10OwnerIsolation.result_eq init h _,
    CodeC10OwnerJournal.isolated (j := selected accept GuestWrite.initial) init h⟩

theorem verified {m : Memory} (same : Same true m) : Verified cfg (selected true m) := by
  apply CodeC10OwnerJournal.verified
  · intro _ _ _ _
    rfl
  · rw [← (preserved same).1]
    exact accepted

theorem history {m : Memory} (same : Same true m) :
    CodeC10OwnerEvidence.History cfg (selected true m) :=
  CodeC10OwnerEvidence.history (verified same) (CodeC10OwnerReset.cleared m)

theorem reserved {m : Memory} (same : Same true m) :
    ∃ v : Occurrence, calls cfg (selected true m) = some [v] ∧ At cfg (selected true m) v ∧
      v.id = 0x2c ∧ v.cut = 82 ∧ v.ordinal = 14 ∧
      CodePublish.frame v.id v.regs = GuestWrite.expected ∧
      CodeC10HostFrame.decode GuestWrite.decoder v.id v.regs = some payment ∧
      settleFunding ⟨v.id,v.regs⟩ 25 = some (0,25,25,[3]) ∧
      settleFunding ⟨v.id,v.regs⟩ 24 = none := by
  obtain ⟨v,ran,posted⟩ := paid _ decoded
  have sameBase : Same true GuestWrite.initial := by intro _ _ _ _ _ _; rfl
  obtain ⟨_,_,_,_,eq,_⟩ := verified sameBase
  obtain ⟨_,_,_,_,matching,site⟩ := verified same
  have go := (preserved same).2.symm.trans (eq.trans ran)
  have atStep := site [v] (matching.symm.trans go) v List.mem_cons_self
  have hit := transfer
  rw [ran] at hit
  change GuestWrite.onlyTransfer [v] = true at hit
  simp only [GuestWrite.onlyTransfer,Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨id,cut⟩,ordinal⟩,regs⟩,_⟩ := hit
  exact ⟨v,go,atStep,id,cut,ordinal,regs,by simpa [paymentCheck,ran] using decoded,posted⟩

theorem refused {m : Memory} (same : Same false m) : calls cfg (selected false m) = none := by
  rw [← (preserved same).2]
  simp [calls,rejected]

open Lean in
run_elab do
  for name in #[`OwnerPayments.accepted,
      `OwnerPayments.rejected,
      `OwnerPayments.short,
      `OwnerPayments.decoded,
      `OwnerPayments.transfer,
      `OwnerPayments.preserved,
      `OwnerPayments.verified,
      `OwnerPayments.history,
      `OwnerPayments.reserved,
      `OwnerPayments.refused] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end OwnerPayments
