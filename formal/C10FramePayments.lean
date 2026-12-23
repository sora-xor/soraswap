/- SPDX-License-Identifier: Apache-2.0 -/
import C10GuestExamples
import SoraSwap.CodeC10FrameCalls

/-! The compiled reserve funding entrypoint with the synthetic host,
decoder and opening balances from GuestWrite. Allow arbitrary original
stack and result bytes throughout both the paid and refused runs. -/
namespace FramePayments
open SoraSwap
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10FrameSetup (Admitted)
open CodeC10FrameCalls (calls called At visited)
open CodeC10Region (Memory)
open GuestWrite (funding paymentCheck matchesPayment identified payment paid settleFunding)

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def selected (accept : Bool) (m : Memory) : Invocation := {funding accept with mem := m}

def Unused (m : Memory) :=
  ∀ i, i < 0x300000 → ¬(0x100000 ≤ i ∧ i < 0x100008) → GuestWrite.initial i = m i

theorem admitted (accept : Bool) : Admitted (funding accept) := by
  have ready : (CodeC10Guest.setup (GuestWrite.context accept) GuestWrite.root
      GuestWrite.start).isSome = true := by cases accept <;> decide +kernel
  obtain ⟨d,init⟩ := Option.isSome_iff_exists.mp ready
  exact ⟨d,init,(CodeC10FrameSetup.limits init).mpr (by unfold CodeC10FrameSetup.Limits; decide +kernel)⟩

theorem preserved {m : Memory} (same : Unused m) (accept : Bool) :
    calls (selected accept m) = (funding accept).calls ∧
    ∀ n, CodeC10FrameMachine.execute (GuestWrite.context accept) GuestWrite.root GuestWrite.start m n =
      CodeC10FrameMachine.execute (GuestWrite.context accept) GuestWrite.root GuestWrite.start
        GuestWrite.initial n := by
  obtain ⟨d,init,away⟩ := admitted accept
  have fresh : CodeC10GuestPrivacy.Fresh d (funding accept).mem m := by
    obtain ⟨_,shape,_,_,_,_,_,args,res,lenA,lenZ,_⟩ :=
      CodeC10Directory.sourced (CodeC10Guest.admitted init).1
    obtain ⟨a,stopA,_⟩ := CodeC10Region.extent args
    obtain ⟨z,stopZ,_⟩ := CodeC10Region.extent res
    change (GuestWrite.start 11).toNat = shape.args at lenA
    change (GuestWrite.start 13).toNat = shape.results at lenZ
    have lo : d.args.start = 0x101000 := a
    have hi : d.args.stop = 0x101008 := by rw [stopA,← lenA]; rfl
    have bottom : d.results.start = 0x100000 := z
    have last : d.results.stop = 0x100008 := by rw [stopZ,← lenZ]; rfl
    constructor
    · intro i lt miss
      apply same i lt
      simpa [CodeC10Region.inside,bottom,last] using miss
    · intro i hit
      simp [CodeC10Region.inside,lo,hi] at hit
      exact same i (by omega) (by omega)
  exact ⟨(called (j := selected accept m) ⟨d,init,away⟩).trans
    (CodeC10GuestCalls.hidden (j := funding accept) init fresh).symm,
    fun n => (CodeC10FrameCalls.hidden (j := funding accept) init fresh n).2.symm⟩

theorem decoded : paymentCheck (funding true) = some payment :=
  identified _ (by decide +kernel)

theorem transfer : (funding true).calls.any GuestWrite.onlyTransfer := by decide +kernel

theorem reserved {m : Memory} (same : Unused m) :
    ∃ v : Occurrence, calls (selected true m) = some [v] ∧ At (selected true m) v ∧
      v.id = 0x2c ∧ v.cut = 82 ∧ v.ordinal = 14 ∧
      CodePublish.frame v.id v.regs = GuestWrite.expected ∧
      CodeC10HostFrame.decode GuestWrite.decoder v.id v.regs = some payment ∧
      settleFunding ⟨v.id,v.regs⟩ 25 = some (0,25,25,[3]) ∧
      settleFunding ⟨v.id,v.regs⟩ 24 = none := by
  obtain ⟨v,ran,posted⟩ := paid _ decoded
  have root : Admitted (selected true m) := admitted true
  have go := (preserved same true).1.trans ran
  have atStep : At (selected true m) v := visited root ((called root).symm.trans go) List.mem_cons_self
  have hit := transfer
  rw [ran] at hit
  change GuestWrite.onlyTransfer [v] = true at hit
  simp only [GuestWrite.onlyTransfer,Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨id,cut⟩,ordinal⟩,regs⟩,_⟩ := hit
  exact ⟨v,go,atStep,id,cut,ordinal,regs,by simpa [paymentCheck,ran] using decoded,posted⟩

theorem refused {m : Memory} (same : Unused m) : calls (selected false m) = none := by
  rw [(preserved same false).1]
  exact Option.isNone_iff_eq_none.mp (by decide +kernel)

open Lean in
run_elab do
  for name in #[`FramePayments.admitted,
      `FramePayments.preserved,
      `FramePayments.decoded,
      `FramePayments.transfer,
      `FramePayments.reserved,
      `FramePayments.refused] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end FramePayments
