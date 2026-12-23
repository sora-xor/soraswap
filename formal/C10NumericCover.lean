/- SPDX-License-Identifier: Apache-2.0 -/
import C10NumericReceipts
import C10InputCover

/-! Start with arbitrary bytes. Reject bad records at the private
service. For every 99-byte record characterize the outcome of the
signed reserve fixture, including its authenticated payment pointer. -/
namespace NumericCover
open SoraSwap
open CodeC10Image (File)
open CodeC10InputRecord (encode)
open CodeC10InputHost (cost)
open CoverPayment (steps opening closing authorize)
open GuestCover (ctx payment)
open ScrubCover (guest event actual)
open TagCover (Small)
open InputCover (batch)
open MultiSigner (ledger)
open NoritoChecksum (Bytes)
open NumericScalar (Scalar)
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
set_option Elab.async false

variable {raw : Bytes} {x : Scalar} {gas : Nat} {allow : Ledger.Admit 2}
    {s t : Ledger.State 2} (f : File)

def select (f : File) (raw : Bytes) (rows gas : Nat) (s : Ledger.State 2) (allow : Ledger.Admit 2) :=
  (CodeC10InputStages.build (batch f raw rows gas)).bind fun b => TagCover.select b s allow

theorem same (rows : Nat) :
    select f raw rows gas s allow = InputCover.select (batch f raw rows gas) s allow := by
  rw [select,CodeC10InputStages.same,InputCover.select]

theorem required {rows : Nat} {result}
    (hit : select f raw rows gas s allow = some result) :
    cost ≤ gas ∧ gas < 2^64 ∧ ∃ x, NumericPrivate.decode .integer raw = some x ∧
      NumericPointer.parse (NumericFrame.envelope x) = some x := by
  rw [same,InputCover.select] at hit
  obtain ⟨_,built,_⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨lo,hi,x,ok,kind,rfl⟩ := InputCover.required f built
  exact ⟨lo,hi,x,NumericPrivate.exact.mpr ⟨ok,kind,rfl⟩,NumericPointer.exact.mpr ⟨ok,rfl⟩⟩

theorem refused (rows : Nat) (bad : NumericPrivate.decode .integer raw = none) :
    select f raw rows gas s allow = none := by
  cases h : select f raw rows gas s allow with
  | none => rfl
  | some result =>
    obtain ⟨_,_,_,pass,_⟩ := required f h
    rw [bad] at pass
    contradiction

theorem small (size : raw.length = 99) (pass : NumericPrivate.decode .integer raw = some x) :
    Small x ∧ encode x = raw := by
  obtain ⟨ok,k,rfl⟩ := NumericPrivate.exact.mp pass
  rw [CodeC10InputRecord.length,NumericFrame.frame_size,NumericFrame.body_size,
    Mantissa.size,k,ite_eq_left rfl] at size
  exact ⟨⟨ok,k,by omega⟩,rfl⟩

theorem exactPayment (size : raw.length = 99) :
    (select f raw 3 gas s allow = some guest ∧ ledger s (steps allow) = t) ↔
      (NumericPrivate.decode .integer raw).isSome ∧
      cost ≤ gas ∧ gas < 2^64 ∧ CoverPayment.Ensures allow s t := by
  cases h : NumericPrivate.decode .integer raw with
  | none => simp [refused f 3 h]
  | some x =>
    obtain ⟨short,rfl⟩ := small size h
    rw [same,InputCover.exactPayment f short]
    simp

theorem paid (size : raw.length = 99) (pass : NumericPrivate.decode .integer raw = some x) :
    select f raw 3 2048 opening authorize = some guest ∧
    ledger opening (steps authorize) = closing ∧
    closing.balance 7 1 = 25 * 10^26 ∧ closing.supply 7 = opening.supply 7 ∧
    CodeC10PrincipalFrame.issue ctx actual event.window = some payment ∧
    CodeC10NumericAsset.Loaded actual (event.window.regs 13) (25 * 10^26) := by
  obtain ⟨short,rfl⟩ := small size pass
  obtain ⟨go,close,_,receive,supply,_,frame⟩ := InputCover.funded f short
  have quantities := CodeC10NumericAsset.amounts (CodeC10PrincipalFrame.accepted frame).2
  rw [same]
  exact ⟨go,close,receive,supply,frame,quantities.2⟩

open CodeC10InputReplay (eligible initial)
open CodeC10InputTransport (Packet retain retained)
open CodeC10InputReads (viewed consulted attempted requested)
open CodeC10InputStages (build)

variable {extra : Packet} {rows i : Nat}

def extended (f : File) (raw : Bytes) (extra : Packet) (rows gas : Nat) : CodeC10InputTree.Batch :=
  ⟨⟨.privateRun { InputCover.capture f raw rows gas with raw := raw::extra },GuestCover.seed,true⟩,[]⟩

theorem onlyFirst (hit : i ∈ viewed (InputCover.capture f raw rows gas)) : i = 0 := by
  let a := InputCover.capture f raw rows gas
  let c : CodeC10InputSteps.Command := ⟨.input 0x600000fd 1,0⟩
  have path : a.path = c::InputCover.path.tail := rfl
  have quiet : CodeC10InputErase.quiet InputCover.path.tail := by decide
  change i ∈ viewed a at hit
  rw [viewed] at hit
  split at hit
  · rw [path,consulted] at hit
    rcases List.mem_append.mp hit with head | tail
    · have idx : CodeC10InputSelector.index (initial a).stage.vm = 0 := rfl
      simp only [c,attempted,requested,idx] at head
      split at head
      · contradiction
      split at head
      · split at head
        · exact List.mem_singleton.mp head
        · contradiction
      · contradiction
    · split at tail
      · contradiction
      · rw [CodeC10InputErase.silent quiet] at tail
        contradiction
  · contradiction

theorem built :
    build (extended f raw extra rows gas) =
      if retain (raw::extra) then build (batch f raw rows gas) else none := by
  split
  · rename_i ok
    have only : retain [raw] := by
      refine retained.mpr ⟨by simp,?_⟩
      intro r h
      exact (retained.mp ok).2 r (List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))
    symm
    apply CodeC10InputErase.same
    refine ⟨⟨.privateRun ⟨rfl,rfl,only.trans ok.symm,rfl,rfl,rfl,?_⟩,rfl,rfl⟩,.nil⟩
    intro i h
    cases onlyFirst f h
    rfl
  · rename_i bad
    simp [extended,build,CodeC10InputStages.request,CodeC10InputStages.prepare,
      CodeC10InputStages.execute,eligible,bad]

theorem extendedPayment (size : raw.length = 99) :
    ((build (extended f raw extra 3 gas)).bind (fun b => TagCover.select b s allow) = some guest ∧
      ledger s (steps allow) = t) ↔
      retain (raw::extra) ∧ (NumericPrivate.decode .integer raw).isSome ∧
      cost ≤ gas ∧ gas < 2^64 ∧ CoverPayment.Ensures allow s t := by
  rw [built]
  split
  · rename_i ok
    rw [and_iff_right ok]
    exact exactPayment f size
  · rename_i bad
    simp [bad]

open Lean in
run_elab do
  for name in #[`NumericCover.same,
      `NumericCover.required,
      `NumericCover.refused,
      `NumericCover.small,
      `NumericCover.exactPayment,
      `NumericCover.paid,
      `NumericCover.onlyFirst,
      `NumericCover.built,
      `NumericCover.extendedPayment] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end NumericCover
