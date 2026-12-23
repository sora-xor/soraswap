/- SPDX-License-Identifier: Apache-2.0 -/
import C10CarrierArchive
import C10CarrierFixture

namespace CarrierArchiveFixture
open SoraSwap
open SerialFixture (policy prior first second)
open CarrierFixture (start next)
open NativeOwnerRules (Encoding)
open NativeC10Consent (Users)
open WalletAdmission (directory)
open CarrierGate (Head Proposal check)
open CarrierArchive (release)
open SerialGate (commit inspect)
open SigningFiles (Bytes)
set_option Elab.async false

def one : Proposal directory 2 := ⟨1,[],[first],[none],[]⟩
def two : Proposal directory 2 := ⟨2,[],[second],[none],[]⟩
def finish : Head 2 := ⟨prior,CarrierIndex.record next.index []⟩

variable (enc : Encoding) (base : Users)

private theorem single {n : Nat} {p : SignerTimeline.Population} {cfg : SerialGate.Policy}
    {a : SerialGate.Entry p n} {head : TransactionJournal.Checkpoint n} {r : Bytes}
    (valid : head.used.Nodup) (pass : inspect cfg head.balances a = some r)
    (ok : commit cfg head a = some (head,r)) :
    SerialRelease.release cfg head [a] a.order = some (head,r) := by
  apply SerialRelease.accepted.mpr
  refine ⟨⟨[r],SerialRun.cons.mpr ⟨_,_,[],ok,SerialRun.empty.mpr ⟨valid,rfl,rfl⟩,rfl⟩⟩,?_⟩
  simpa [SerialRelease.merge,SerialRun.steps,SerialRun.receipts] using pass

private theorem emptyIndex (s : CarrierIndex.State) :
    CarrierIndex.publish s s.tip [] = some (CarrierIndex.record s []) := by
  exact CarrierIndex.accepted.mpr ⟨rfl,CarrierIndex.valid.mpr ⟨by simp,List.nodup_nil⟩,rfl⟩

theorem firstBlock : check (policy enc base) start one = some (next,[]) := by
  have valid : prior.used.Nodup := by simp [prior,SerialExamples.used]
  have pass : inspect (policy enc base) prior.balances first = some [] :=
    (AttemptFixture.denied enc base).2.2.1
  exact CarrierGate.accepted.mpr ⟨emptyIndex start.index,rfl,rfl,single valid pass
    (SerialGate.noPayment valid (AttemptFixture.denied enc base).2.1 pass)⟩

theorem secondBlock : check (policy enc base) next two = some (finish,[]) := by
  have valid : prior.used.Nodup := by simp [prior,SerialExamples.used]
  have pass : inspect (policy enc base) prior.balances second = some [] := SerialFixture.noIdle enc base
  exact CarrierGate.accepted.mpr ⟨emptyIndex next.index,rfl,rfl,single valid pass
    (SerialGate.noPayment valid (AttemptFixture.denied enc base).2.1 pass)⟩

theorem combined : release (policy enc base) start [one,two] [] = some (finish,[]) := by
  exact CarrierArchive.accepted.mpr
    ⟨CarrierSequence.cons.mpr ⟨_,_,firstBlock enc base,
      CarrierSequence.cons.mpr ⟨_,_,secondBlock enc base,rfl⟩⟩,SerialFixture.accepted enc base⟩

theorem duplicate {p : SignerTimeline.Population} {n : Nat} (cfg : SerialGate.Policy)
    (s : Head n) (job : Proposal p n) :
    release cfg s [job,job] [] = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  rintro ⟨last,reply⟩ ok
  obtain ⟨_,_,left,tail⟩ := CarrierSequence.cons.mp (CarrierArchive.accepted.mp ok).1
  obtain ⟨_,_,bad,_⟩ := CarrierSequence.cons.mp tail
  have firstTip := CarrierIndex.progress (CarrierGate.accepted.mp left).1
  have lastTip := CarrierIndex.progress (CarrierGate.accepted.mp bad).1
  omega

theorem repeated :
    release (policy enc base) start [one,one] [] = none := by
  exact duplicate _ _ _

open Lean in
run_elab do
  for name in #[`CarrierArchiveFixture.firstBlock,
      `CarrierArchiveFixture.secondBlock,
      `CarrierArchiveFixture.combined,
      `CarrierArchiveFixture.duplicate,
      `CarrierArchiveFixture.repeated] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CarrierArchiveFixture
