/- SPDX-License-Identifier: Apache-2.0 -/
import C10CarrierDisclosure

namespace CarrierArchive
open SoraSwap
open CarrierGate (Head Proposal check)
open CarrierSequence (replay)
open SerialGate (Policy Entry)
open SerialRun (steps receipts)
open SerialSecurity (data Screened)
open SignerTimeline (Population)
open MultiSigner (events)
open SigningFiles (Bytes)
open CodeC10Privacy (Channel)
set_option Elab.async false

variable {p : Population} {n : Nat} {cfg : Policy} {start last : Head n}
  {job : Proposal p n} {jobs front rest : List (Proposal p n)} {raw : Bytes}
  {order : List (Option Channel)}

def pages (jobs : List (Proposal p n)) := jobs.flatMap Proposal.pages

/-- Compute the individual histories privately. Only the successful
combined release supplies bytes for publication. -/
def release (cfg : Policy) (start : Head n) (jobs : List (Proposal p n))
    (order : List (Option Channel)) : Option (Head n × Bytes) :=
  (replay cfg start jobs).bind fun last =>
    (SerialRelease.release cfg start.book (pages jobs) order).map fun result =>
      (last,result.2)

theorem agrees {book : TransactionJournal.Checkpoint n}
    (path : replay cfg start jobs = some last)
    (joined : SerialRelease.release cfg start.book (pages jobs) order = some (book,raw)) :
    last.book = book := by
  obtain ⟨⟨ys,run⟩,_⟩ := SerialRelease.accepted.mp joined
  have separate := CarrierSequence.payments (SerialRun.valid run) path
  have combined := SerialRelease.journal joined
  simp only [steps,receipts,pages,List.flatMap_assoc] at combined
  exact TransactionJournal.stable separate combined

theorem accepted : release cfg start jobs order = some (last,raw) ↔
    replay cfg start jobs = some last ∧
    SerialRelease.release cfg start.book (pages jobs) order = some (last.book,raw) := by
  simp only [release,Option.bind_eq_some_iff,Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨_,path,book,_,joined,rfl,rfl⟩
    rw [agrees path joined]
    exact ⟨path,joined⟩
  · rintro ⟨path,joined⟩
    exact ⟨_,path,_,_,joined,rfl,rfl⟩

theorem output (ok : release cfg start jobs order = some (last,raw)) :
    raw = jobs.flatMap (fun block => data block.pages) := by
  have eq := SerialRelease.bytes (SerialRelease.accepted.mp (accepted.mp ok).2).2
  simpa only [SerialRelease.merge,pages,data,List.flatMap_assoc] using eq

theorem interval (ok : release cfg start jobs order = some (last,raw)) (split : jobs = front ++ job :: rest) :
    ∃ before after bytes, replay cfg start front = some before ∧
      check cfg before job = some (after,bytes) ∧ replay cfg after rest = some last ∧
      raw = data (pages front) ++ bytes ++ data (pages rest) := by
  obtain ⟨path,joined⟩ := accepted.mp ok
  rw [split] at path
  obtain ⟨before,first,tail⟩ := CarrierSequence.append.mp path
  obtain ⟨after,b,one,later⟩ := CarrierSequence.cons.mp tail
  have block := SerialRelease.bytes (SerialRelease.accepted.mp (CarrierGate.serial one)).2
  have all := SerialRelease.bytes (SerialRelease.accepted.mp joined).2
  exact ⟨before,after,b,first,one,later,by
    rw [all,block,split]
    simp only [pages,SerialRelease.merge,data,List.flatMap_append,List.flatMap_cons,List.append_assoc]⟩

theorem covered (ok : release cfg start jobs order = some (last,raw)) (split : jobs = front ++ rest) :
    raw = data (pages front) ++ data (pages rest) ∧
    Screened cfg (pages jobs) (data (pages front) ++ data (pages rest)) := by
  apply SerialSecurity.across (accepted.mp ok).2
  rw [split,pages,List.flatMap_append]
  rfl

theorem recorded (sound : CarrierIndex.Sound start.index) (ok : release cfg start jobs order = some (last,raw)) :
    last.index.tip = start.index.tip + jobs.length ∧
    (CarrierSequence.blocks jobs).flatten.Nodup ∧ last.book.used.Nodup := by
  obtain ⟨path,joined⟩ := accepted.mp ok
  exact ⟨CarrierSequence.count path,(CarrierSequence.unique sound path).1,
    (SerialRelease.sameLedger joined).2.2⟩

open Lean in
run_elab do
  for name in #[`CarrierArchive.agrees,
      `CarrierArchive.accepted,
      `CarrierArchive.output,
      `CarrierArchive.interval,
      `CarrierArchive.covered,
      `CarrierArchive.recorded] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CarrierArchive
