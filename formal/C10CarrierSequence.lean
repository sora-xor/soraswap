/- SPDX-License-Identifier: Apache-2.0 -/
import C10CarrierGate

namespace CarrierSequence
open SoraSwap
open MultiSigner (Step events ledger)
open SignerTimeline (Population Event)
open TransactionJournal (Checkpoint advance)
open TransactionOnce (stamp reserve)
open PostedHistory (Batch posted)
open WireList (Capture)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open CodeC10Privacy (Packet Channel)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open WireNetwork (taira)
set_option Elab.async false
open CarrierSources (Source Ticket Outcome payments payload ids tickets identify)
open CarrierCalls (Claim collect claim classify evidence includeTicket)
open MultiSigner (Call invocations)
open RequestSigning.Projection (Network)
open WireList (item project)
open SerialGate (Policy Entry)
open SerialRun (steps receipts)
open SerialRelease (release)
open CarrierIndex (Sound publish)
open CarrierGate (Head Proposal check)

variable {n : Nat} {p : Population} {cfg : Policy}
  {start mid last : Head n} {job next : Proposal p n} {raw out key : Bytes}
  {k i j h : Nat} {v : Capture} {t : Ticket} {a : Source}
variable {jobs other : List (Proposal p n)}

def blocks (jobs : List (Proposal p n)) := jobs.map (fun job => ids job.sources)

def replay (cfg : Policy) (start : Head n) : List (Proposal p n) → Option (Head n)
  | [] => some start
  | job :: jobs => (check cfg start job).bind fun pair => replay cfg pair.1 jobs

theorem cons : replay cfg start (job :: jobs) = some last ↔
    ∃ mid reply, check cfg start job = some (mid,reply) ∧ replay cfg mid jobs = some last := by
  simp only [replay,Option.bind_eq_some_iff,Prod.exists]

theorem append : replay cfg start (jobs ++ other) = some last ↔
    ∃ mid, replay cfg start jobs = some mid ∧ replay cfg mid other = some last := by
  induction jobs generalizing start with
  | nil => simp [replay]
  | cons x xs ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨m,reply,one,tail⟩
      obtain ⟨u,two,three⟩ := ih.mp tail
      exact ⟨u,cons.mpr ⟨m,reply,one,two⟩,three⟩
    · rintro ⟨u,front,three⟩
      obtain ⟨m,reply,one,two⟩ := cons.mp front
      exact ⟨m,reply,one,ih.mpr ⟨u,two,three⟩⟩

theorem membership (ok : replay cfg start jobs = some last) :
    CarrierHistory.append start.index (blocks jobs) = some last.index := by
  induction jobs generalizing start with
  | nil => cases ok; rfl
  | cons x xs ih =>
    obtain ⟨m,reply,one,two⟩ := cons.mp ok
    have yes := (CarrierGate.accepted.mp one).1
    rw [← (CarrierIndex.progress yes).1] at yes
    exact Option.bind_eq_some_iff.mpr ⟨m.index,yes,ih two⟩

theorem count (ok : replay cfg start jobs = some last) :
    last.index.tip = start.index.tip + jobs.length := by
  simpa [blocks] using CarrierHistory.depth (membership ok)

theorem same (ok : replay cfg start jobs = some last) (eq : start.index.tip = last.index.tip) :
    start = last := by
  have len := count ok
  have zero := List.eq_nil_of_length_eq_zero (show jobs.length = 0 by omega)
  subst jobs
  exact Option.some.inj ok

theorem payments (valid : start.book.used.Nodup) (ok : replay cfg start jobs = some last) :
    advance 369 taira start.book (jobs.flatMap fun x => steps x.pages)
      (jobs.flatMap fun x => receipts x.pages) = some last.book := by
  induction jobs generalizing start with
  | nil =>
    cases ok
    exact TransactionJournal.empty valid
  | cons x xs ih =>
    obtain ⟨m,reply,one,two⟩ := cons.mp ok
    have path := CarrierGate.serial one
    exact TransactionJournal.append (SerialRelease.journal path)
      (ih (SerialRelease.sameLedger path).2.2 two)

theorem unique (sound : Sound start.index) (ok : replay cfg start jobs = some last) :
    (blocks jobs).flatten.Nodup ∧
      ∀ k ∈ (blocks jobs).flatten, start.index.lookup k = none := by
  exact CarrierHistory.unique sound (membership ok)

theorem recorded (sound : Sound start.index)
    (ok : replay cfg start (jobs ++ job :: other) = some last)
    (hit : key ∈ ids job.sources) :
    last.index.lookup key = some (start.index.tip + jobs.length + 1) := by
  have path := membership ok
  rw [blocks,List.map_append,List.map_cons] at path
  simpa using CarrierHistory.atHeight sound path hit

theorem noRetry (sound : Sound start.index) (ok : check cfg start job = some (last,raw))
    (tail : replay cfg last jobs = some mid)
    (seen : key ∈ ids job.sources) (hit : key ∈ ids next.sources) :
    check cfg mid next = none := by
  have path := (CarrierGate.accepted.mp ok).1
  have safe := CarrierIndex.preserved sound path
  have blocked := CarrierHistory.refused (parent := next.parent) safe (membership tail)
    (show last.index.lookup key = some last.index.tip by
      rw [CarrierIndex.recorded path,ite_eq_left seen]) hit
  apply Option.eq_none_iff_forall_not_mem.mpr
  rintro ⟨u,b⟩ future
  rw [(CarrierGate.accepted.mp future).1] at blocked
  contradiction

open Lean in
run_elab do
  for name in #[`CarrierSequence.cons,
      `CarrierSequence.append,
      `CarrierSequence.membership,
      `CarrierSequence.count,
      `CarrierSequence.same,
      `CarrierSequence.payments,
      `CarrierSequence.unique,
      `CarrierSequence.recorded,
      `CarrierSequence.noRetry] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CarrierSequence
