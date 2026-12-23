/- SPDX-License-Identifier: Apache-2.0 -/
import C10CarrierAttempts
import C10SerialSecurity
import C10SerialRecovery

namespace CarrierGate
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

structure Head (n : Nat) where
  book : Checkpoint n
  index : CarrierIndex.State

/-- Sources are independent evidence in frozen carrier order. Marks run
over invocations in step order, including calls that never reached a block. -/
structure Proposal (p : Population) (n : Nat) where
  parent : Nat
  sources : List Source
  pages : List (Entry p n)
  marks : List (Option Capture)
  order : List (Option Channel)

variable {n : Nat} {p : Population} {cfg : Policy}
  {start mid last : Head n} {job next : Proposal p n} {raw out key : Bytes}
  {k i j h : Nat} {v : Capture} {t : Ticket} {a : Source}

def check (cfg : Policy) (start : Head n) (job : Proposal p n) : Option (Head n × Bytes) :=
  if CarrierAttempts.check 369 taira start.book.balances (steps job.pages) job.marks job.sources ∧
      payments job.sources = (receipts job.pages).map payload then
    (publish start.index job.parent (ids job.sources)).bind fun index =>
      (release cfg start.book job.pages job.order).map fun (book,reply) => (⟨book,index⟩,reply)
  else none

theorem accepted : check cfg start job = some (last,raw) ↔
    publish start.index job.parent (ids job.sources) = some last.index ∧
    CarrierAttempts.check 369 taira start.book.balances (steps job.pages) job.marks job.sources = true ∧
    payments job.sources = (receipts job.pages).map payload ∧
    release cfg start.book job.pages job.order = some (last.book,raw) := by
  cases last
  unfold check
  split
  · rename_i yes
    simp [yes.1,yes.2,Option.bind_eq_some_iff,Option.map_eq_some_iff,Prod.exists,and_assoc]
    constructor
    · rintro ⟨_,one,_,_,two,rfl,rfl,rfl⟩
      exact ⟨one,two⟩
    · rintro ⟨one,two⟩
      exact ⟨_,one,_,_,two,rfl,rfl,rfl⟩
  · rename_i no
    exact ⟨fun h => by contradiction,fun h => False.elim (no ⟨h.2.1,h.2.2.1⟩)⟩

theorem serial (ok : check cfg start job = some (last,raw)) :
    release cfg start.book job.pages job.order = some (last.book,raw) := by
  exact (accepted.mp ok).2.2.2

theorem committed (ok : check cfg start job = some (last,raw)) :
    last.book.balances = ledger start.book.balances (steps job.pages) ∧
    last.book.used = start.book.used ++ (receipts job.pages).map (stamp PayloadHash.digest) ∧
    last.book.used.Nodup ∧ last.index.tip = start.index.tip + 1 ∧
    (ids job.sources).Nodup := by
  obtain ⟨balance,book,distinct⟩ := SerialRelease.sameLedger (serial ok)
  exact ⟨balance,book,distinct,(CarrierIndex.progress (accepted.mp ok).1).2⟩

theorem stored (ok : check cfg start job = some (last,raw)) (hit : a ∈ job.sources) :
    last.index.lookup (identify a) = some last.index.tip := by
  rw [CarrierIndex.recorded (accepted.mp ok).1,ite_eq_left (CarrierSources.bound hit)]

theorem entry (ok : check cfg start job = some (last,raw)) (hit : t ∈ tickets job.sources) :
    last.index.lookup (CallPayload.transactionId t.raw) = some last.index.tip := by
  obtain ⟨x,mem,eq⟩ := List.mem_filterMap.mp hit
  cases x with
  | outside => contradiction
  | tracked w => cases Option.some.inj eq; exact stored ok mem

theorem location (ok : check cfg start job = some (last,raw)) (hit : (receipts job.pages)[k]? = some v) :
    ∃ left right, job.sources = left ++ .tracked ⟨payload v,.paid⟩ :: right ∧
      (payments left).length = k := by
  apply CarrierSources.payment
  rw [(accepted.mp ok).2.2.1,List.getElem?_map,hit]
  rfl

theorem stale (mismatch : start.index.tip ≠ job.parent) :
    check cfg start job = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  rintro ⟨last,reply⟩ ok
  exact mismatch (CarrierIndex.progress (accepted.mp ok).1).1

theorem replay (seen : start.index.lookup key = some h)
    (prior : h ≤ start.index.tip) (hit : key ∈ ids job.sources) :
    check cfg start job = none := by
  simp [check,CarrierIndex.refuse seen prior hit]

open Lean in
run_elab do
  for name in #[`CarrierGate.accepted,
      `CarrierGate.serial,
      `CarrierGate.committed,
      `CarrierGate.stored,
      `CarrierGate.entry,
      `CarrierGate.location,
      `CarrierGate.stale,
      `CarrierGate.replay] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CarrierGate
