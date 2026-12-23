/- SPDX-License-Identifier: Apache-2.0 -/
import C10CarrierSequence
import SoraSwap.CarrierIdentity

namespace CarrierOperation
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
open NativeProgram (Store)
open NativePosting (Tagged)
open NativeScale (Layout)
open WireCertificate (Bound)
open WireOperations (Posted)
open AttemptOperation (Witness)
open SerialTrace (Consecutive)
open SerialOperation (Reserved)
open CanonicalRequest (Accepted)

variable {n : Nat} {p : Population} {cfg : Policy}
  {start mid last : Head n} {job next : Proposal p n} {raw out key : Bytes}
  {k i j h : Nat} {v : Capture} {t : Ticket} {a : Source}
variable {cfgStrict : Bool} {m : Layout n} {w z : Store}
  {ts : List Tagged} {bs : List (Batch n)}
  {batch : Batch n} {op : Ledger.Op n} {e : Iroha.LedgerEvent} {pre post : List Tagged}
  {jobs : List (Proposal p n)}

structure Located (start last : Head n) (job : Proposal p n) (k : Nat) (v : Capture) : Prop where
  body : CarrierIdentity.read v.body = some (CarrierIdentity.key v)
  fresh : start.index.lookup (CarrierIdentity.key v) = none
  held : last.index.lookup (CarrierIdentity.key v) = some last.index.tip
  slot : ∃ l r, job.sources = l ++ .tracked ⟨payload v,.paid⟩ :: r ∧
    (payments l).length = k ∧
    ∀ j x, job.sources[j]? = some x → identify x = CarrierIdentity.key v → j = l.length

theorem located (sound : Sound start.index) (ok : check cfg start job = some (last,raw))
    (pos : (receipts job.pages)[k]? = some v) : Located start last job k v := by
  obtain ⟨l,r,split,rank⟩ := CarrierGate.location ok pos
  obtain ⟨_,unused,distinct,_⟩ :=
    (CarrierIndex.fresh sound).mp (CarrierGate.accepted.mp ok).1
  have slot : job.sources[l.length]? = some (.tracked ⟨payload v,.paid⟩) := by
    rw [split,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have member := List.mem_of_getElem? slot
  have pass := (TransactionJournal.accepted.mp (SerialRelease.journal (CarrierGate.serial ok))).2
  obtain ⟨_,_,wire⟩ := WireList.slot (TransactionReceipt.accepted.mp pass).1 pos
  exact ⟨(CarrierIdentity.fromBody wire).2,unused _ (CarrierSources.bound member),
    CarrierGate.stored ok member,l,r,split,rank,fun _ _ hit same =>
      CarrierSources.unique distinct hit slot same⟩

theorem refusedAgain (sound : Sound start.index) (ok : check cfg start job = some (last,raw))
    (pos : (receipts job.pages)[k]? = some v)
    (tail : CarrierSequence.replay cfg last jobs = some mid)
    (later : a ∈ next.sources) (same : identify a = CarrierIdentity.key v) :
    check cfg mid next = none := by
  obtain ⟨l,r,split,_⟩ := CarrierGate.location ok pos
  have mem : Source.tracked ⟨payload v,.paid⟩ ∈ job.sources := by simp [split]
  apply CarrierSequence.noRetry sound ok tail (CarrierSources.bound mem)
  change CarrierIdentity.key v ∈ _
  rw [← same]
  exact CarrierSources.bound later

theorem atOperation
    (sound : Sound start.index)
    (trace : Consecutive cfg m cfgStrict p start.book.balances w z job.pages ts bs)
    (ok : check cfg start job = some (last,raw))
    (slot : bs[k]? = some batch) (hit : batch.ops[i]? = some op) :
    ∃ pre post left right cap j req,
      Posted m start.book.balances last.book.balances w z ts bs k i batch op pre post left right ∧
      Bound cfg.enc m cfg.protect p start.book.balances (steps job.pages) bs (job.pages.flatMap Entry.packets)
        cfg.forms cfg.secrets raw job.order (receipts job.pages) k i batch op left cap j req ∧
      Witness start.book.balances (steps job.pages) bs k i batch op cap j req ∧
      Reserved start.book last.book p job.pages k j cap ∧
      Located start last job k cap := by
  obtain ⟨pre,post,left,right,cap,user,req,record,signature,witness,guarded⟩ :=
    SerialOperation.atOperation trace (CarrierGate.serial ok) slot hit
  exact ⟨_,_,_,_,_,_,_,record,signature,witness,guarded,located sound ok guarded.receipt⟩

theorem atEvent
    (sound : Sound start.index)
    (trace : Consecutive cfg m cfgStrict p start.book.balances w z job.pages ts bs)
    (ok : check cfg start job = some (last,raw))
    (physical : ts = pre ++ (true,e) :: post) :
    ∃ k i batch op left right cap j req, m.event op = e ∧
      Posted m start.book.balances last.book.balances w z ts bs k i batch op pre post left right ∧
      Bound cfg.enc m cfg.protect p start.book.balances (steps job.pages) bs (job.pages.flatMap Entry.packets)
        cfg.forms cfg.secrets raw job.order (receipts job.pages) k i batch op left cap j req ∧
      Witness start.book.balances (steps job.pages) bs k i batch op cap j req ∧
      Reserved start.book last.book p job.pages k j cap ∧
      Located start last job k cap := by
  obtain ⟨k,i,b,o,left,right,cap,user,req,eq,record,signature,witness,guarded⟩ :=
    SerialOperation.atEvent trace (CarrierGate.serial ok) physical
  exact ⟨_,_,_,_,_,_,_,_,_,eq,record,signature,witness,guarded,located sound ok guarded.receipt⟩

open Lean in
run_elab do
  for name in #[`CarrierOperation.located,
      `CarrierOperation.refusedAgain,
      `CarrierOperation.atOperation,
      `CarrierOperation.atEvent] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CarrierOperation
