/- SPDX-License-Identifier: Apache-2.0 -/
import C10CarrierOperation

namespace CarrierRejection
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
open CarrierIdentity (key)
open PostedHistory (batch)
open CanonicalRequest (Accepted)
open WireList (capture)

variable {n : Nat} {p : Population} {cfg : Policy}
  {start mid last : Head n} {job next : Proposal p n} {raw out : Bytes}
  {k i j h : Nat} {v : Capture} {t : Ticket} {a : Source}
variable {l r : List (Step p n)} {c : Call n} {u : Capture} {req : Accepted}
  {jobs : List (Proposal p n)}

theorem single (ok : check cfg start job = some (last,raw)) (one : a ∈ job.sources) {b : Source}
    (two : b ∈ job.sources) (same : identify a = identify b) : a = b := by
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp one
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp two
  have eq := CarrierSources.unique (CarrierGate.committed ok).2.2.2.2 atI atJ same
  rw [eq] at atI
  exact Option.some.inj (atI.symm.trans atJ)

theorem present (ok : check cfg start job = some (last,raw)) (split : steps job.pages = l ++ .invoke c :: r)
    (hit : job.marks[(invocations l).length]? = some (some v)) :
    Source.tracked ⟨payload v,classify (ledger start.book.balances l) c⟩ ∈ job.sources ∧
    CarrierIdentity.read v.body = some (key v) ∧
    last.index.lookup (key v) = some last.index.tip := by
  obtain ⟨ticket,allowed⟩ := CarrierAttempts.included (CarrierGate.accepted.mp ok).2.1 split hit
  have wire := (CarrierAttempts.authenticated.mp allowed).2.1
  refine ⟨?_,(CarrierIdentity.fromBody wire).2,?_⟩
  case refine_2 =>
    have lookup := CarrierGate.entry ok ticket
    simp only [CarrierIdentity.key,payload] at lookup ⊢
    exact lookup
  obtain ⟨x,mem,eq⟩ := List.mem_filterMap.mp ticket
  cases x with
  | outside => contradiction
  | tracked w => cases Option.some.inj eq; exact mem

theorem signed (ok : check cfg start job = some (last,raw)) (split : steps job.pages = l ++ .invoke c :: r)
    (hit : job.marks[(invocations l).length]? = some (some v))
    (tag : (batch c).tag = some (i,req.val)) :
    (∃ d, Event.send i (.browser d) ∈ events l ∧ req.val = d.sent.req ∧ capture d = v) ∧
    CarrierIdentity.read req.val.body = some (key v) ∧
    (∃ sig, BodyCodec.decode req.val.body "signature_b64" = some sig ∧
      EdDelivery.Evidence (p.verification i) (PayloadHash.signing v.frame.payload) sig) ∧
    EdDelivery.Evidence (p.verification i) (CanonicalRequest.signed (p.sha i) req.val)
      v.frame.headers.signature := by
  obtain ⟨prior,wire,digest⟩ := CarrierAttempts.authenticated.mp
    (CarrierAttempts.included (CarrierGate.accepted.mp ok).2.1 split hit).2
  obtain ⟨body,yes⟩ := (WireList.tagged tag).mp wire
  obtain ⟨_,_,_,⟨sig,read,inner⟩,outer⟩ := WireCheck.accepted.mp yes
  change EdDelivery.Evidence _ (DetachedSigning.Projection.digest p.blake _) _ at inner
  rw [digest] at inner
  exact ⟨(EarlierSend.prior_iff tag).mp prior,by rw [body]; exact (present ok split hit).2.1,
    ⟨sig,read,inner⟩,outer⟩

theorem unpaid (ok : check cfg start job = some (last,raw)) (split : steps job.pages = l ++ .invoke c :: r)
    (hit : job.marks[(invocations l).length]? = some (some v))
    (other : classify (ledger start.book.balances l) c ≠ .paid) :
    AttemptInterval.emptyRange start.book.balances l [.invoke c] ∧
    last.index.lookup (key v) = some last.index.tip ∧
    ∀ cap ∈ receipts job.pages, key cap ≠ key v := by
  obtain ⟨seen,_,held⟩ := present ok split hit
  refine ⟨CarrierCalls.skipped other,held,?_⟩
  intro cap mem same
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨front,rest,eq,_⟩ := CarrierGate.location ok pos
  have paid : Source.tracked ⟨payload cap,.paid⟩ ∈ job.sources := by simp [eq]
  exact other (congrArg Ticket.result (Source.tracked.inj (single ok seen paid same.symm)))

theorem rejected (sound : Sound start.index) (ok : check cfg start job = some (last,raw))
    (split : steps job.pages = l ++ .invoke c :: r)
    (hit : job.marks[(invocations l).length]? = some (some v))
    (fail : Ledger.run c.inv.auth (ledger start.book.balances l) c.inv.ops = none) :
    (∃ i op st, AttemptInterval.Rejected start.book.balances l c i op st) ∧
    (∀ cap ∈ receipts job.pages, key cap ≠ key v) ∧
    ∀ later : List (Proposal p n), ∀ head, CarrierSequence.replay cfg last later = some head →
      ∀ candidate : Proposal p n, key v ∈ ids candidate.sources → check cfg head candidate = none := by
  obtain ⟨seen,_,_⟩ := present ok split hit
  have other : classify (ledger start.book.balances l) c ≠ .paid := by
    rw [CarrierCalls.denied.mpr fail]
    decide
  exact ⟨AttemptInterval.rejected.mp fail,(unpaid ok split hit other).2.2,
    fun _ _ tail _ member =>
      CarrierSequence.noRetry sound ok tail (CarrierSources.bound seen) member⟩

open Lean in
run_elab do
  for name in #[`CarrierRejection.single,
      `CarrierRejection.present,
      `CarrierRejection.signed,
      `CarrierRejection.unpaid,
      `CarrierRejection.rejected] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CarrierRejection
