/- SPDX-License-Identifier: Apache-2.0 -/
import C10ExportServer
import C10ExportWriter

/-! Trusted acquisition is separate from verified byte transport.
The installed review uses the authenticated record, the supplied page
witnesses and an independently tracked series of native executions. -/
namespace ExportReader
open SoraSwap
open ExportRecord (Record)
open ExportGate (Envelope)
open ExportProof (Observation Issuer)
open ExportServer (Service context inputs Ready serve prepare)
open SignerTimeline (Population)
open KeyedWorld (World)
open GrantSeries (Tracked)
open QuantityCoverage (Authority Authentic)
open PurposeReader (Ticket)
open PurposePrivacy (total)
open StatementCommit (Store)
open StatementAuthority (Attempt)
open EventPrivacy (Amounts)
open CredentialGuard (Secure allUsers)
open MultiSigner (events Step)

variable {pop p : Population} {n m : Nat}

structure Trust (a : Service pop n) (e : Envelope) (auth : Authority) (seen : Observation)
    (w v : NativeProgram.Store) (first last : World) where
  issuer : Issuer auth seen a.policy.key e
  pages : ∀ x, Ready a e x → ExportProof.Safe x a.pages first last
  runs : Tracked a.env pop a.data.s w v a.data.xs a.jobs
  mapped : AssetTrace.Mapped bundle (MultiSigner.invocations a.data.xs)
  backed : Ledger.Backed a.data.s

def decision (a : Service pop n) (e : Envelope) (s : Store) (request : Attempt) :=
  if s request.request.nonce then none else
    (prepare a e).bind fun r => GrantPrivacy.decision (context a r) (inputs a r)
      a.jobs a.server [] request

variable {a : Service pop n} {e : Envelope} {s : Store} {request : Attempt} {r : Record}
  {q : Amounts} {auth : Authority} {seen : Observation} {w v : NativeProgram.Store}
  {first last : World}

theorem retime {env : GrantRecord.Env n} {state : Ledger.State n} {xs : List (Step pop n)}
    {jobs : List (GrantRecord.Tx n)} (runs : Tracked env pop state w v xs jobs)
    (clock : LifeClock.Capture) : Tracked {env with clock := clock} pop state w v xs jobs := by
  induction runs with
  | empty => exact .empty _ _ _
  | next issued same _ ih => exact .next issued same ih

theorem provenance (trust : Trust a e auth seen w v first last) (h : Ready a e r) :
    Authentic auth (inputs a r).e r.events first last ∧ seen a.policy.expected r.clock r.paths := by
  refine ⟨ExportProof.authentic trust.issuer h.accepted (trust.pages _ h) h.events,?_⟩
  rw [← h.accepted.selected]
  exact (ExportProof.acquired trust.issuer h.accepted).observed

theorem verified (trust : Trust a e auth seen w v first last) (h : Ready a e r)
    (check : GrantReview.review (context a r) (inputs a r) a.jobs = true) :
    GrantReview.Verified (context a r) (inputs a r) a.jobs w v auth first last r.events :=
  GrantReview.checked _root_.checked trust.mapped trust.backed (provenance trust h).1
    (retime trust.runs r.clock) check

theorem observe (trust : Trust a e auth seen w v first last) :
    (serve a e s request).2 = (decision a e s request).map (total a.data) := by
  unfold serve decision
  cases h : prepare a e with
  | none => cases s request.request.nonce <;> rfl
  | some x =>
    simp only [GrantPrivacy.response,GrantPrivacy.observe (verified trust (ExportServer.prepared.mp h))]
    cases s request.request.nonce <;> rfl

theorem privateView {b : Service p m} {other : Envelope} {t : Store} {next : Attempt}
    {auth' : Authority} {seen' : Observation} {u z : NativeProgram.Store} {f l : World}
    (left : Trust a e auth seen w v first last) (right : Trust b other auth' seen' u z f l)
    (same : (decision a e s request).isSome = (decision b other t next).isSome)
    (visible : ∀ x y, decision a e s request = some x → decision b other t next = some y →
      total a.data x = total b.data y) :
    (serve a e s request).2 = (serve b other t next).2 := by
  rw [observe left,observe right]
  cases h : decision a e s request <;> cases k : decision b other t next <;>
    rw [h,k] at same <;> try contradiction
  · rfl
  · exact congrArg some (visible _ _ h k)

def history (a : Service pop n) (d : CredentialBinding.Derive) (ys : List (Step p n)) :
    Service p n := ⟨a.policy,a.env,PurposePrivacy.history a.data d ys,a.pages,a.jobs,a.server⟩

theorem independent {d : CredentialBinding.Derive} {ys : List (Step p n)}
    (hashes : pop.sha = p.sha) (fields : pop.fields = p.fields)
    (publicKeys : pop.verification = p.verification)
    (observed : SignerAudit.inputs a.data.xs = SignerAudit.inputs ys)
    (secure : Secure allUsers (events a.data.xs) ↔ Secure allUsers (events ys))
    (pairs : CredentialBinding.Bound a.data.derive (events a.data.xs) ↔
      CredentialBinding.Bound d (events ys)) :
    (serve a e s request).2 = (serve (history a d ys) e s request).2 := by
  have unchanged : prepare (history a d ys) e = prepare a e := by
    unfold prepare
    congr 1
    funext doc
    simp only [ExportServer.valid,history,GrantOwner.signers,PurposePrivacy.history,observed,publicKeys]
    rfl
  unfold serve
  rw [unchanged]
  cases prepare a e with
  | none => rfl
  | some x =>
    simp only [GrantPrivacy.response]
    rw [GrantPrivacy.independent (c := inputs a x) hashes fields publicKeys observed secure pairs]
    rfl

set_option maxHeartbeats 1200000 in
theorem authorized (trust : Trust a e auth seen w v first last)
    (ok : (serve a e s request).2 = some q) :
    ∃ x ticket, Ready a e x ∧ seen a.policy.expected x.clock x.paths ∧
      decision a e s request = some ticket ∧ ticket.reader.key ≠ a.policy.key ∧
      StatementPermit.Grant (PurposeRelease.describe (inputs a x) a.server) a.server.book [] request ticket ∧
      PurposeReader.Current a.server.directory a.data.r.keys a.data.d ticket ∧
      GrantOwner.Owner (context a x) (inputs a x) a.server ticket ∧
      GrantReview.Verified (context a x) (inputs a x) a.jobs w v auth first last x.events ∧
      Secure allUsers (events a.data.xs) ∧ CredentialBinding.Bound a.data.derive (events a.data.xs) ∧
      q = total a.data ticket ∧
      (MultiSigner.ledger a.data.s a.data.xs).balance ticket.asset ticket.wallet + q.debited =
        a.data.s.balance ticket.asset ticket.wallet + q.credited := by
  obtain ⟨x,h,reply⟩ := ExportServer.selected ok
  obtain ⟨native,source⟩ := provenance trust h
  obtain ⟨free,_,answer⟩ := GrantPrivacy.winner reply
  obtain ⟨ticket,grant,current,owner,pass,secure,bound,amount,accounting,_⟩ :=
    GrantServer.authorized (env := context a x) (c := inputs a x) trust.mapped trust.backed native (retime trust.runs x.clock) answer
  obtain ⟨chosen,selected,_⟩ := Option.bind_eq_some_iff.mp answer
  have same := Option.some.inj ((StatementPermit.authorize_iff.mpr grant).symm.trans
    (StatementPermit.authorize_iff.mpr (GrantServer.grant.mp selected).1))
  subst chosen
  refine ⟨x,ticket,h,source,?_,h.separate _ grant.member,grant,current,owner,pass,
    secure,bound,amount,accounting⟩
  simp only [decision,free,Bool.false_eq_true,ite_false,ExportServer.prepared.mpr h]
  exact selected

end ExportReader

open Lean in
run_elab do
  for name in #[
      `ExportReader.retime,
      `ExportReader.provenance,
      `ExportReader.verified,
      `ExportReader.observe,
      `ExportReader.privateView,
      `ExportReader.independent,
      `ExportReader.authorized] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
