/- SPDX-License-Identifier: Apache-2.0 -/
import C10ExportWallet
import SoraSwap.EmissionSource

/-! Connect the private writer to the owner service. Structural recovery
holds for every reply. A real reader issuance and authentic history
are separately required for conclusions about native deliveries. -/
namespace EmissionReader
open SoraSwap
open EmissionInput (Projection document supported)
open EmissionIdentity (Same)
open EmissionSource (Channel Written History)
open ExportGate (Envelope)
open ExportServer (Service Ready context inputs serve)
open ExportProof (Observation)
open SignerTimeline (Population)
open QuantityCoverage (Authority)
open KeyedWorld (World)
open ExportReader (decision)
open StatementCommit (Store)
open StatementAuthority (Attempt)
open EventPrivacy (Amounts)
open PurposeReader (Ticket)
open CredentialGuard (Secure allUsers)
open MultiSigner (events)

variable {pop : Population} {n : Nat}

structure Evidence (a : Service pop n) (e : Envelope) (auth : Authority) (seen : Observation)
    (w v : NativeProgram.Store) (first last : World) where
  channel : Channel auth seen a.policy.key e
  witnesses : ∀ p, channel.issued e p → ExportProof.Safe (document p) a.pages first last
  runs : GrantSeries.Tracked a.env pop a.data.s w v a.data.xs a.jobs
  mapped : AssetTrace.Mapped bundle (MultiSigner.invocations a.data.xs)
  backed : Ledger.Backed a.data.s

variable {a : Service pop n} {e : Envelope} {auth : Authority} {seen : Observation}
  {w v : NativeProgram.Store} {first last : World} {s : Store} {request : Attempt}
  {q : Amounts} {p : Projection}

def trust (h : Evidence a e auth seen w v first last) :
    ExportReader.Trust a e auth seen w v first last where
  issuer := EmissionSource.issuer h.channel
  pages r ready := by
    obtain ⟨x,issued,_,_,rfl,_⟩ := EmissionSource.source h.channel ready.accepted
    exact h.witnesses x issued
  runs := h.runs
  mapped := h.mapped
  backed := h.backed

theorem rejected (bad : ¬ EmissionRecovery.possible e.wire) :
    serve a e s request = (s,none) :=
  ExportServer.rejected (ExportGate.impossible bad)

theorem recover (ok : (serve a e s request).2 = some q) :
    ∃ x, Ready a e (document x) ∧ Written x e ∧
      EmissionRecovery.recover (document x) = some x ∧
      ∀ y, Written y e → Same x y := by
  obtain ⟨r,h,_⟩ := ExportServer.selected ok
  obtain ⟨x,found,ran,rfl,all⟩ := EmissionSource.reconstruct h.accepted
  exact ⟨x,h,ran,found,all⟩

theorem observed (h : Evidence a e auth seen w v first last) :
    (serve a e s request).2 = (decision a e s request).map (PurposePrivacy.total a.data) :=
  ExportReader.observe (trust h)

theorem release (h : Evidence a e auth seen w v first last)
    (ok : (serve a e s request).2 = some q) :
    ∃ x ticket, h.channel.issued e x ∧ Written x e ∧ History auth seen x ∧
      Ready a e (document x) ∧ decision a e s request = some ticket ∧
      ticket.reader.key ≠ a.policy.key ∧
      StatementPermit.Grant (PurposeRelease.describe (inputs a (document x)) a.server)
        a.server.book [] request ticket ∧
      PurposeReader.Current a.server.directory a.data.r.keys a.data.d ticket ∧
      GrantOwner.Owner (context a (document x)) (inputs a (document x)) a.server ticket ∧
      GrantReview.Verified (context a (document x)) (inputs a (document x)) a.jobs
        w v auth first last x.events ∧
      Secure allUsers (events a.data.xs) ∧ CredentialBinding.Bound a.data.derive (events a.data.xs) ∧
      q = PurposePrivacy.total a.data ticket ∧
      (MultiSigner.ledger a.data.s a.data.xs).balance ticket.asset ticket.wallet + q.debited =
        a.data.s.balance ticket.asset ticket.wallet + q.credited := by
  obtain ⟨r,ticket,ready,_,choice,key,signed,current,owner,pass,secure,bound,total,amount⟩ :=
    ExportReader.authorized (trust h) ok
  obtain ⟨x,issued,ran,history,rfl,_⟩ := EmissionSource.source h.channel ready.accepted
  exact ⟨x,ticket,issued,ran,history,ready,choice,key,signed,current,owner,pass,secure,bound,total,amount⟩

theorem reviewed (h : Evidence a e auth seen w v first last)
    (ok : (serve a e s request).2 = some q) (issued : h.channel.issued e p) :
    supported p = true ∧ Ready a e (document p) ∧
    GrantReview.Verified (context a (document p)) (inputs a (document p)) a.jobs
      w v auth first last p.events := by
  obtain ⟨r,_,ready,_,_,_,_,_,_,pass,_⟩ := ExportReader.authorized (trust h) ok
  have wrote := h.channel.writer _ _ issued
  obtain rfl := EmissionSource.original wrote ready.accepted
  obtain ⟨_,_,ran⟩ := wrote
  exact ⟨(EmissionIdentity.success.mp (EmissionWriter.transport ran).1).2.1,ready,pass⟩

theorem statement (h : Evidence a e auth seen w v first last)
    (ok : (serve a e s request).2 = some q) (issued : h.channel.issued e p) :
    ∃ ticket tok, decision a e s request = some ticket ∧ ticket.reader.key ≠ a.policy.key ∧
      q = PurposePrivacy.total a.data ticket ∧
      LifeReader.Registered (context a (document p)) (inputs a (document p)) a.jobs auth
        (a.data.r.keys.definition ticket.asset) tok ∧
      ∀ (i : Nat) (x : EmissionInput.Checked) (j : Nat) (raw : QuantityFact.Fact StateRoot.Bytes),
        p.checked[i]? = some x → x.call.effects[j]? = some raw →
        a.data.r.keys.wallet ticket.asset ticket.wallet ∈ LifeWallet.legs raw →
        raw.definition = a.data.r.keys.definition ticket.asset ∧ raw.incarnation = tok ∧
        ∃ host, LifeHistory.Live (inputs a (document p)) (document p).clock i host x.call raw := by
  obtain ⟨r,ticket,tok,ready,choice,key,amount,current,all⟩ := ExportWallet.statement (trust h) ok
  obtain rfl := EmissionSource.original (h.channel.writer _ _ issued) ready.accepted
  refine ⟨ticket,tok,choice,key,amount,current,?_⟩
  intro i x j raw found
  apply all i x.call j raw
  simp only [document,List.getElem?_map,found,Option.map_some]

end EmissionReader

open Lean in
run_elab do
  for name in #[
      `EmissionReader.rejected,
      `EmissionReader.recover,
      `EmissionReader.observed,
      `EmissionReader.release,
      `EmissionReader.reviewed,
      `EmissionReader.statement] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
