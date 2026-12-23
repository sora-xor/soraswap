/- SPDX-License-Identifier: Apache-2.0 -/
import C10EmissionOperations
import C10EmissionReader

/-! Each released wallet debit has a native delivery, a protected
signing history, a matching public key and the exact host grant in
the original checked transaction. -/
namespace EmissionWallet
open SoraSwap
open EmissionInput (Projection Checked document capture)
open EmissionReader (Evidence)
open EmissionSource (cut)
open EmissionWriter (emit)
open ExportServer (Service serve inputs context)
open ExportReader (decision)
open ExportGate (Envelope)
open ExportProof (Observation)
open StateRoot (Bytes)
open SignerTimeline (Population)
open QuantityCoverage (Authority)
open QuantityFact (Fact)
open KeyedWorld (World)
open StatementCommit (Store)
open StatementAuthority (Attempt)
open EventPrivacy (Amounts)
open PurposeReader (Ticket)
open CredentialGuard (Contains allUsers)

variable {pop : Population} {n : Nat} {a : Service pop n} {e : Envelope}
  {s : Store} {request : Attempt} {q : Amounts} {auth : Authority} {seen : Observation}
  {w v : NativeProgram.Store} {first last : World} {p : Projection}

def Charged (a : Service pop n) (auth : Authority) (p : Projection) (ticket : Ticket n)
    (i j : Nat) (row : Checked) (raw : Fact Bytes) :=
  ∃ delivery policy x left o right u b f is h instr tx start finish z point,
    p.deliveries[i]? = some delivery ∧
    auth.success (cut p) i i delivery.payload delivery.signature ∧
    auth.owns (cut p) i delivery.payload delivery.signature row.call ∧
    KeyedJournal.linked pop.fields a.data.pin x ⟨i,delivery.payload,delivery.signature⟩ = true ∧
    GrantPayment.Link (context a (document p)) (inputs a (document p)) a.jobs p.events
      policy row.call i j x left o right u b raw f is h instr tx start finish z point ∧
    EmissionOperations.Payment (context a (document p)) (inputs a (document p))
      row left u o raw instr tx point ∧
    pop.verification z.approval.ticket.key = ticket.reader.key ∧
    ticket.reader.key = EdPublic.derive (pop.secret z.approval.ticket.key) ∧
    ticket.reader.key ≠ a.policy.key ∧
    x.tag = some (z.approval.ticket.key,z.request) ∧
    (∀ k item, Contains tx.run.p allUsers item →
      ¬ SharedObserver.Before (MultiSigner.events tx.run.xs) k item) ∧
    let wallet := a.env.layout.key ticket.asset ticket.wallet
    wallet.account = tx.invocation.caller ∧
    NativeWallet.paid wallet (a.env.layout.event o) = f.amount ∧
    NativeC10Delegation.Exact point.before point.native.actor wallet (a.env.layout.event o) = true ∧
    point.native.actor ≠ wallet.account

theorem debits (h : Evidence a e auth seen w v first last)
    (ok : (serve a e s request).2 = some q) (issued : h.channel.issued e p) :
    ∃ ticket, decision a e s request = some ticket ∧ q = PurposePrivacy.total a.data ticket ∧
      ∀ (i : Nat) (row : Checked) (j : Nat) (raw : Fact Bytes),
        p.checked[i]? = some row → row.call.effects[j]? = some raw →
        GrantWallet.debit raw = some (a.data.r.keys.wallet ticket.asset ticket.wallet) →
        Charged a auth p ticket i j row raw := by
  obtain ⟨r,ticket,ready,_,chosen,sep,_,_,owner,pass,_,_,amount,_⟩ :=
    ExportReader.authorized (EmissionReader.trust h) ok
  have wrote := h.channel.writer _ _ issued
  obtain rfl := EmissionSource.original wrote ready.accepted
  have hp := (EmissionReader.reviewed h ok issued).1
  refine ⟨ticket,chosen,amount,?_⟩
  intro i row j raw atRow atEffect debit
  have found : (inputs a (document p)).e.source[i]? = some row.call := by
    change (p.checked.map Checked.call)[i]? = _
    rw [List.getElem?_map,atRow,Option.map_some]
  obtain ⟨_,x,_,_,policy,left,o,right,u,b,f,is,host,instr,tx,start,finish,z,point,_,_,
    batch,_,_,link,_⟩ := GrantPayment.original pass found atEffect
  obtain ⟨native,hit,_,_,_,_,success,owns,linked⟩ := batch.joint
  change (capture p.deliveries).rows[i]? = some native at hit
  rw [EmissionInput.position] at hit
  obtain ⟨d,atDelivery,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨actual,atCall,_,_,paid⟩ := EmissionOperations.payment hp rfl ready.paths link
  have same := Option.some.inj (atRow.symm.trans atCall)
  subst actual
  obtain ⟨charged,asset⟩ := GrantOwner.fromRaw owner link debit
  obtain ⟨payer,key,signed,_,amount,exactGrant,other⟩ := GrantOwner.debit owner link charged asset
  obtain ⟨_,secret,hidden⟩ := GrantDebit.privateKey link
  exact ⟨d,policy,x,left,o,right,u,b,f,is,host,instr,tx,start,finish,z,point,atDelivery,
    success,owns,linked,link,paid,key,key.symm.trans secret,sep,signed,hidden,payer,
    amount,exactGrant,other⟩

theorem repaginated {p' : Projection} {limit : Nat} {reserve : EmissionWriter.Reserve}
    (same : EmissionIdentity.Same p p') (sig : String) :
    (emit p limit reserve).map (fun b => serve a ⟨b,sig⟩ s request) =
      (emit p' limit reserve).map (fun b => serve a ⟨b,sig⟩ s request) := by
  rw [EmissionWriter.repaginated same]

end EmissionWallet

open Lean in
run_elab do
  for name in #[
      `EmissionWallet.debits,
      `EmissionWallet.repaginated] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
