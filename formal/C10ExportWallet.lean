/- SPDX-License-Identifier: Apache-2.0 -/
import C10ExportReader

/-! Every leg of a released wallet statement belongs to one live
incarnation. Each charge uses the reader's key and the exact exported
grant path. A valid wallet challenge is spent before later screening. -/
namespace ExportWallet
open SoraSwap
open ExportGate (Envelope)
open ExportProof (Observation)
open ExportReader (Trust decision)
open ExportServer (Service context inputs Ready serve)
open SignerTimeline (Population)
open KeyedWorld (World)
open QuantityCoverage (Authority)
open QuantitySource (Entry)
open QuantityFact (Fact)
open StateRoot (Bytes)
open PurposeReader (Ticket)
open StatementCommit (Store commit)
open StatementAuthority (Attempt)
open EventPrivacy (Amounts)
open LifeWallet (legs)

variable {pop : Population} {n : Nat} {a : Service pop n} {e : Envelope}
  {s t : Store} {request : Attempt} {q : Amounts} {auth : Authority} {seen : Observation}
  {w v : NativeProgram.Store} {first last : World}

theorem statement (trust : Trust a e auth seen w v first last)
    (ok : (serve a e s request).2 = some q) :
    ∃ r ticket tok, Ready a e r ∧ decision a e s request = some ticket ∧
      ticket.reader.key ≠ a.policy.key ∧ q = PurposePrivacy.total a.data ticket ∧
      LifeReader.Registered (context a r) (inputs a r) a.jobs auth
        (a.data.r.keys.definition ticket.asset) tok ∧
      ∀ (i : Nat) (y : Entry) (j : Nat) (raw : Fact Bytes),
        r.entries[i]? = some y → y.effects[j]? = some raw →
        a.data.r.keys.wallet ticket.asset ticket.wallet ∈ legs raw →
        raw.definition = a.data.r.keys.definition ticket.asset ∧ raw.incarnation = tok ∧
        ∃ host, LifeHistory.Live (inputs a r) r.clock i host y raw := by
  obtain ⟨r,ticket,h,_,chosen,sep,_,_,owner,pass,_,_,amount,_⟩ :=
    ExportReader.authorized trust ok
  obtain ⟨tok,current⟩ := LifeReader.provenance pass owner
  exact ⟨r,ticket,tok,h,chosen,sep,amount,current,fun _ _ _ _ => LifeReader.entry pass owner current⟩

theorem debits (trust : Trust a e auth seen w v first last)
    (ok : (serve a e s request).2 = some q) :
    ∃ r ticket, Ready a e r ∧ decision a e s request = some ticket ∧
      q = PurposePrivacy.total a.data ticket ∧
      ∀ (i : Nat) (y : Entry) (j : Nat) (raw : Fact Bytes),
        r.entries[i]? = some y → y.effects[j]? = some raw →
        GrantWallet.debit raw = some (a.data.r.keys.wallet ticket.asset ticket.wallet) →
        ∃ policy x left o right u b f is h instr tx start finish z point,
          GrantPayment.Link (context a r) (inputs a r) a.jobs r.events policy y i j x
            left o right u b raw f is h instr tx start finish z point ∧
          ExportWriter.Payment (context a r) (inputs a r) r.paths i left u o raw instr point ∧
          pop.verification z.approval.ticket.key = ticket.reader.key ∧
          pop.verification z.approval.ticket.key ≠ a.policy.key ∧
          x.tag = some (z.approval.ticket.key,z.request) ∧
          let wallet := a.env.layout.key ticket.asset ticket.wallet
          wallet.account = tx.invocation.caller ∧
          NativeWallet.paid wallet (a.env.layout.event o) = f.amount ∧
          NativeC10Delegation.Exact point.before point.native.actor wallet (a.env.layout.event o) = true ∧
          point.native.actor ≠ wallet.account := by
  obtain ⟨r,ticket,ready,_,chosen,sep,_,_,owner,pass,_,_,amount,_⟩ :=
    ExportReader.authorized trust ok
  refine ⟨r,ticket,ready,chosen,amount,?_⟩
  intro i y j raw atCall atEffect charge
  obtain ⟨_,x,_,_,policy,left,o,right,u,b,f,is,h,instr,tx,start,finish,z,point,_,_,_,_,_,link,_⟩ :=
    GrantPayment.original pass atCall atEffect
  obtain ⟨charged,asset⟩ := GrantOwner.fromRaw owner link charge
  obtain ⟨payer,key,signed,_,amount,exactGrant,other⟩ := GrantOwner.debit owner link charged asset
  exact ⟨policy,x,left,o,right,u,b,f,is,h,instr,tx,start,finish,z,point,link,
    ExportWriter.payment ready.paths link,key,key.symm ▸ sep,signed,payer,amount,exactGrant,other⟩

theorem consumed {r : ExportRecord.Record} {ticket : Ticket n} (h : Ready a e r)
    (won : (commit (PurposeRelease.describe (inputs a r) a.server) a.server.book s request).2 =
      some ticket) : (serve a e s request).1 = StatementCommit.insert s request.request.nonce := by
  rw [ExportServer.result h]
  exact (StatementCommit.installed won).2.1

theorem revoked {m : Nat} {keys : KeyedAssets.Registry m}
    {book : List (Ticket m)} {target : PurposeRevocation.Target} {x : Ticket m}
    (present : x ∈ book) (retired : PurposeRevocation.affected keys x target = true)
    (later : PurposeRevocation.Extends (PurposeRevocation.revoke keys book target s) t)
    (same : request.request.nonce = x.nonce) : serve a e t request = (t,none) := by
  apply ExportServer.blocked
  exact later _ ((PurposeRevocation.exact _ _ _ _ _).mpr (.inr ⟨x,present,same.symm,retired⟩))

end ExportWallet

open Lean in
run_elab do
  for name in #[
      `ExportWallet.statement,
      `ExportWallet.debits,
      `ExportWallet.consumed,
      `ExportWallet.revoked] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
