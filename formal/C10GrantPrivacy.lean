/- SPDX-License-Identifier: Apache-2.0 -/
import C10GrantServer

/-! Return-value privacy and exact debit origin for every released
owner statement. Only the decision and the two totals are observable.
Transactions and query authorization have separate signatures. -/
namespace GrantPrivacy
open SoraSwap
open GrantRecord (Env Tx)
open GrantReview (Verified review)
open GrantSeries (Tracked)
open GrantServer (serve screen)
open StateRoot (Word Bytes)
open KeyedWorld (World)
open SignerTimeline (Population)
open PurposeContract (Data)
open PurposeReader (Ticket)
open PurposeRelease (Server select)
open PurposePrivacy (total history)
open StatementAuthority (Attempt)
open EventPrivacy (Amounts)
open MultiSigner (events Step)
open CredentialGuard (Secure allUsers)
open QuantityCoverage (Authority Authentic)

variable {n m : Nat} {pop p : Population}

def decision (env : Env n) (c : Data pop n) (jobs : List (Tx n)) (server : Server n)
    (used : List Word) (r : Attempt) := screen env c jobs server (select c server used r)

variable {env : Env n} {c : Data pop n} {jobs : List (Tx n)} {server : Server n}
  {used : List Word} {r : Attempt} {q : Amounts}
  {w v : NativeProgram.Store} {auth : Authority} {first last : World} {actual : List Bytes}

theorem observe (ok : review env c jobs = true → Verified env c jobs w v auth first last actual) :
    (serve env c jobs server used r).2 = (decision env c jobs server used r).map (total c) := by
  change GrantServer.output c (decision env c jobs server used r) = _
  cases hit : decision env c jobs server used r with
  | none => rfl
  | some x =>
    have pass := ok (GrantServer.grant.mp hit).2.2.2
    exact EventPrivacy.exact pass.checked.accepted.original.quantities.events

theorem privateView {other : Env m} {d : Data p m} {more : List (Tx m)}
    {alt : Server m} {spent : List Word} {req : Attempt}
    {a : Authority} {u z : NativeProgram.Store} {s t : World} {raw : List Bytes}
    (left : review env c jobs = true → Verified env c jobs w v auth first last actual)
    (right : review other d more = true → Verified other d more u z a s t raw)
    (same : (decision env c jobs server used r).isSome = (decision other d more alt spent req).isSome)
    (visible : ∀ x y, decision env c jobs server used r = some x →
      decision other d more alt spent req = some y → total c x = total d y) :
    (serve env c jobs server used r).2 = (serve other d more alt spent req).2 := by
  rw [observe left,observe right]
  cases h : decision env c jobs server used r <;> cases k : decision other d more alt spent req <;>
    rw [h,k] at same <;> try contradiction
  · rfl
  · exact congrArg some (visible _ _ h k)

theorem independent {d : CredentialBinding.Derive} {ys : List (Step p n)}
    (hashes : pop.sha = p.sha) (fields : pop.fields = p.fields)
    (publicKeys : pop.verification = p.verification)
    (observed : SignerAudit.inputs c.xs = SignerAudit.inputs ys)
    (secure : Secure allUsers (events c.xs) ↔ Secure allUsers (events ys))
    (pairs : CredentialBinding.Bound c.derive (events c.xs) ↔ CredentialBinding.Bound d (events ys)) :
    serve env c jobs server used r = serve env (history c d ys) jobs server used r := by
  simp only [serve,select,PurposeRelease.describe,screen,GrantServer.output,GrantOwner.check,
    GrantOwner.signers,review,GrantLayout.audit,GrantLayout.inventory,history,GrantBook.review,GrantBook.bind,
    LifeCoverage.review,LifeCoverage.context,LifeCoverage.rows,LifeCoverage.grid,
    GrantBook.matchesTable,PurposeContract.review,PurposeCoverage.review,QuantityCoverage.review,
    EventPrivacy.independent hashes fields observed secure pairs,observed,publicKeys]
  rfl

theorem everyDebit (mapped : AssetTrace.Mapped bundle (MultiSigner.invocations c.xs))
    (backed : Ledger.Backed c.s) (native : Authentic auth c.e actual first last)
    (runs : Tracked env pop c.s w v c.xs jobs)
    (ok : (serve env c jobs server used r).2 = some q) :
    ∃ ticket, decision env c jobs server used r = some ticket ∧
      q = total c ticket ∧
      ∀ i y j raw, c.e.source[i]? = some y → y.effects[j]? = some raw →
        GrantWallet.debit raw = some (c.r.keys.wallet ticket.asset ticket.wallet) →
        ∃ policy x left o right a b f is h instr tx s t z point,
          GrantPayment.Link env c jobs actual policy y i j x left o right a b raw f is h instr
            tx s t z point ∧
          pop.verification z.approval.ticket.key = ticket.reader.key ∧
          x.tag = some (z.approval.ticket.key,z.request) ∧
          NativeWallet.paid (env.layout.key ticket.asset ticket.wallet) (env.layout.event o) = f.amount ∧
          NativeC10Delegation.Exact point.before point.native.actor
            (env.layout.key ticket.asset ticket.wallet) (env.layout.event o) = true ∧
          point.native.actor ≠ (env.layout.key ticket.asset ticket.wallet).account := by
  obtain ⟨ticket,grant,person,owner,pass,_,_,amount,_⟩ :=
    GrantServer.authorized mapped backed native runs ok
  obtain ⟨chosen,hit,_⟩ := Option.bind_eq_some_iff.mp ok
  have found := (GrantServer.grant.mp hit).1
  have same := Option.some.inj ((StatementPermit.authorize_iff.mpr grant).symm.trans
    (StatementPermit.authorize_iff.mpr found))
  subst chosen
  refine ⟨ticket,hit,amount,?_⟩
  intro i y j raw atCall atEffect debit
  obtain ⟨_,x,_,_,policy,left,o,right,a,b,f,is,h,instr,tx,s,t,z,point,_,_,_,_,_,link,_⟩ :=
    GrantPayment.original pass atCall atEffect
  obtain ⟨charge,asset⟩ := GrantOwner.fromRaw owner link debit
  obtain ⟨_,key,signed,_,paid,permission,other⟩ := GrantOwner.debit owner link charge asset
  exact ⟨policy,x,left,o,right,a,b,f,is,h,instr,tx,s,t,z,point,link,key,signed,paid,permission,other⟩

open GrantServer (atomic)
open StatementCommit (Store commit restore insert)
open PurposeRelease (describe)

variable {s t : Store}

/-- Arbitrary reservation state. Only the requested bit can affect the reply. -/
theorem response (s : Store) (r : Attempt) :
    (atomic env c jobs server s r).2 =
      if s r.request.nonce then none else (serve env c jobs server [] r).2 := by
  cases paid : s r.request.nonce with
  | true =>
    simp only [atomic,StatementCommit.blocked paid]
    rfl
  | false =>
    have free : restore [] r.request.nonce = false := by simp [restore]
    have same : (commit (describe c server) server.book s r).2 =
        (commit (describe c server) server.book (restore []) r).2 := by
      simp only [commit,paid,free,Bool.false_eq_true,ite_false]
      cases StatementCommit.prepare (describe c server) server.book r.request with
      | none => rfl
      | some x => cases h : StatementAuthority.matchesContext (describe c server x) r <;> simp [h]
    have result := congrArg Prod.snd (GrantServer.serialized env c jobs server [] r)
    simp only [atomic] at result ⊢
    rw [same]
    exact result

theorem winner (ok : (atomic env c jobs server s r).2 = some q) :
    s r.request.nonce = false ∧
    (atomic env c jobs server s r).1 = insert s r.request.nonce ∧
    (serve env c jobs server [] r).2 = some q := by
  cases res : (commit (describe c server) server.book s r).2 with
  | none => simp [atomic,res,screen,GrantServer.output] at ok
  | some x =>
    have win := StatementCommit.installed res
    rw [response,win.1] at ok
    exact ⟨win.1,win.2.1,ok⟩

theorem once {other : Env m} {d : Data p m} {more : List (Tx m)} {alt : Server m} {req : Attempt}
    (ok : (atomic env c jobs server s r).2 = some q)
    (later : PurposeRevocation.Extends (atomic env c jobs server s r).1 t)
    (same : req.request.nonce = r.request.nonce) : atomic other d more alt t req = (t,none) := by
  have spent : t req.request.nonce = true := later _ (by rw [(winner ok).2.1,same]; simp [StatementCommit.insert])
  unfold atomic
  rw [StatementCommit.blocked spent]
  rfl

theorem released (mapped : AssetTrace.Mapped bundle (MultiSigner.invocations c.xs))
    (backed : Ledger.Backed c.s) (native : Authentic auth c.e actual first last)
    (runs : Tracked env pop c.s w v c.xs jobs)
    (ok : (atomic env c jobs server s r).2 = some q) :
    ∃ ticket, decision env c jobs server [] r = some ticket ∧
      GrantOwner.Owner env c server ticket ∧
      Secure allUsers (events c.xs) ∧ CredentialBinding.Bound c.derive (events c.xs) ∧
      q = total c ticket ∧
      ∀ i y j raw, c.e.source[i]? = some y → y.effects[j]? = some raw →
        GrantWallet.debit raw = some (c.r.keys.wallet ticket.asset ticket.wallet) →
        ∃ policy x left o right a b f is h instr tx s t z point,
          GrantPayment.Link env c jobs actual policy y i j x left o right a b raw f is h instr
            tx s t z point ∧
          pop.verification z.approval.ticket.key = ticket.reader.key ∧
          x.tag = some (z.approval.ticket.key,z.request) ∧
          NativeWallet.paid (env.layout.key ticket.asset ticket.wallet) (env.layout.event o) = f.amount ∧
          NativeC10Delegation.Exact point.before point.native.actor
            (env.layout.key ticket.asset ticket.wallet) (env.layout.event o) = true ∧
          point.native.actor ≠ (env.layout.key ticket.asset ticket.wallet).account := by
  have reply := (winner ok).2.2
  obtain ⟨x,signed,_,owner,_,secure,bound,_⟩ := GrantServer.authorized mapped backed native runs reply
  obtain ⟨y,chosen,details⟩ := everyDebit mapped backed native runs reply
  have granted := (GrantServer.grant.mp chosen).1
  have agree := Option.some.inj ((StatementPermit.authorize_iff.mpr signed).symm.trans
    (StatementPermit.authorize_iff.mpr granted))
  subst y
  exact ⟨x,chosen,owner,secure,bound,details⟩

end GrantPrivacy

open Lean in
run_elab do
  for name in #[
      `GrantPrivacy.observe,
      `GrantPrivacy.privateView,
      `GrantPrivacy.independent,
      `GrantPrivacy.everyDebit,
      `GrantPrivacy.response,
      `GrantPrivacy.winner,
      `GrantPrivacy.once,
      `GrantPrivacy.released] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
