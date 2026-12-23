/- SPDX-License-Identifier: Apache-2.0 -/
import C10LifeRegistration
import C10GrantPrivacy
import SoraSwap.LifeWallet

/-! Every credit and debit of a disclosed wallet has the same live
incarnation. The authorization for the read also works for an idle
wallet only if the registered global definition actually exists. -/
namespace LifeReader
open SoraSwap
open GrantRecord (Env Tx)
open GrantReview (Verified)
open GrantSeries (Tracked)
open GrantServer (atomic)
open StateRoot (Bytes)
open KeyedWorld (World)
open SignerTimeline (Population)
open PurposeContract (Data)
open PurposeReader (Ticket)
open PurposeRelease (Server)
open StatementAuthority (Attempt)
open EventPrivacy (Amounts)
open QuantityCoverage (Authority Authentic)
open QuantitySource (Entry)
open QuantityFact (Fact)
open LifeCoverage (rows)
open LifeOnce (births)
open LifeRegistration (Explained)
open LifeWallet (legs)

variable {n : Nat} {pop : Population}

def Registered (env : Env n) (c : Data pop n) (jobs : List (Tx n)) (auth : Authority)
    (key tok : Bytes) :=
  c.e.tokens.final.image key = some tok ∧ LifeCodec.uuid key = true ∧ LifeCodec.token tok = true ∧
  ((c.e.tokens.initial.image key = some tok ∧ births key (rows c env.clock) = []) ∨
    (c.e.tokens.initial.image key = none ∧
      ∃ a t, births key (rows c env.clock) = [(a,t)] ∧ Explained env c jobs auth key tok a t))

variable {env : Env n} {c : Data pop n} {jobs : List (Tx n)} {server : Server n}
  {ticket : Ticket n} {s : StatementCommit.Store} {r : Attempt} {q : Amounts}
  {w v : NativeProgram.Store} {auth : Authority} {first last : World} {actual : List Bytes}
  {i j : Nat} {y : Entry} {raw : Fact Bytes} {tok : Bytes}

theorem provenance (pass : Verified env c jobs w v auth first last actual)
    (owner : GrantOwner.Owner env c server ticket) :
    ∃ token, Registered env c jobs auth (c.r.keys.definition ticket.asset) token := by
  obtain ⟨row,found,_⟩ := owner.definition.final
  obtain ⟨token,closing,uuid,valid⟩ :=
    (LifeCodec.linked pass.lifecycle.closing _).mp ⟨row,found⟩
  refine ⟨token,closing,uuid,valid,?_⟩
  cases old : c.e.tokens.initial.image (c.r.keys.definition ticket.asset) with
  | none => exact .inr ⟨rfl,LifeRegistration.newToken pass old closing⟩
  | some t =>
    obtain ⟨last,none,_⟩ := LifeCoverage.retained pass.lifecycle old
    exact .inl ⟨last.symm.trans closing,none⟩

theorem entry (pass : Verified env c jobs w v auth first last actual)
    (owner : GrantOwner.Owner env c server ticket)
    (current : Registered env c jobs auth (c.r.keys.definition ticket.asset) tok)
    (atCall : c.e.source[i]? = some y) (atEffect : y.effects[j]? = some raw)
    (affected : c.r.keys.wallet ticket.asset ticket.wallet ∈ legs raw) :
    raw.definition = c.r.keys.definition ticket.asset ∧ raw.incarnation = tok ∧
      ∃ host, LifeHistory.Live c env.clock i host y raw := by
  obtain ⟨_,x,_,_,policy,left,o,right,a,b,f,is,h,instr,tx,s,t,z,point,_,_,_,_,_,link,_⟩ :=
    GrantPayment.original pass atCall atEffect
  have effect := link.payment.effect.original
  obtain ⟨k,hit,same⟩ := (LifeWallet.affected effect _).mp affected
  obtain ⟨_,registered⟩ := link.keys k hit
  change c.r.keys.wallet o.asset k = c.r.keys.wallet ticket.asset ticket.wallet at same
  have found := registered.slot
  rw [same,owner.wallet.slot] at found
  obtain ⟨asset,_⟩ := Prod.mk.inj (Option.some.inj found)
  have key := (LifeHistory.fields (c := c) effect).2
  rw [← asset] at key
  have final := link.live.final
  rw [key,current.1] at final
  exact ⟨key,Option.some.inj final.symm,left.length,link.live⟩

theorem statement (mapped : AssetTrace.Mapped bundle (MultiSigner.invocations c.xs))
    (backed : Ledger.Backed c.s) (native : Authentic auth c.e actual first last)
    (runs : Tracked env pop c.s w v c.xs jobs)
    (ok : (atomic env c jobs server s r).2 = some q) :
    ∃ ticket tok, GrantPrivacy.decision env c jobs server [] r = some ticket ∧
      GrantOwner.Owner env c server ticket ∧ q = PurposePrivacy.total c ticket ∧
      Registered env c jobs auth (c.r.keys.definition ticket.asset) tok ∧
      ∀ (i : Nat) (y : Entry) (j : Nat) (raw : Fact Bytes), c.e.source[i]? = some y → y.effects[j]? = some raw →
        c.r.keys.wallet ticket.asset ticket.wallet ∈ legs raw →
        raw.definition = c.r.keys.definition ticket.asset ∧ raw.incarnation = tok ∧
        ∃ host, LifeHistory.Live c env.clock i host y raw := by
  obtain ⟨ticket,decision,owner,_,_,totals,_⟩ := GrantPrivacy.released mapped backed native runs ok
  have pass := GrantReview.checked _root_.checked mapped backed native runs
    (GrantServer.grant.mp decision).2.2.2
  obtain ⟨tok,current⟩ := provenance pass owner
  exact ⟨ticket,tok,decision,owner,totals,current,fun _ _ _ _ => entry pass owner current⟩

theorem hiddenClock {other : LifeClock.Capture}
    (agree : LifeCoverage.review c env.clock = LifeCoverage.review c other) :
    atomic env c jobs server s r = atomic {env with clock := other} c jobs server s r := by
  simp only [atomic,GrantServer.screen,GrantReview.review,agree]
  rfl

end LifeReader

open Lean in
run_elab do
  for name in #[
      `LifeReader.provenance,
      `LifeReader.entry,
      `LifeReader.statement,
      `LifeReader.hiddenClock] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
