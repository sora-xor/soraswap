/- SPDX-License-Identifier: Apache-2.0 -/
import C10GrantOwner

/-! An owner-only view over the verified native record and D7 archive.
The server alone keeps the reservation state and all raw evidence.
Rejection at a later check never restores a consumed authorization. -/
namespace GrantServer
open SoraSwap
open GrantRecord (Env Tx)
open GrantReview (Verified review)
open GrantSeries (Tracked)
open StateRoot (Word Bytes)
open KeyedWorld (World)
open SignerTimeline (Population)
open PurposeContract (Data)
open PurposeReader (Ticket current Current)
open PurposeRelease (Server select describe journal)
open StatementAuthority (Attempt)
open StatementPermit (Grant advance)
open StatementCommit (commit restore)
open EventPrivacy (Amounts amounts)
open MultiSigner (events ledger)
open CredentialGuard (Secure allUsers)
open QuantityCoverage (Authority Authentic)

variable {n : Nat} {pop : Population}

def screen (env : Env n) (c : Data pop n) (jobs : List (Tx n)) (server : Server n)
    (answer : Option (Ticket n)) :=
  answer.filter fun x =>
    current server.directory c.r.keys c.d x && GrantOwner.check env c server x && review env c jobs

def output (c : Data pop n) (answer : Option (Ticket n)) :=
  answer.bind fun x => EventPrivacy.read c.d c.r x.asset x.wallet c.e.originals

def serve (env : Env n) (c : Data pop n) (jobs : List (Tx n)) (server : Server n)
    (used : List Word) (r : Attempt) :=
  let answer := select c server used r
  (advance used r answer,output c (screen env c jobs server answer))

def atomic (env : Env n) (c : Data pop n) (jobs : List (Tx n)) (server : Server n)
    (store : StatementCommit.Store) (r : Attempt) :=
  let result := commit (describe c server) server.book store r
  (result.1,output c (screen env c jobs server result.2))

variable {env : Env n} {c : Data pop n} {jobs : List (Tx n)} {server : Server n}
  {used : List Word} {r : Attempt} {q : Amounts}
  {w v : NativeProgram.Store} {auth : Authority} {first last : World} {actual : List Bytes}

theorem serialized (env : Env n) (c : Data pop n) (jobs : List (Tx n)) (server : Server n)
    (used : List Word) (r : Attempt) :
    atomic env c jobs server (restore used) r =
      (restore (serve env c jobs server used r).1,(serve env c jobs server used r).2) := by
  unfold atomic
  rw [StatementCommit.exact]
  rfl

theorem retained {s : StatementCommit.Store} :
    PurposeRevocation.Extends s (atomic env c jobs server s r).1 :=
  fun _ h => StatementCommit.retained h

theorem spent {s t : StatementCommit.Store} {p : Population} {m : Nat}
    {other : Env m} {d : Data p m} {more : List (Tx m)} {alt : Server m} {req : Attempt}
    {x : Ticket n} (won : (commit (describe c server) server.book s r).2 = some x)
    (later : PurposeRevocation.Extends (atomic env c jobs server s r).1 t)
    (same : req.request.nonce = r.request.nonce) : atomic other d more alt t req = (t,none) := by
  have taken : t req.request.nonce = true := by
    rw [same]
    apply later
    simp only [atomic,(StatementCommit.installed won).2.1]
    simp [StatementCommit.insert]
  unfold atomic
  rw [StatementCommit.blocked taken]
  rfl

theorem revoked {s t : StatementCommit.Store} {m : Nat} {keys : KeyedAssets.Registry m}
    {book : List (Ticket m)} {target : PurposeRevocation.Target} {x : Ticket m}
    (present : x ∈ book) (retired : PurposeRevocation.affected keys x target = true)
    (later : PurposeRevocation.Extends (PurposeRevocation.revoke keys book target s) t)
    (same : r.request.nonce = x.nonce) : atomic env c jobs server t r = (t,none) := by
  have taken : t r.request.nonce = true := later _ ((PurposeRevocation.exact _ _ _ _ _).mpr
    (.inr ⟨x,present,same.symm,retired⟩))
  unfold atomic
  rw [StatementCommit.blocked taken]
  rfl

theorem grant {x : Ticket n} :
    screen env c jobs server (select c server used r) = some x ↔
      Grant (describe c server) server.book used r x ∧
      Current server.directory c.r.keys c.d x ∧ GrantOwner.check env c server x = true ∧
      review env c jobs = true := by
  simp only [screen,Option.filter_eq_some_iff,select,StatementPermit.authorize_iff,
    Bool.and_eq_true,PurposeReader.current_iff,and_assoc]

theorem authorized (mapped : AssetTrace.Mapped bundle (MultiSigner.invocations c.xs))
    (backed : Ledger.Backed c.s) (native : Authentic auth c.e actual first last)
    (runs : Tracked env pop c.s w v c.xs jobs)
    (ok : (serve env c jobs server used r).2 = some q) :
    ∃ x, Grant (describe c server) server.book used r x ∧
      Current server.directory c.r.keys c.d x ∧ GrantOwner.Owner env c server x ∧
      Verified env c jobs w v auth first last actual ∧
      Secure allUsers (events c.xs) ∧ CredentialBinding.Bound c.derive (events c.xs) ∧
      q = amounts x.asset x.wallet (journal c) ∧
      (ledger c.s c.xs).balance x.asset x.wallet + q.debited =
        c.s.balance x.asset x.wallet + q.credited ∧
      ∀ row ∈ journal c, row.2.asset = x.asset →
        (KeyedAccounting.measured c.r.keys c.e.tables.final).balance x.asset x.wallet + q.debited =
          (KeyedAccounting.measured c.r.keys c.e.tables.initial).balance x.asset x.wallet + q.credited := by
  obtain ⟨x,selected,answer⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨signed,person,owner,reviewed⟩ := grant.mp selected
  have pass := GrantReview.checked _root_.checked mapped backed native runs reviewed
  have audit := pass.checked.accepted.original.quantities.events
  have exact : EventPrivacy.read c.d c.r x.asset x.wallet c.e.originals =
      some (amounts x.asset x.wallet (journal c)) := EventPrivacy.exact audit
  change EventPrivacy.read c.d c.r x.asset x.wallet c.e.originals = some q at answer
  cases Option.some.inj (answer.symm.trans exact)
  refine ⟨x,signed,person,GrantOwner.checked owner,pass,audit.credentials.1,audit.credentials.2,
    rfl,(audit.signed.accounts x.asset).wallets x.wallet,?_⟩
  intro row mem same
  have cash := (audit.conserved row mem).1.wallets x.wallet
  rw [same] at cash
  exact cash

end GrantServer

open Lean in
run_elab do
  for name in #[
      `GrantServer.serialized,
      `GrantServer.retained,
      `GrantServer.spent,
      `GrantServer.revoked,
      `GrantServer.grant,
      `GrantServer.authorized] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
