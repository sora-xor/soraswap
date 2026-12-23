/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeReader
import SoraSwap.PurposeRetention
import SoraSwap.QuantityPrivacy

/-! A private, serializable consume-before-read service. Only the optional
amounts leave the service. All identity, enrollment, time and channel
inputs come from the server. A valid grant is consumed even if the
directory or evidence check fails. -/
namespace SoraSwap.PurposeRelease
open StateRoot (Word Bytes)
open KeyedWorld (World)
open SignerTimeline (Population)
open PurposeReader (Ticket Current current claim image frame)
open PurposeContract (Data review Verified)
open StatementAuthority (Attempt)
open StatementPermit (authorize Grant advance)
open StatementCommit (Store commit restore)
open EventPrivacy (Amounts amounts)
open MultiSigner (ledger events)
open CredentialGuard (Secure allUsers)
open QuantityCoverage (Authority Authentic)
open EffectAudit (expected batches)
open SignerAudit (inputs)

variable {n : Nat} {pop : Population}

structure Server (n : Nat) where
  chain : Nat
  directory : PurposeReader.Directory
  book : List (Ticket n)

def describe (c : Data pop n) (server : Server n) :=
  claim server.chain c.e.cut c.r.keys

def select (c : Data pop n) (server : Server n) (used : List Word) (r : Attempt) :=
  authorize (describe c server) server.book used r

def output (c : Data pop n) (server : Server n) (answer : Option (Ticket n)) :=
  answer.bind fun x =>
    if current server.directory c.r.keys c.d x && review c then
      EventPrivacy.read c.d c.r x.asset x.wallet c.e.originals
    else none

def serve (c : Data pop n) (server : Server n) (used : List Word) (r : Attempt) :=
  let answer := select c server used r
  (advance used r answer,output c server answer)

def atomic (c : Data pop n) (server : Server n) (s : Store) (r : Attempt) :=
  let result := commit (describe c server) server.book s r
  (result.1,output c server result.2)

def journal (c : Data pop n) := expected c.allow (batches c.s (inputs c.xs))

variable {c : Data pop n} {server : Server n} {r : Attempt} {used : List Word}
  {x : Ticket n} {q : Amounts} {auth : Authority} {entries : List AssetAccess.Entry}
  {u v : World} {actual : List Bytes}

theorem bound {other : Data pop n} {alt : Server n} {y : Ticket n}
    (safe : ¬ StateRoot.Conflict [frame (image c.e.cut c.r.keys x)]
      [frame (image other.e.cut other.r.keys y)])
    (eq : StatementMessage.encode (describe c server x) =
      StatementMessage.encode (describe other alt y)) :
    x = y ∧ server.chain = alt.chain ∧ c.e.cut.pin.network = other.e.cut.pin.network ∧
      c.e.cut.parent = other.e.cut.parent ∧ image c.e.cut c.r.keys x =
        image other.e.cut other.r.keys y := by
  obtain ⟨chain,network,opening,asset,reader,snapshot⟩ := PurposeReader.bound safe eq
  have fields := StatementMessage.encode_inj eq
  have wallet : x.wallet = y.wallet := Fin.ext (congrArg PurposeReader.Snapshot.slot snapshot)
  have audience : x.audience = y.audience := congrArg StatementMessage.Claim.audience fields
  have channel : x.channel = y.channel := congrArg StatementMessage.Claim.channel fields
  have nonce : x.nonce = y.nonce := congrArg StatementMessage.Claim.nonce fields
  have issued : x.issued = y.issued := congrArg StatementMessage.Claim.issued fields
  have expires : x.expires = y.expires := congrArg StatementMessage.Claim.expires fields
  refine ⟨?_,chain,network,opening,snapshot⟩
  cases x; cases y
  simp_all only

theorem serialized (c : Data pop n) (server : Server n) (used : List Word) (r : Attempt) :
    atomic c server (restore used) r =
      (restore (serve c server used r).1,(serve c server used r).2) := by
  unfold atomic
  rw [StatementCommit.exact]
  rfl

theorem usedOnce {m : Nat} {p : Population} (other : Data p m) (alt : Server m)
    (again : Attempt) (same : again.request.nonce = r.request.nonce)
    (granted : Grant (describe c server) server.book used r x) :
    let spent := (serve c server used r).1
    spent = r.request.nonce :: used ∧ serve other alt spent again = (spent,none) := by
  have hit : select c server used r = some x := StatementPermit.authorize_iff.mpr granted
  have blocked : select other alt (r.request.nonce :: used) again = none :=
    StatementPermit.blocked (by simp [same])
  simp only [serve,hit,advance,Option.isSome_some,ite_true,blocked]
  exact ⟨trivial,rfl⟩

theorem refused
    (no : ∀ x, Grant (describe c server) server.book used r x →
      Current server.directory c.r.keys c.d x → review c = false) :
    (serve c server used r).2 = none := by
  simp only [serve,output]
  cases h : select c server used r with
  | none => rfl
  | some x =>
    simp only [Option.bind_some]
    split
    · rename_i yes
      obtain ⟨enrolled,ok⟩ := Bool.and_eq_true_iff.mp yes
      have bad := no x (StatementPermit.authorize_iff.mp h) (PurposeReader.current_iff.mp enrolled)
      simp [bad] at ok
    · rfl

theorem permitted (ok : (serve c server used r).2 = some q) :
    ∃ x, Grant (describe c server) server.book used r x ∧
      Current server.directory c.r.keys c.d x ∧ review c = true ∧
      EventPrivacy.read c.d c.r x.asset x.wallet c.e.originals = some q := by
  obtain ⟨ticket,grant,read⟩ := Option.bind_eq_some_iff.mp ok
  split at read <;> try contradiction
  rename_i yes
  obtain ⟨enrolled,checked⟩ := Bool.and_eq_true_iff.mp yes
  exact ⟨ticket,StatementPermit.authorize_iff.mp grant,PurposeReader.current_iff.mp enrolled,
    checked,read⟩

theorem authorized (approved : AssetAccess.approved entries)
    (mapped : AssetTrace.Mapped entries (MultiSigner.invocations c.xs))
    (backed : Ledger.Backed c.s) (native : Authentic auth c.e actual u v)
    (ok : (serve c server used r).2 = some q) :
    ∃ x, Grant (describe c server) server.book used r x ∧
      Current server.directory c.r.keys c.d x ∧ Verified c auth entries u v actual ∧
      Secure allUsers (events c.xs) ∧ CredentialBinding.Bound c.derive (events c.xs) ∧
      q = amounts x.asset x.wallet (journal c) ∧
      (ledger c.s c.xs).balance x.asset x.wallet + q.debited =
        c.s.balance x.asset x.wallet + q.credited ∧
      ∀ row ∈ journal c, row.2.asset = x.asset →
        (KeyedAccounting.measured c.r.keys c.e.tables.final).balance x.asset x.wallet + q.debited =
          (KeyedAccounting.measured c.r.keys c.e.tables.initial).balance x.asset x.wallet + q.credited := by
  obtain ⟨ticket,grant,enrolled,checked,read⟩ := permitted ok
  have pass := PurposeContract.checked approved mapped backed native checked
  have audit := pass.original.quantities.events
  rw [EventPrivacy.exact audit] at read
  cases read
  refine ⟨ticket,grant,enrolled,pass,audit.credentials.1,audit.credentials.2,rfl,
    (audit.signed.accounts ticket.asset).wallets ticket.wallet,?_⟩
  intro row mem same
  have balance := (audit.conserved row mem).1.wallets ticket.wallet
  rw [same] at balance
  exact balance

end SoraSwap.PurposeRelease
