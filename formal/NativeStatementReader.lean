/- SPDX-License-Identifier: Apache-2.0 -/
import NativeStatementDebit
import NativeControlAudit
import SoraSwap.StatementAdaptive

/-!
An authenticated local projection of the image, state and payment audit.
Only the optional amount rows are replies. The challenge registry, nonce
state and the private input to the audit remain on the verifier side.
-/
namespace SoraSwap.NativeStatementReader
open EdPublic (derive)
open PrivateHistory (Observation)
open NativeSeries (Settings Runs)
open NativePortfolio (Plan)
open NativeProgram (Store)
open NativeCompact (Record)
open NativePrivateHistory (Linked)
open NativePrivateRelease (Inspection)
open SignerTimeline (Population)
open AssetAccess (Entry)
open AssetPath (Rule)
open ImageImports (Port)
open ComparedImages (Image Report)
open NativeControl (Input prepare)
open NativeImageState (blocks)
open FundingPlan (Flow)
open StateHistory (Anchor)
open StateRoot (Word)
open NativeStatementTicket (Base Ticket describe spent Approved)
open StatementAuthority (Attempt Authorized)
open StatementOutput (Reply output)
open StatementAdaptive (Client Server)

structure Review (p : Population) (n : Nat) where
  audience : Word
  snapshot : Word
  capture : ImageData.Capture
  store : WriterArtifact.Snapshot
  settings : Settings n
  plans : List (Plan n)
  initial : Ledger.State n
  opening : Store
  inputs : List (Input p n)
  observations : List (Observation p)
  inspection : Inspection
  profile : IdSyntax.Profile
  anchor : Anchor
  proofs : List StatePoint.Proof

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {v : Review p n} {z : Store} {db : StatePoint.Store}
  {plan : ImageCatalog.Plan} {files : List Image} {reports : List Report} {ports : List Port}
  {book : List Ticket} {used : List Word} {l tail rs : List Attempt} {r : Attempt} {ys : List Flow}

def Review.base (v : Review p n) : Base :=
  ⟨v.capture.network,v.settings.chain,v.anchor.root,v.audience,v.snapshot⟩

def Review.series (v : Review p n) :=
  blocks (ImageData.snapshot v.capture) ⟨v.profile,v.settings.chain⟩ v.proofs
    (prepare v.initial v.inputs)

structure Ready (v : Review p n) (z : Store) (db : StatePoint.Store) : Prop where
  linked : Linked derive (v.inputs.map Input.original) v.observations
  enrolled : InlineEnrollment.Provided derive v.inspection.credentials v.observations
  codec : ∀ k, p.fields k = BodyCodec.decode
  balances : NativeScale.Matches v.settings.layout v.initial v.opening.numeric.ledger
  safe : LedgerScale.Safe v.settings.layout.scale v.initial
  runs : Runs v.settings v.initial v.opening (v.inputs.map Input.original) z
  committed : v.anchor.root = StatePoint.commitment db
  fits : StatePoint.size db < 2^64
  consistent : ¬ StateJournal.ConflictAt db v.proofs

def read (plan : ImageCatalog.Plan) (files : List Image) (entries : List Entry) (table : List Rule)
    (fs : List AssetBinding.Function) (v : Review p n) (t : Ticket) :=
  NativeControlAudit.wallet plan files entries table fs v.capture v.store v.settings v.plans
    v.initial v.opening v.inputs v.observations v.inspection v.profile v.anchor v.proofs t.target

def replies (plan : ImageCatalog.Plan) (files : List Image) (entries : List Entry) (table : List Rule)
    (fs : List AssetBinding.Function) (v : Review p n) (book : List Ticket)
    (used : List Word) (rs : List Attempt) :=
  output (describe v.base) (read plan files entries table fs v) book used rs

theorem refusal (split : rs = l ++ r :: tail)
    (noneValid : ∀ t ∈ book, ¬ Authorized (describe v.base t) r) :
    (replies plan files entries table fs v book used rs)[l.length]? = some none :=
  StatementOutput.rejected split noneValid

open NativeWalletDisclosure (allowed visible)
open NativeWalletSelection (select)
open StatementPermit (authorize authorize_iff)

def records (plan : ImageCatalog.Plan) (files : List Image) (entries : List Entry)
    (table : List Rule) (fs : List AssetBinding.Function) (v : Review p n) :=
  NativeControlAudit.audit plan files entries table fs v.capture v.store v.settings v.plans
    v.initial v.opening v.inputs v.observations v.inspection v.profile v.anchor v.proofs

/-- Selection and disclosure checks hold even on arbitrary audit inputs.
    Interpreting those inputs as the actual execution additionally needs Ready. -/
theorem released (split : rs = l ++ r :: tail) :
    (replies plan files entries table fs v book used rs)[l.length]? = some (some ys) ↔
    ∃ t b os, Approved v.base book used l r t ∧ t ∈ book ∧ t.nonce ∈ spent v.base book used rs ∧
      select v.settings v.plans t.target = some b ∧
      b ∈ v.plans ∧ NativePortfolio.key v.settings b = t.target.balance ∧
      b.wallet.key = t.target.publicKey ∧ v.settings.protect t.target.balance.account = true ∧
      t.target.balance.account = NativeOwnerRules.owner v.settings.encoding t.target.publicKey ∧
      (∀ c ∈ v.plans, NativePortfolio.key v.settings c = t.target.balance → c = b) ∧
      records plan files entries table fs v = some os ∧
      NativeWalletMovements.project t.target.balance (NativePortfolioProof.events os) = ys := by
  rw [replies,StatementOutput.release_iff split]
  constructor
  · rintro ⟨t,grant,shown⟩
    obtain ⟨b,os,pick,ok,rows⟩ := NativeWalletSelection.present.mp shown
    obtain ⟨mem,key,pk,safe,owner,only⟩ := NativeWalletSelection.selected pick
    exact ⟨t,b,os,grant,grant.member,NativeStatementTicket.consumed split grant,
      pick,mem,key,pk,safe,owner,only,ok,rows⟩
  rintro ⟨t,b,os,grant,_,_,pick,_,_,_,_,_,_,ok,rows⟩
  exact ⟨t,grant,NativeWalletSelection.present.mpr ⟨b,os,pick,ok,rows⟩⟩

/-- A grant consumes the nonce even if the subsequent audit fails. The
    next review may have a different signer population and ledger size. -/
theorem afterGrant {m : Nat} {p' : Population} {other : List Ticket} {next : Review p' m}
    {q : Attempt} {t : Ticket} {before after : List Attempt} (split : rs = l ++ r :: tail)
    (ok : Approved v.base book used l r t) (same : q.request.nonce = r.request.nonce) :
    (replies plan files entries table fs next other (spent v.base book used rs)
      (before ++ q :: after))[before.length]? = some none := by
  have first := (StatementPermit.granted split).mpr ok
  rw [replies,output,List.getElem?_map,spent,StatementPermit.replay split first same]; rfl

theorem restart {m : Nat} {p' : Population} {other : List Ticket} {next : Review p' m} {q : Attempt}
    {before after : List Attempt} (split : rs = l ++ r :: tail)
    (ok : (replies plan files entries table fs v book used rs)[l.length]? = some (some ys))
    (same : q.request.nonce = r.request.nonce) :
    (replies plan files entries table fs next other (spent v.base book used rs)
      (before ++ q :: after))[before.length]? = some none := by
  obtain ⟨t,grant,_⟩ := (StatementOutput.release_iff split).mp ok
  exact afterGrant split grant same

theorem observer {m : Nat} {q : Population} {another : Review q m} {other : List Ticket}
    {client : Client} {server : Server} {fuel : Nat}
    (same : book.map (describe v.base) = other.map (describe another.base)) :
    let one := read plan files entries table fs v
    let two := read plan files entries table fs another
    let first := StatementAdaptive.play (describe v.base) one book used client server fuel
    let second := StatementAdaptive.play (describe another.base) two other used client server fuel
    first = second ↔ StatementOutput.Agreement (describe v.base) (describe another.base)
      one two book other used first.attempts :=
  StatementAdaptive.observable same

/-- Identical public challenges suffice to synchronize grants across
    reviews, even when the private inputs and the ledger types differ. -/
theorem approvedAcross {other : List Ticket} {base : Base} {t : Ticket}
    (same : book.map (describe v.base) = other.map (describe base))
    (grant : Approved v.base book used l r t) :
    Approved base other used l r t := by
  have left := authorize_iff.mpr grant
  have eq := StatementOutput.sameGate same (spent v.base book used l) r
  have equal : spent v.base book used l = spent base other used l :=
    StatementOutput.publicSpent same used l
  rw [left,equal] at eq
  cases right : authorize (describe base) other (spent base other used l) r with
  | none => rw [right] at eq; contradiction
  | some u =>
    rw [right] at eq
    have hit := (NativeStatementTicket.same (Option.some.inj eq)).2
    subst u
    exact authorize_iff.mp right

/-- The exact observation at each grant is the allowed bit and, when
    allowed, the rows for that same ticket. No execution premises. -/
theorem disclosure {m : Nat} {q : Population} {another : Review q m} {other : List Ticket}
    {client : Client} {server : Server} {fuel : Nat}
    (same : book.map (describe v.base) = other.map (describe another.base)) :
    let first := StatementAdaptive.play (describe v.base) (read plan files entries table fs v)
      book used client server fuel
    let second := StatementAdaptive.play (describe another.base)
      (read plan files entries table fs another) other used client server fuel
    let a := records plan files entries table fs v
    let b := records plan files entries table fs another
    first = second ↔ ∀ l r tail, first.attempts = l ++ r :: tail → ∀ t,
      Approved v.base book used l r t →
      allowed v.settings v.plans t.target a = allowed another.settings another.plans t.target b ∧
      (allowed v.settings v.plans t.target a = true → visible t.target a = visible t.target b) := by
  dsimp only
  rw [StatementAdaptive.observable same]
  constructor
  · intro agree l r tail split t ok
    exact NativeControlAudit.disclosure.mp (agree l r tail split t t ok (approvedAcross same ok))
  intro agree l r tail split t u first second
  have eq := NativeStatementTicket.uniqueness (approvedAcross same first) second
  subst u
  exact NativeControlAudit.disclosure.mpr (agree l r tail split t first)

def Audited (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (v : Review p n) (z : Store) (db : StatePoint.Store) (t : Ticket) (os : List Record)
    (b : Plan n) (ys : List Flow) :=
  NativeControlAudit.Statement plan files reports ports entries table fs v.capture v.store v.settings
    v.plans v.initial v.opening v.inputs z os v.observations v.inspection v.profile v.anchor v.proofs
    db t.target b ys

structure Result (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (v : Review p n) (z : Store) (db : StatePoint.Store) (book : List Ticket) (used : List Word)
    (l : List Attempt) (r : Attempt) (tail : List Attempt) (t : Ticket) (os : List Record)
    (b : Plan n) (ys : List Flow) : Prop where
  authorization : Approved v.base book used l r t
  usedOnce : t.nonce ∈ spent v.base book used (l ++ r :: tail)
  enrolled : b ∈ v.plans ∧ NativePortfolio.key v.settings b = t.target.balance ∧
    b.wallet.key = t.target.publicKey ∧ v.settings.protect t.target.balance.account = true ∧
    t.target.balance.account = NativeOwnerRules.owner v.settings.encoding t.target.publicKey
  paid : Audited plan files reports ports entries table fs v z db t os b ys
  debits : ∀ i item, ys[i]? = some item → 0 < item.need →
    ∃ pre e post root op u w left right,
      NativeWalletLine.Line table fs v.settings v.plans b v.initial v.opening v.series
        z os v.observations i item pre e post root op u w left right ∧
      NativeStatementDebit.Charged v.base t r v.settings v.plans b v.initial v.series
        v.observations pre e root op u w

def Checked (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ {n : Nat} {p : Population} (v : Review p n) (z : Store) (db : StatePoint.Store), Ready v z db →
    ∀ book used l r tail ys,
      (replies plan files entries table fs v book used (l ++ r :: tail))[l.length]? =
        some (some ys) ↔
      ∃ t os b, Result plan files reports ports entries table fs v z db book used l r tail t os b ys

theorem verified (prior : NativeControlAudit.Checked plan files reports ports entries table fs) :
    Checked plan files reports ports entries table fs := by
  intro n p v z db ready book used l r tail ys
  have full := (prior v.capture v.store v.settings v.plans v.initial v.opening v.inputs z
    v.observations v.inspection v.profile v.anchor v.proofs db ready.linked ready.enrolled
    ready.codec ready.balances ready.safe ready.runs ready.committed ready.fits ready.consistent).2
  rw [replies,StatementOutput.release_iff (l := l) (r := r) (tail := tail) rfl]
  constructor
  · rintro ⟨t,grant,shown⟩
    obtain ⟨os,b,proof⟩ := (full t.target ys).mp shown
    have identity := proof.original.statement.identity
    refine ⟨t,os,b,grant,NativeStatementTicket.consumed (l := l) (tail := tail) rfl grant,
      ⟨proof.original.statement.listed,identity.1,identity.2,proof.original.statement.owner⟩,proof,?_⟩
    intro i item atRow positive
    obtain ⟨pre,e,post,root,op,u,w,left,right,line,_⟩ := (proof.rows i item).mp atRow
    exact ⟨pre,e,post,root,op,u,w,left,right,line,
      NativeStatementDebit.charged identity grant.authorized line positive⟩
  rintro ⟨t,os,b,proof⟩
  exact ⟨t,proof.authorization,(full t.target ys).mpr ⟨os,b,proof.paid⟩⟩

end SoraSwap.NativeStatementReader
