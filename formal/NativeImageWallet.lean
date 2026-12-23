/- SPDX-License-Identifier: Apache-2.0 -/
import NativeImageState

/-!
Expose only the ordered amounts of a uniquely selected protected wallet
after the capture, state and signer checks. The proof of each row keeps
the same ledger cut, independently priced operation and signing witness.
-/
namespace SoraSwap.NativeImageWallet
open EdPublic (derive)
open PrivateHistory (Observation)
open NativeSeries (Settings Runs)
open NativePortfolio (Plan)
open NativeProgram (Store)
open NativeCompact (Record)
open NativePhysicalTrace (relevant)
open NativePrivateHistory (Linked)
open NativePrivateRelease (Inspection)
open SignerTimeline (Population)
open AssetAccess (Entry)
open AssetPath (Rule)
open ImageImports (Port)
open ComparedImages (Image Report)
open NativeStateEvidence (Interval)
open NativeImageSeries (Ticks)
open NativeImageState (audit blocks)
open NativeWalletSelection (Target view select)
open NativeWalletMovements (keep project)
open NativeWalletDisclosure (allowed visible)
open NativePortfolioProof (events)
open FundingPlan (Flow)
open StateHistory (Anchor)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {ins : List (Interval p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)} {a : Inspection}
  {plan : ImageCatalog.Plan} {files : List Image} {reports : List Report} {ports : List Port}
  {capture : ImageData.Capture} {store : WriterArtifact.Snapshot} {ticks : Ticks p n}
  {anchor : Anchor} {ps : List StatePoint.Proof} {db : StatePoint.Store}
  {profile : IdSyntax.Profile} {t : Target} {ys : List Flow} {b : Plan n}

def release (plan : ImageCatalog.Plan) (files : List Image)
    (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (capture : ImageData.Capture) (store : WriterArtifact.Snapshot) (ticks : Ticks p n)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (ins : List (Interval p n)) (xs : List (Observation p)) (a : Inspection)
    (profile : IdSyntax.Profile) (anchor : Anchor) (ps : List StatePoint.Proof) (t : Target) :=
  view d plans t (audit plan files entries table fs capture store ticks d plans s w ins xs a
    profile anchor ps)

theorem withheld :
    release plan files entries table fs capture store ticks d plans s w ins xs a profile anchor ps t =
      none ↔
    select d plans t = none ∨
    audit plan files entries table fs capture store ticks d plans s w ins xs a profile anchor ps =
      none :=
  NativeWalletSelection.withheld

theorem check_iff :
    NativeWalletCheck.check d plans t (audit plan files entries table fs capture store ticks
      d plans s w ins xs a profile anchor ps) ys = true ↔
    release plan files entries table fs capture store ticks d plans s w ins xs a profile anchor ps t =
      some ys :=
  NativeWalletCheck.exact_check

theorem disclosure {m : Nat} {q : Population} {tbl : List Rule} {gs : List AssetBinding.Function}
    {cfg : Settings m} {more : List (Plan m)} {initial : Ledger.State m} {u : Store}
    {other : List (Interval q m)} {zs : List (Observation q)} {input : Inspection}
    {targets : List Entry} {otherPlan : ImageCatalog.Plan} {images : List Image}
    {otherCapture : ImageData.Capture} {reader : WriterArtifact.Snapshot} {book : Ticks q m}
    {names : IdSyntax.Profile} {base : Anchor} {proofs : List StatePoint.Proof} {who : Target} :
    let first := audit plan files entries table fs capture store ticks d plans s w ins xs a
      profile anchor ps
    let second := audit otherPlan images targets tbl gs otherCapture reader book cfg more initial u
      other zs input names base proofs
    release plan files entries table fs capture store ticks d plans s w ins xs a profile anchor ps t =
      release otherPlan images targets tbl gs otherCapture reader book cfg more initial u other zs
        input names base proofs who ↔
    allowed d plans t first = allowed cfg more who second ∧
      (allowed d plans t first = true → visible t first = visible who second) :=
  NativeWalletDisclosure.disclosure

theorem unrelated {before extra after : List LedgerEvent} {other : List Record}
    (picked : select d plans t = some b)
    (left : events os = before ++ extra ++ after) (right : events other = before ++ after)
    (quiet : ∀ e ∈ extra, keep t.balance e = false) :
    view d plans t (some os) = view d plans t (some other) := by
  apply (NativeWalletDisclosure.same picked).mpr
  rw [left,right,NativeWalletDisclosure.insert quiet]

structure Result (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (capture : ImageData.Capture) (store : WriterArtifact.Snapshot) (ticks : Ticks p n)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (ins : List (Interval p n)) (z : Store) (os : List Record) (xs : List (Observation p))
    (a : Inspection) (profile : IdSyntax.Profile) (anchor : Anchor)
    (ps : List StatePoint.Proof) (db : StatePoint.Store)
    (t : Target) (b : Plan n) (ys : List Flow) : Prop where
  accepted : audit plan files entries table fs capture store ticks d plans s w ins xs a
    profile anchor ps = some os
  verifiedCapture : ImageData.Verified plan files capture
  full : NativeImageState.Result plan files reports ports entries table fs
    (ImageData.snapshot capture) store ticks d plans s w ins z os xs a profile anchor ps db
  statement : NativeWalletStatement.Statement table fs d plans s w
    (blocks (ImageData.snapshot capture) ⟨profile,d.chain⟩ ps ins) z os xs a t b ys
  rows : ∀ i flow, ys[i]? = some flow ↔
    let x := ImageData.snapshot capture
    let bs := blocks x ⟨profile,d.chain⟩ ps ins
    ∃ pre e post root op u v l r,
      NativeWalletLine.Line table fs d plans b s w bs z os xs i flow pre e post root op u v l r ∧
      NativeImageRelease.Receipt plan files reports ports entries table fs x store ticks d plans
        s bs xs a os (pre.filter relevant).length pre e post root op u v ∧
      NativeRecalculation.Calculated table d fs s bs (pre.filter relevant).length root op u v e

theorem unique {other : List Record} {c : Plan n} {zs : List Flow}
    (one : Result plan files reports ports entries table fs capture store ticks d plans s w ins z os
      xs a profile anchor ps db t b ys)
    (two : Result plan files reports ports entries table fs capture store ticks d plans s w ins z other
      xs a profile anchor ps db t c zs) : os = other ∧ b = c ∧ ys = zs :=
  ⟨Option.some.inj (one.accepted.symm.trans two.accepted),
    Option.some.inj (one.statement.selected.symm.trans two.statement.selected),
    Option.some.inj (one.statement.output.symm.trans two.statement.output)⟩

def Checked (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ {n : Nat} {p : Population} (capture : ImageData.Capture)
    (store : WriterArtifact.Snapshot) (ticks : Ticks p n)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (ins : List (Interval p n)) (z : Store) (xs : List (Observation p))
    (a : Inspection) (profile : IdSyntax.Profile) (anchor : Anchor)
    (ps : List StatePoint.Proof) (db : StatePoint.Store),
    Linked derive (ins.map Interval.original) xs → InlineEnrollment.Provided derive a.credentials xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w (ins.map Interval.original) z →
    anchor.root = StatePoint.commitment db → StatePoint.size db < 2^64 →
    ¬ StateJournal.ConflictAt db ps →
    ∀ t ys, release plan files entries table fs capture store ticks d plans s w ins xs a
      profile anchor ps t = some ys ↔
    ∃ os b, Result plan files reports ports entries table fs capture store ticks d plans s w ins z os
      xs a profile anchor ps db t b ys

theorem verified
    (prior : NativeImageState.Checked plan files reports ports entries table fs) :
    Checked plan files reports ports entries table fs := by
  intro n p capture store ticks d plans s w ins z xs a profile anchor ps db seen provided codec
    initial safe runs root fits clear t ys
  constructor
  · intro ok
    obtain ⟨b,os,picked,pass,rows⟩ := NativeWalletSelection.present.mp ok
    obtain ⟨accepted,full⟩ := prior capture store ticks d plans s w ins z os xs a profile anchor ps
      db seen provided codec initial safe runs root fits clear pass
    let bs := blocks (ImageData.snapshot capture) ⟨profile,d.chain⟩ ps ins
    have payment := full.signed.wallets.signed.requests.released
    have small : NativeWalletStatement.release table fs d plans s w bs xs a t = some ys :=
      NativeWalletSelection.present.mpr ⟨b,os,picked,payment,rows⟩
    obtain ⟨c,h⟩ := (full.signed.wallets.selected t ys).mp small
    refine ⟨os,c,pass,accepted,full,h,?_⟩
    intro i flow
    rw [h.payments]
    constructor
    · rintro ⟨pre,e,post,entry,op,u,v,l,r,line⟩
      obtain ⟨_,_,_,_,proof,_,priced⟩ := full.amounts _ _ _ _ line.signed.event
      obtain ⟨_,_,_,rfl,rfl,rfl,rfl⟩ := line.signed.unique proof.payment
      exact ⟨pre,e,post,entry,op,u,v,l,r,line,proof,priced⟩
    rintro ⟨pre,e,post,entry,op,u,v,l,r,line,_⟩
    exact ⟨pre,e,post,entry,op,u,v,l,r,line⟩
  rintro ⟨os,b,h⟩
  exact NativeWalletSelection.present.mpr ⟨b,os,h.statement.selected,h.accepted,by
    rw [← h.statement.identity.1]
    exact h.statement.rows⟩

end SoraSwap.NativeImageWallet
