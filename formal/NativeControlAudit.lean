/- SPDX-License-Identifier: Apache-2.0 -/
import NativeImageWallet
import NativeControlReceipt
import NativeControlJournal

/-!
The stronger capture and wallet audits take only original blocks and
frames. No separate tick snapshot or external control lookup can affect
the released data. Payment and order witnesses stay in Prop.
-/
namespace SoraSwap.NativeControlAudit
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
open NativeControl (Input prepare ticks Series)
open NativeControlReceipt (Sourced)
open NativeImageState (blocks)
open NativeWalletSelection (Target view select)
open NativeWalletMovements (keep project)
open NativeWalletDisclosure (allowed visible)
open NativePortfolioProof (events)
open FundingPlan (Flow)
open StateHistory (Anchor)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {ins : List (Input p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)} {a : Inspection}
  {plan : ImageCatalog.Plan} {files : List Image} {reports : List Report} {ports : List Port}
  {capture : ImageData.Capture} {store : WriterArtifact.Snapshot}
  {anchor : Anchor} {ps : List StatePoint.Proof} {db : StatePoint.Store}
  {profile : IdSyntax.Profile} {t : Target} {ys : List Flow} {b : Plan n}

def audit (plan : ImageCatalog.Plan) (files : List Image) (entries : List Entry)
    (table : List Rule) (fs : List AssetBinding.Function) (capture : ImageData.Capture)
    (store : WriterArtifact.Snapshot) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (ins : List (Input p n)) (xs : List (Observation p)) (a : Inspection)
    (profile : IdSyntax.Profile) (anchor : Anchor) (ps : List StatePoint.Proof) :=
  let all := prepare s ins
  if NativeControl.check s (blocks (ImageData.snapshot capture) ⟨profile,d.chain⟩ ps all) then
    NativeImageState.audit plan files entries table fs capture store ticks d plans s w all xs a
      profile anchor ps
  else none

def wallet (plan : ImageCatalog.Plan) (files : List Image) (entries : List Entry)
    (table : List Rule) (fs : List AssetBinding.Function) (capture : ImageData.Capture)
    (store : WriterArtifact.Snapshot) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (ins : List (Input p n)) (xs : List (Observation p)) (a : Inspection)
    (profile : IdSyntax.Profile) (anchor : Anchor) (ps : List StatePoint.Proof) (t : Target) :=
  view d plans t (audit plan files entries table fs capture store d plans s w ins xs a profile anchor ps)

theorem audit_iff :
    audit plan files entries table fs capture store d plans s w ins xs a profile anchor ps = some os ↔
    NativeControl.check s (blocks (ImageData.snapshot capture) ⟨profile,d.chain⟩ ps (prepare s ins)) =
      true ∧ NativeImageState.audit plan files entries table fs capture store ticks d plans s w
        (prepare s ins) xs a profile anchor ps = some os := by
  simp [audit]

theorem wallet_iff :
    wallet plan files entries table fs capture store d plans s w ins xs a profile anchor ps t =
      some ys ↔
    NativeControl.check s (blocks (ImageData.snapshot capture) ⟨profile,d.chain⟩ ps (prepare s ins)) =
      true ∧ NativeImageWallet.release plan files entries table fs capture store ticks d plans s w
        (prepare s ins) xs a profile anchor ps t = some ys := by
  simp only [wallet,NativeImageWallet.release,NativeWalletSelection.present,audit_iff]
  constructor
  · rintro ⟨b,os,pick,⟨ok,pass⟩,result⟩
    exact ⟨ok,b,os,pick,pass,result⟩
  rintro ⟨ok,b,os,pick,pass,result⟩
  exact ⟨b,os,pick,⟨ok,pass⟩,result⟩

open NativeCredentialPrivacy (history unpack pack)

theorem recovered (seen : Linked derive (ins.map Input.original) xs)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : audit plan files entries table fs capture store d plans s w ins xs a profile anchor ps =
      some os) :
    os.map unpack = history d s w (ins.map Input.original) ∧
      (history d s w (ins.map Input.original)).map pack = os := by
  rw [← NativeControl.originals s] at seen ⊢
  exact NativeImageState.recovered seen codec (NativeImageState.audit_iff.mp (audit_iff.mp ok).2).2

theorem records {m : Nat} {q : Population} {tbl : List Rule} {gs : List AssetBinding.Function}
    {cfg : Settings m} {more : List (Plan m)} {initial : Ledger.State m} {u : Store}
    {other : List (Input q m)} {zs : List (Observation q)} {input : Inspection}
    {targets : List Entry} {otherPlan : ImageCatalog.Plan} {images : List Image}
    {otherCapture : ImageData.Capture} {reader : WriterArtifact.Snapshot}
    {names : IdSyntax.Profile} {base : Anchor} {proofs : List StatePoint.Proof}
    (left : ∀ k, p.fields k = BodyCodec.decode) (right : ∀ k, q.fields k = BodyCodec.decode)
    (one : Linked derive (ins.map Input.original) xs)
    (two : Linked derive (other.map Input.original) zs) :
    let first := audit plan files entries table fs capture store d plans s w ins xs a profile anchor ps
    let second := audit otherPlan images targets tbl gs otherCapture reader cfg more initial u
      other zs input names base proofs
    first = second ↔ first.isSome = second.isSome ∧ (first.isSome = true →
      history d s w (ins.map Input.original) = history cfg initial u (other.map Input.original)) := by
  exact NativeCredentialPrivacy.compare_outputs (fun ok => recovered one left ok)
    (fun ok => recovered two right ok)

theorem check_iff :
    NativeWalletCheck.check d plans t
      (audit plan files entries table fs capture store d plans s w ins xs a profile anchor ps) ys =
      true ↔ wallet plan files entries table fs capture store d plans s w ins xs a profile anchor ps t =
        some ys :=
  NativeWalletCheck.exact_check

theorem disclosure {m : Nat} {q : Population} {tbl : List Rule} {gs : List AssetBinding.Function}
    {cfg : Settings m} {more : List (Plan m)} {initial : Ledger.State m} {u : Store}
    {other : List (Input q m)} {zs : List (Observation q)} {input : Inspection}
    {targets : List Entry} {otherPlan : ImageCatalog.Plan} {images : List Image}
    {otherCapture : ImageData.Capture} {reader : WriterArtifact.Snapshot}
    {names : IdSyntax.Profile} {base : Anchor} {proofs : List StatePoint.Proof} {who : Target} :
    let first := audit plan files entries table fs capture store d plans s w ins xs a profile anchor ps
    let second := audit otherPlan images targets tbl gs otherCapture reader cfg more initial u
      other zs input names base proofs
    wallet plan files entries table fs capture store d plans s w ins xs a profile anchor ps t =
      wallet otherPlan images targets tbl gs otherCapture reader cfg more initial u other zs
        input names base proofs who ↔
    allowed d plans t first = allowed cfg more who second ∧
      (allowed d plans t first = true → visible t first = visible who second) :=
  NativeWalletDisclosure.disclosure

structure Result (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (capture : ImageData.Capture) (store : WriterArtifact.Snapshot)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (ins : List (Input p n)) (z : Store) (os : List Record) (xs : List (Observation p))
    (a : Inspection) (profile : IdSyntax.Profile) (anchor : Anchor)
    (ps : List StatePoint.Proof) (db : StatePoint.Store) : Prop where
  captureValid : ImageData.Verified plan files capture
  state : NativeImageState.Result plan files reports ports entries table fs
    (ImageData.snapshot capture) store ticks d plans s w (prepare s ins) z os xs a profile anchor ps db
  controls : Series s (blocks (ImageData.snapshot capture) ⟨profile,d.chain⟩ ps (prepare s ins))
  journal : NativeControlJournal.History ⟨profile,d.chain⟩ s (StatePoint.read db)
    (NativeImageState.intervals (ImageData.snapshot capture) ⟨profile,d.chain⟩ ps (prepare s ins))
  each : ∀ i pre e post, RetainedEvent.At relevant (events os) i pre e post →
    let x := ImageData.snapshot capture
    let bs := blocks x ⟨profile,d.chain⟩ ps (prepare s ins)
    ∃ root op u v, Sourced plan files reports ports entries table fs x store d plans s bs xs a os
      i pre e post root op u v ∧ NativeRecalculation.Calculated table d fs s bs i root op u v e

structure Statement (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (capture : ImageData.Capture) (store : WriterArtifact.Snapshot)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (ins : List (Input p n)) (z : Store) (os : List Record) (xs : List (Observation p))
    (a : Inspection) (profile : IdSyntax.Profile) (anchor : Anchor) (ps : List StatePoint.Proof)
    (db : StatePoint.Store) (t : Target) (b : Plan n) (ys : List Flow) : Prop where
  accepted : audit plan files entries table fs capture store d plans s w ins xs a profile anchor ps =
    some os
  original : NativeImageWallet.Result plan files reports ports entries table fs capture store ticks
    d plans s w (prepare s ins) z os xs a profile anchor ps db t b ys
  journal : NativeControlJournal.History ⟨profile,d.chain⟩ s (StatePoint.read db)
    (NativeImageState.intervals (ImageData.snapshot capture) ⟨profile,d.chain⟩ ps (prepare s ins))
  rows : ∀ i flow, ys[i]? = some flow ↔
    let x := ImageData.snapshot capture
    let bs := blocks x ⟨profile,d.chain⟩ ps (prepare s ins)
    ∃ pre e post root op u v l r,
      NativeWalletLine.Line table fs d plans b s w bs z os xs i flow pre e post root op u v l r ∧
      Sourced plan files reports ports entries table fs x store d plans s bs xs a os
        (pre.filter relevant).length pre e post root op u v ∧
      NativeRecalculation.Calculated table d fs s bs (pre.filter relevant).length root op u v e

def Checked (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ {n : Nat} {p : Population} (capture : ImageData.Capture)
    (store : WriterArtifact.Snapshot) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (ins : List (Input p n)) (z : Store) (xs : List (Observation p))
    (a : Inspection) (profile : IdSyntax.Profile) (anchor : Anchor)
    (ps : List StatePoint.Proof) (db : StatePoint.Store),
    Linked derive (ins.map Input.original) xs → InlineEnrollment.Provided derive a.credentials xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w (ins.map Input.original) z →
    anchor.root = StatePoint.commitment db → StatePoint.size db < 2^64 →
    ¬ StateJournal.ConflictAt db ps →
    (∀ os, audit plan files entries table fs capture store d plans s w ins xs a profile anchor ps =
      some os → Result plan files reports ports entries table fs capture store d plans s w ins z os
        xs a profile anchor ps db) ∧
    ∀ t ys, wallet plan files entries table fs capture store d plans s w ins xs a profile anchor ps t =
      some ys ↔ ∃ os b, Statement plan files reports ports entries table fs capture store d plans s w
        ins z os xs a profile anchor ps db t b ys

theorem verified (state : NativeImageState.Checked plan files reports ports entries table fs)
    (statements : NativeImageWallet.Checked plan files reports ports entries table fs) :
    Checked plan files reports ports entries table fs := by
  intro n p capture store d plans s w ins z xs a profile anchor ps db seen provided codec
    initial safe runs root fits clear
  rw [← NativeControl.originals s] at seen runs
  constructor
  · intro os ok
    obtain ⟨passed,accepted⟩ := audit_iff.mp ok
    have controls := NativeControl.verified passed
    obtain ⟨valid,full⟩ := state capture store ticks d plans s w _ z os xs a profile anchor ps db
      seen provided codec initial safe runs root fits clear accepted
    refine ⟨valid,full,controls,NativeControlJournal.history full.state.sources controls,?_⟩
    intro i pre e post hit
    obtain ⟨entry,op,u,v,receipt,_,amount⟩ := full.amounts i pre e post hit
    exact ⟨entry,op,u,v,NativeControlReceipt.sourced controls receipt.signed,amount⟩
  intro t ys
  rw [wallet_iff,statements capture store ticks d plans s w _ z xs a profile anchor ps db seen
    provided codec initial safe runs root fits clear t ys]
  constructor
  · rintro ⟨passed,os,b,h⟩
    refine ⟨os,b,audit_iff.mpr ⟨passed,h.accepted⟩,h,
      NativeControlJournal.history h.full.state.sources (NativeControl.verified passed),?_⟩
    intro i flow
    constructor
    · intro hit
      obtain ⟨pre,e,post,entry,op,u,v,l,r,line,receipt,amount⟩ := (h.rows i flow).mp hit
      exact ⟨pre,e,post,entry,op,u,v,l,r,line,
        NativeControlReceipt.sourced (NativeControl.verified passed) receipt.signed,amount⟩
    rintro ⟨pre,e,post,entry,op,u,v,l,r,line,_⟩
    exact (h.statement.payments i flow).mpr ⟨pre,e,post,entry,op,u,v,l,r,line⟩
  rintro ⟨os,b,h⟩
  exact ⟨(audit_iff.mp h.accepted).1,os,b,h.original⟩

end SoraSwap.NativeControlAudit
