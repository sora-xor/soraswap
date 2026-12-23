/- SPDX-License-Identifier: Apache-2.0 -/
import NativeImageRelease
import NativeStateCatalog

/-!
Install import slots and derive storage owners from the checked deployment
snapshot. Then install the opening proofs and intervening state journal.
The amount replay, signer checks and image checks run over those same
blocks. This does not authenticate the observation or the opening root.
-/
namespace SoraSwap.NativeImageState
open EdPublic (derive)
open PrivateHistory (Observation)
open NativeSeries (Settings Block Runs steps packets review)
open NativePortfolio (Plan select)
open NativeProgram (Store)
open NativeCompact (Record)
open NativePhysicalTrace (relevant)
open NativePrivateHistory (Linked)
open NativePrivateRelease (Inspection)
open SignerTimeline (Population)
open MultiSigner (Step ledger)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetIntent (Ticket)
open ImageEvidence (Snapshot)
open ImageImports (Port)
open ComparedImages (Image Report)
open NativeImageIndex (Point Leg Match Bijection Joined Transition)
open NativeSeriesProof (physical)
open PostedLeg (log)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)} {a : Inspection}
  {plan : ImageCatalog.Plan} {files : List Image} {reports : List Report} {ports : List Port}
  {x : Snapshot} {store : WriterArtifact.Snapshot} {b : Block p n} {out : Record}
  {m : NativeScale.Layout n}

open NativeStateEvidence (Interval install tape)
open NativeStateCatalog (prepare)
open StateCell (Codec)
open StateHistory (Anchor journal)
open NativeImageSeries (Ticks)
open NativeCredentialPrivacy (history unpack pack)
open NativePortfolioProof (events)

variable {ticks : Ticks p n} {ins : List (Interval p n)} {c : Codec}
  {anchor : Anchor} {ps : List StatePoint.Proof} {db : StatePoint.Store}
  {profile : IdSyntax.Profile}

def owners (x : Snapshot) : StateCatalog.Registry := fun addr =>
  (x.rows.find? fun a => a.address == addr).map ImageEvidence.Instance.contract

theorem owner_iff (snapshot : ImageEvidence.Accepted plan files x) {addr label : String} :
    owners x addr = some label ↔ ∃ row ∈ x.rows, row.address = addr ∧ row.contract = label := by
  rw [owners,Option.map_eq_some_iff]
  constructor
  · rintro ⟨row,hit,eq⟩
    exact ⟨row,List.mem_of_find?_eq_some hit,by simpa using List.find?_some hit,eq⟩
  rintro ⟨row,mem,rfl,rfl⟩
  cases answer : x.rows.find? (fun a => a.address == row.address) with
  | none => exact False.elim ((List.find?_eq_none.mp answer) row mem (by simp))
  | some other =>
    have same := snapshot.identifies (List.mem_of_find?_eq_some answer) mem
      (by simpa using List.find?_some answer)
    exact ⟨other,rfl,by rw [same]⟩

def route (x : Snapshot) (i : Interval p n) :=
  let b := i.original
  let ρ := b.scope.resolve
  { i with original := { b with scope := { b.scope with
      resolve := { ρ with storage := { ρ.storage with imported := x.imported } } } } }

def intervals (x : Snapshot) (c : Codec) (ps : List StatePoint.Proof) (ins : List (Interval p n)) :=
  prepare c (owners x) ps (ins.map (route x))

def blocks (x : Snapshot) (c : Codec) (ps : List StatePoint.Proof) (ins : List (Interval p n)) :=
  (intervals x c ps ins).map (install c)

theorem imported : NativeImageSeries.Imports x (blocks x c ps ins) := by
  intro b mem
  obtain ⟨_,atFrame,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,atRoute,rfl⟩ := List.mem_map.mp atFrame
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp atRoute
  rfl

theorem linked (seen : Linked derive (ins.map Interval.original) xs) :
    Linked derive ((ins.map (route x)).map Interval.original) xs := by
  refine ⟨seen.native,?_⟩
  rw [seen.order]
  simp only [steps,List.flatMap_map]
  rfl

theorem execution (ran : Runs d s w (ins.map Interval.original) z) :
    Runs d s w ((ins.map (route x)).map Interval.original) z := by
  induction ins generalizing s w with
  | nil => exact ran
  | cons i more ih =>
    cases ran with
    | cons one tail => exact .cons ⟨one.initial,one.budget,one.execution⟩ (ih tail)

theorem visible (ins : List (Interval p n)) :
    history d s w ((ins.map (route x)).map Interval.original) =
      history d s w (ins.map Interval.original) := by
  induction ins generalizing s w with
  | nil => rfl
  | cons i more ih =>
    simp only [List.map_cons,history,ih]
    rfl

def release (plan : ImageCatalog.Plan) (files : List Image)
    (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) (store : WriterArtifact.Snapshot) (ticks : Ticks p n)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (ins : List (Interval p n)) (xs : List (Observation p)) (a : Inspection)
    (profile : IdSyntax.Profile) (anchor : Anchor) (ps : List StatePoint.Proof) :=
  let bs := blocks x ⟨profile,d.chain⟩ ps ins
  if NativeImageRelease.check plan files entries table fs x store ticks s bs then
    NativeStateCatalog.release table fs d plans s w (ins.map (route x)) xs a profile
      (owners x) anchor ps
  else none

theorem release_iff :
    release plan files entries table fs x store ticks d plans s w ins xs a profile anchor ps = some os ↔
    NativeImageRelease.check plan files entries table fs x store ticks s
      (blocks x ⟨profile,d.chain⟩ ps ins) = true ∧
    NativeStateCatalog.release table fs d plans s w (ins.map (route x)) xs a profile
      (owners x) anchor ps = some os := by
  simp [release]

theorem recovered (seen : Linked derive (ins.map Interval.original) xs)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : release plan files entries table fs x store ticks d plans s w ins xs a profile anchor ps =
      some os) :
    os.map unpack = history d s w (ins.map Interval.original) ∧
      (history d s w (ins.map Interval.original)).map pack = os := by
  have result := NativeStateCatalog.recovered (linked seen) codec (release_iff.mp ok).2
  simpa only [visible] using result

structure Result (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) (store : WriterArtifact.Snapshot) (ticks : Ticks p n)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (ins : List (Interval p n)) (z : Store) (os : List Record) (xs : List (Observation p))
    (a : Inspection) (profile : IdSyntax.Profile) (anchor : Anchor)
    (ps : List StatePoint.Proof) (db : StatePoint.Store) : Prop where
  ownersBound : ∀ f ∈ tape ins, ∃ row spec file, ImageEvidence.Bound plan files x row spec file ∧
    row.address = f.ticket.address ∧ row.contract = f.ticket.contract
  state : NativeStateEvidence.Report entries table fs d plans s w (intervals x ⟨profile,d.chain⟩ ps ins)
    z os xs a profile anchor ps db
  reads : ∀ b ∈ blocks x ⟨profile,d.chain⟩ ps ins,
    StateCatalog.Bound ⟨profile,d.chain⟩ (owners x) (StatePoint.read db) (journal (tape ins))
      b.scope.resolve
  signed : NativeImageRelease.Result plan files reports ports entries table fs x store ticks d plans s w
    (blocks x ⟨profile,d.chain⟩ ps ins) z os xs a
  amounts : ∀ i pre e post, RetainedEvent.At relevant (events os) i pre e post →
    let bs := blocks x ⟨profile,d.chain⟩ ps ins
    ∃ root op u v, NativeImageRelease.Receipt plan files reports ports entries table fs x store ticks
      d plans s bs xs a os i pre e post root op u v ∧
      NativeRecalculation.At s bs i root op u v ∧
      NativeRecalculation.Calculated table d fs s bs i root op u v e

def At (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) :=
  ∀ {n : Nat} {p : Population} (store : WriterArtifact.Snapshot) (ticks : Ticks p n)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (ins : List (Interval p n)) (z : Store) (os : List Record) (xs : List (Observation p))
    (a : Inspection) (profile : IdSyntax.Profile) (anchor : Anchor)
    (ps : List StatePoint.Proof) (db : StatePoint.Store),
    Linked derive (ins.map Interval.original) xs → InlineEnrollment.Provided derive a.credentials xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w (ins.map Interval.original) z →
    anchor.root = StatePoint.commitment db → StatePoint.size db < 2^64 →
    ¬ StateJournal.ConflictAt db ps →
    release plan files entries table fs x store ticks d plans s w ins xs a profile anchor ps = some os →
    Result plan files reports ports entries table fs x store ticks d plans s w ins z os xs a profile
      anchor ps db

theorem verified (snapshot : ImageEvidence.Accepted plan files x)
    (prior : NativeStateCatalog.Checked entries table fs)
    (images : NativeImageRelease.At plan files reports ports entries table fs x) :
    At plan files reports ports entries table fs x := by
  intro n p store ticks d plans s w ins z os xs a profile anchor ps db seen given codec initial safe
    runs root fits clear ok
  obtain ⟨checked,passed⟩ := release_iff.mp ok
  obtain ⟨registered,state,reads⟩ := prior d plans s w _ z os xs a profile _ anchor ps db
    (linked seen) given codec initial safe (execution runs) root fits clear passed
  have active : NativeImageRelease.release plan files entries table fs x store ticks d plans s w
      (blocks x ⟨profile,d.chain⟩ ps ins) xs a = some os :=
    NativeImageRelease.release_iff.mpr ⟨checked,state.signed.signed.requests.released⟩
  have report := images store ticks d plans s w _ z os xs a
    (NativeStateEvidence.linked (NativeStateCatalog.linked (linked seen))) given codec initial safe
    (NativeStateEvidence.execution (NativeStateCatalog.execution (execution runs))) imported active
  have same : tape (ins.map (route x)) = tape ins := by
    simp only [tape,List.flatMap_map]
    rfl
  rw [same] at registered reads
  refine ⟨?_,state,reads,report,?_⟩
  · intro f mem
    obtain ⟨row,hit,address,label⟩ := (owner_iff snapshot).mp (registered _ mem)
    obtain ⟨spec,file,bound,_⟩ := snapshot.each row hit
    exact ⟨row,spec,file,bound,address,label⟩
  intro i pre e post hit
  obtain ⟨entry,op,u,v,receipt,atCall,amount⟩ := state.signed.every _ _ _ _ hit
  exact ⟨entry,op,u,v,report.each _ _ _ _ _ _ _ _ receipt,atCall,amount⟩

/-- Check the capture before deriving either import routing or storage owners. -/
def audit (plan : ImageCatalog.Plan) (files : List Image)
    (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (capture : ImageData.Capture) (store : WriterArtifact.Snapshot) (ticks : Ticks p n)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (ins : List (Interval p n)) (xs : List (Observation p)) (a : Inspection)
    (profile : IdSyntax.Profile) (anchor : Anchor) (ps : List StatePoint.Proof) :=
  if ImageData.verify plan files capture then
    release plan files entries table fs (ImageData.snapshot capture) store ticks d plans s w ins xs a
      profile anchor ps
  else none

variable {capture : ImageData.Capture}

theorem audit_iff :
    audit plan files entries table fs capture store ticks d plans s w ins xs a profile anchor ps =
      some os ↔
    ImageData.Verified plan files capture ∧
    release plan files entries table fs (ImageData.snapshot capture) store ticks d plans s w ins xs a
      profile anchor ps = some os := by
  simp [audit,ImageData.verify_iff]

theorem disclosure {m : Nat} {q : Population} {tbl : List Rule} {gs : List AssetBinding.Function}
    {cfg : Settings m} {more : List (Plan m)} {t : Ledger.State m} {u : Store}
    {other : List (Interval q m)} {ys : List (Observation q)} {input : Inspection}
    {targets : List Entry} {otherPlan : ImageCatalog.Plan} {images : List Image}
    {otherCapture : ImageData.Capture} {reader : WriterArtifact.Snapshot} {book : Ticks q m}
    {names : IdSyntax.Profile} {base : Anchor} {proofs : List StatePoint.Proof}
    (left : ∀ k, p.fields k = BodyCodec.decode) (right : ∀ k, q.fields k = BodyCodec.decode)
    (one : Linked derive (ins.map Interval.original) xs)
    (two : Linked derive (other.map Interval.original) ys) :
    let first := audit plan files entries table fs capture store ticks d plans s w ins xs a
      profile anchor ps
    let second := audit otherPlan images targets tbl gs otherCapture reader book cfg more t u other ys
      input names base proofs
    first = second ↔ first.isSome = second.isSome ∧ (first.isSome = true →
      history d s w (ins.map Interval.original) = history cfg t u (other.map Interval.original)) := by
  exact NativeCredentialPrivacy.compare_outputs
    (fun ok => recovered one left (audit_iff.mp ok).2)
    (fun ok => recovered two right (audit_iff.mp ok).2)

def Checked (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ {n : Nat} {p : Population} (capture : ImageData.Capture)
    (store : WriterArtifact.Snapshot) (ticks : Ticks p n)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (ins : List (Interval p n)) (z : Store) (os : List Record) (xs : List (Observation p))
    (a : Inspection) (profile : IdSyntax.Profile) (anchor : Anchor)
    (ps : List StatePoint.Proof) (db : StatePoint.Store),
    Linked derive (ins.map Interval.original) xs → InlineEnrollment.Provided derive a.credentials xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w (ins.map Interval.original) z →
    anchor.root = StatePoint.commitment db → StatePoint.size db < 2^64 →
    ¬ StateJournal.ConflictAt db ps →
    audit plan files entries table fs capture store ticks d plans s w ins xs a profile anchor ps =
      some os →
    ImageData.Verified plan files capture ∧
    Result plan files reports ports entries table fs (ImageData.snapshot capture) store ticks d plans
      s w ins z os xs a profile anchor ps db

theorem checked (all : ∀ x, ImageEvidence.check plan files x = true →
    At plan files reports ports entries table fs x) :
    Checked plan files reports ports entries table fs := by
  intro n p capture store ticks d plans s w ins z os xs a profile anchor ps db seen given codec
    initial safe runs root fits clear ok
  obtain ⟨verifiedCapture,passed⟩ := audit_iff.mp ok
  exact ⟨verifiedCapture,all _ (ImageEvidence.check_iff.mpr verifiedCapture.accepted)
    store ticks d plans s w ins z os xs a profile anchor ps db seen given codec initial safe runs
    root fits clear passed⟩

end SoraSwap.NativeImageState
