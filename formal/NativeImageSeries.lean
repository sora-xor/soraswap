/- SPDX-License-Identifier: Apache-2.0 -/
import NativeImageReplay
import NativeSignedOperations

/-!
Recover each packet review from the concrete request gate. Carry the selected
wallet through the induction but erase that choice from the image theorem.
Each block uses its own policy, resolver, approvals and actual opening ledger.
-/
namespace SoraSwap.NativeImageSeries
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

def Ticks (p : Population) (n : Nat) :=
  Ledger.State n → Block p n → Ticket → Option (SourceBatch.Tick n)

variable {ticks : Ticks p n}

def policy (s : Ledger.State n) (b : Block p n) :=
  NativeSourceReview.policy b.scope.network b.scope.users b.scope.resolve b.scope.approvals s b.steps

def environment (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (ticks : Ticks p n) (s : Ledger.State n) (b : Block p n) :=
  NativeSourceReview.evidence entries table fs (policy s b) b.scope.word b.scope.window (ticks s b)

def check (plan : ImageCatalog.Plan) (files : List Image) (x : Snapshot)
    (store : WriterArtifact.Snapshot) (ticks : Ticks p n) :
    Ledger.State n → List (Block p n) → Bool
  | _, [] => true
  | s, b :: bs =>
    (PostedHistory.posted s b.steps).all (HookEvidence.check (policy s b) (ticks s b)) &&
    (ImageDisclosure.batch b.scope.users s b.steps).all (ImageDisclosure.check plan files x store) &&
    check plan files x store ticks (ledger s b.steps) bs

def Imports (x : Snapshot) (bs : List (Block p n)) :=
  ∀ b ∈ bs, b.scope.resolve.storage.imported = x.imported

structure Interval (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (x : Snapshot) (store : WriterArtifact.Snapshot)
    (env : SourceBatch.Inputs n) (s : Ledger.State n) (b : Block p n) (m : NativeScale.Layout n)
    (w : Store) (out : Record) : Prop where
  shape : NativeSlice.rows out.groups = NativeDirect.segments b.rows
  protectedImages : ImageProtection.Result plan files reports ports x store env s b.steps
  index : Bijection s b.steps m out
  joined : Joined plan files reports ports x store env s b.steps m w b.closing out

def Indexed (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) (store : WriterArtifact.Snapshot) (ticks : Ticks p n) (s : Ledger.State n)
    (bs : List (Block p n)) (m : NativeScale.Layout n) (os : List Record) :=
  ∀ left b right, bs = left ++ b :: right →
    ((physical left).filter relevant).length = (log s (steps left)).length ∧
    ∃ w o, os[left.length]? = some o ∧
      Interval plan files reports ports x store
        (environment entries table fs ticks (ledger s (steps left)) b)
        (ledger s (steps left)) b m w o

theorem intervals (images : NativeImageReplay.At plan files reports ports entries table fs x)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (safe : LedgerScale.Safe d.layout.scale s)
    (directory : SharedSafety.Coherent (MultiSigner.events (steps bs)))
    (runs : Runs d s w bs z)
    (cert : NativeSeriesProof.Certified entries table fs d s w bs z os)
    (made : (packets table d s w bs).mapM (review table fs d) = some os)
    (imports : Imports x bs) (pass : check plan files x store ticks s bs = true) :
    Indexed plan files reports ports entries table fs x store ticks s bs d.layout os := by
  intro left b right split
  constructor
  · obtain ⟨_,_,_,_,_,prev,_⟩ := NativeSeriesProof.cut cert split
    rw [(NativeSeriesProof.joined prev).order,NativeSeriesProof.expected,NativeScale.events,
      List.length_map,List.length_map]
    rfl
  induction left generalizing s w bs os with
  | nil =>
    subst bs
    rw [List.nil_append,packets,List.mapM_cons] at made
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
    obtain ⟨o,ok,rest,_,rfl⟩ := made
    cases cert with
    | cons one tail =>
      cases runs with
      | cons ready later =>
        rw [Block.packet,NativeSeries.review_iff (cfg := NativeDisclosure.verifier p) codec] at ok
        simp only [List.nil_append,check,Bool.and_eq_true] at pass
        have dir := directory.restrict (fs := MultiSigner.events b.steps) (by
          simp [steps,MultiSigner.events])
        have result := images _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          ready.initial dir codec initial safe ready.budget ready.execution ok.2
          (ticks s b) pass.1.1 store (imports b (by simp)) pass.1.2
        let f : RequestBook.Ticket → SourceScope.Defaults n := fun key =>
          let t : Ticket := ⟨key.1,key.2,"","","",⟨"",[]⟩,[]⟩
          ⟨d.venue t,d.hub t⟩
        obtain ⟨_,index,joined,_⟩ := result.2 f
        exact ⟨w,o,rfl,one.shape,result.1,index,joined⟩
  | cons c left ih =>
    subst bs
    rw [List.cons_append,packets,List.mapM_cons] at made
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
    obtain ⟨o,_,rest,later,rfl⟩ := made
    cases cert with
    | cons one tail =>
      cases runs with
      | cons ready remain =>
        rw [show steps (c :: left) = c.steps ++ steps left from rfl,SharedSeries.ledger_append]
        have dir := directory.restrict (fs := MultiSigner.events (steps (left ++ b :: right))) (by
          simp [steps,MultiSigner.events])
        exact ih one.closing one.safe dir remain tail later
          (fun a h => imports a (List.mem_cons_of_mem _ h)) (Bool.and_eq_true_iff.mp pass).2 rfl

theorem recover (images : NativeImageReplay.At plan files reports ports entries table fs x)
    (seen : Linked derive bs xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (safe : LedgerScale.Safe d.layout.scale s) (runs : Runs d s w bs z)
    (prior : NativeRequest.Report entries table fs d plans s w bs z os xs a)
    (imports : Imports x bs) (pass : check plan files x store ticks s bs = true) :
    Indexed plan files reports ports entries table fs x store ticks s bs d.layout os := by
  have keys := prior.payment.signed.payment.signed.payment.history.credentials
  have dir := CredentialBinding.coherent
    (CredentialBinding.accept_iff.mpr ⟨keys.protectedCredentials,keys.bound⟩)
  have signedOK := NativeEdRelease.underlying (NativeRequest.release_iff.mp prior.released).2
  have output := ((NativePrivateHistory.output_iff seen).mp (NativeEdVerify.output_iff.mp signedOK).2).2
  obtain ⟨nonempty,all,_⟩ := NativePortfolioProof.run_iff.mp (NativeCredentials.run_iff.mp output).2.2
  obtain ⟨wallet,listed⟩ := List.exists_mem_of_ne_nil plans nonempty
  have success := all wallet listed
  rw [NativePortfolio.one,NativeLabelIssuer.run_eq,Option.map_eq_some_iff] at success
  obtain ⟨recs,yes,eq⟩ := success
  cases eq
  rw [← NativePortfolio.packet_eq bs d wallet s w] at yes
  exact intervals (d := select d wallet) images codec initial safe dir (NativeFundingReport.changeWallet runs wallet)
    (keys.portfolio.each wallet listed).intervals (NativeSeries.audit_iff.mp yes).2.2 imports pass

end SoraSwap.NativeImageSeries
