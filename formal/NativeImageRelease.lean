/- SPDX-License-Identifier: Apache-2.0 -/
import NativeImageSigning
import NativeWalletCoverage

/-!
A joint local release for compact records. The image and signing witnesses
remain in Prop. Neither a per-wallet statement nor a peak-funding argument
may substitute a different signed operation at the same ordinal.
-/
namespace SoraSwap.NativeImageRelease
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

open NativeImageSeries (Ticks Imports Indexed)
open NativeImageSigning (Authenticated authenticate)
open NativePortfolioProof (events)
open NativeCredentialPrivacy (history unpack pack)
open NativeWalletMovements (project delta)

variable {ticks : Ticks p n}

def check (plan : ImageCatalog.Plan) (files : List Image)
    (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) (store : WriterArtifact.Snapshot) (ticks : Ticks p n)
    (s : Ledger.State n) (bs : List (Block p n)) :=
  NativeImageSeries.check plan files x store ticks s bs &&
  NativeImagePosition.inspect plan files entries table fs x store ticks
    (MultiSigner.events (steps bs)) s bs

def release (plan : ImageCatalog.Plan) (files : List Image)
    (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) (store : WriterArtifact.Snapshot) (ticks : Ticks p n)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (xs : List (Observation p)) (a : Inspection) :=
  if check plan files entries table fs x store ticks s bs then
    NativeRequest.release table fs d plans s w bs xs a
  else none

theorem release_iff :
    release plan files entries table fs x store ticks d plans s w bs xs a = some os ↔
    check plan files entries table fs x store ticks s bs = true ∧
    NativeRequest.release table fs d plans s w bs xs a = some os := by
  simp [release]

theorem recovered (seen : Linked derive bs xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : release plan files entries table fs x store ticks d plans s w bs xs a = some os) :
    os.map unpack = history d s w bs ∧ (history d s w bs).map pack = os :=
  NativeRequest.recovered seen codec (release_iff.mp ok).2

theorem disclosure {m : Nat} {q : Population} {tbl : List Rule} {gs : List AssetBinding.Function}
    {c : Settings m} {more : List (Plan m)} {t : Ledger.State m} {u : Store}
    {cs : List (Block q m)} {ys : List (Observation q)} {other : Inspection}
    {targets : List Entry} {otherPlan : ImageCatalog.Plan} {images : List Image}
    {snapshot : Snapshot} {reader : WriterArtifact.Snapshot} {book : Ticks q m}
    (left : ∀ k, p.fields k = BodyCodec.decode) (right : ∀ k, q.fields k = BodyCodec.decode)
    (one : Linked derive bs xs) (two : Linked derive cs ys) :
    let first := release plan files entries table fs x store ticks d plans s w bs xs a
    let second := release otherPlan images targets tbl gs snapshot reader book c more t u cs ys other
    first = second ↔ first.isSome = second.isSome ∧
      (first.isSome = true → history d s w bs = history c t u cs) := by
  exact NativeCredentialPrivacy.compare_outputs (recovered one left) (recovered two right)

structure Receipt (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) (store : WriterArtifact.Snapshot) (ticks : Ticks p n)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (bs : List (Block p n)) (xs : List (Observation p)) (a : Inspection) (os : List Record)
    (i : Nat) (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent)
    (root : Entry) (op : Ledger.Op n) (u v : Ledger.State n) : Prop where
  payment : NativeOperation.Receipt table fs d plans s bs xs os i pre e post root op u v
  signed : Authenticated plan files reports ports entries table fs x store ticks d plans s bs xs a os
    i pre e post root op u v

structure Result (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) (store : WriterArtifact.Snapshot) (ticks : Ticks p n)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record) (xs : List (Observation p))
    (a : Inspection) : Prop where
  wallets : NativeWalletCoverage.Report entries table fs d plans s w bs z os xs a
  series : Indexed plan files reports ports entries table fs x store ticks s bs d.layout os
  each : ∀ i pre e post root op u v,
    NativeOperation.Receipt table fs d plans s bs xs os i pre e post root op u v →
    Receipt plan files reports ports entries table fs x store ticks d plans s bs xs a os
      i pre e post root op u v
  physical : ∀ i pre e post, RetainedEvent.At relevant (events os) i pre e post →
    ∃ root op u v, Receipt plan files reports ports entries table fs x store ticks d plans s bs xs a os
      i pre e post root op u v
  journal : ∀ (i : Nat) root op, (log s (steps bs))[i]? = some (root,op) →
    ∃ pre post u v, Receipt plan files reports ports entries table fs x store ticks d plans s bs xs a os
      i pre (d.layout.event op) post root op u v
  funding : ∀ wallet ∈ plans, ∀ c, 0 < (NativeFundingPeak.summary d.layout os c).need →
    ∃ pre e post root op u v, NativeFundingPeak.Witness entries table fs (select d wallet)
      s w bs z os c pre e post ∧
      Receipt plan files reports ports entries table fs x store ticks d plans s bs xs a os
        (pre.filter relevant).length pre e post root op u v
  debit : ∀ pre e post k, events os = pre ++ e :: post → d.protect k.account = true →
    0 < NativeWallet.paid k e →
    ∃ wallet root op u v l r,
      NativeWalletCoverage.Charged table fs d plans s w bs z os xs a pre e post k wallet ∧
      NativeWalletLine.Line table fs d plans wallet s w bs z os xs
        (project k pre).length (delta k e) pre e post root op u v l r ∧
      NativeWalletAuthority.Debited d plans wallet s bs xs pre e root op u v ∧
      Receipt plan files reports ports entries table fs x store ticks d plans s bs xs a os
        (pre.filter relevant).length pre e post root op u v

def At (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) :=
  ∀ {n : Nat} {p : Population} (store : WriterArtifact.Snapshot) (ticks : Ticks p n)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record) (xs : List (Observation p))
    (a : Inspection), Linked derive bs xs → InlineEnrollment.Provided derive a.credentials xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z → Imports x bs →
    release plan files entries table fs x store ticks d plans s w bs xs a = some os →
    Result plan files reports ports entries table fs x store ticks d plans s w bs z os xs a

theorem verified (catalog : ImageCatalog.Catalog plan files reports)
    (snapshot : ImageEvidence.Accepted plan files x)
    (images : NativeImageReplay.At plan files reports ports entries table fs x)
    (wallets : NativeWalletCoverage.Checked entries table fs) :
    At plan files reports ports entries table fs x := by
  intro n p store ticks d plans s w bs z os xs a seen provided codec initial safe runs imports ok
  obtain ⟨gates,accepted⟩ := release_iff.mp ok
  have full := wallets d plans s w bs z os xs a seen provided codec initial safe runs accepted
  obtain ⟨localCheck,globalCheck⟩ := Bool.and_eq_true_iff.mp gates
  have series := NativeImageSeries.recover images seen codec initial safe runs
    full.signed.requests imports localCheck
  have each : ∀ i pre e post root op u v,
      NativeOperation.Receipt table fs d plans s bs xs os i pre e post root op u v →
      Receipt plan files reports ports entries table fs x store ticks d plans s bs xs a os
        i pre e post root op u v :=
    fun _ _ _ _ _ _ _ _ receipt => ⟨receipt,authenticate catalog snapshot codec
      full.signed.requests series globalCheck receipt⟩
  refine ⟨full,series,each,?_,?_,?_,?_⟩
  · intro i pre e post hit
    obtain ⟨root,op,u,v,h⟩ := full.signed.physical _ _ _ _ hit
    exact ⟨root,op,u,v,each _ _ _ _ _ _ _ _ h⟩
  · intro i root op row
    obtain ⟨pre,post,u,v,h⟩ := full.signed.journal _ _ _ row
    exact ⟨pre,post,u,v,each _ _ _ _ _ _ _ _ h⟩
  · intro wallet listed c need
    obtain ⟨pre,e,post,root,op,u,v,peak,h⟩ := full.signed.funding wallet listed c need
    exact ⟨pre,e,post,root,op,u,v,peak,each _ _ _ _ _ _ _ _ h⟩
  intro pre e post k cut guarded paid
  obtain ⟨wallet,h⟩ := full.every _ _ _ _ cut guarded paid
  obtain ⟨root,op,u,v,l,r,line,charged⟩ := h.proof
  exact ⟨wallet,root,op,u,v,l,r,h,line,charged,each _ _ _ _ _ _ _ _ line.signed⟩

end SoraSwap.NativeImageRelease
