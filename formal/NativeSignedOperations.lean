/- SPDX-License-Identifier: Apache-2.0 -/
import NativeOperationStates

/-! Bundle-wide correspondence between signed, compiled approvals, journal
positions and the original event stream. Nothing new is released. -/
namespace SoraSwap.NativeSignedOperations
open EdPublic (derive)
open PrivateHistory (Observation)
open NativeSeries (Settings Block Runs steps)
open NativePortfolio (Plan)
open NativePortfolioProof (events)
open NativeCompact (Record)
open NativeProgram (Store)
open NativePhysicalTrace (relevant)
open NativePrivateHistory (Linked)
open SignerTimeline (Population)
open MultiSigner (Step)
open AssetAccess (Entry)
open AssetPath (Rule)
open Iroha (LedgerEvent)

open NativePrivateRelease (Inspection)
open InlineEnrollment (Provided)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)}
  {pre post : List LedgerEvent} {e : LedgerEvent}
  {a : Inspection}

open NativeRequest (release)
open AssetSignatures (all)
open PostedLeg (log)
open NativeOperation (Receipt)
open NativeOperationAmounts (Order Reconciled)

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection) : Prop where
  requests : NativeRequest.Report entries table fs d plans s w bs z os xs a
  order : Order d s bs os
  states : NativeOperationStates.Checked table fs d plans s w bs z os xs
  count : ((events os).filter relevant).length = (log s (steps bs)).length
  physical : ∀ i pre e post, RetainedEvent.At relevant (events os) i pre e post →
    ∃ root op u v, Receipt table fs d plans s bs xs os i pre e post root op u v
  journal : ∀ (i : Nat) root op, (log s (steps bs))[i]? = some (root,op) →
    ∃ pre post u v, Receipt table fs d plans s bs xs os i pre (d.layout.event op) post root op u v
  funding : ∀ wallet ∈ plans, ∀ c, 0 < (NativeFundingPeak.summary d.layout os c).need →
    ∃ pre e post root op u v, NativeFundingPeak.Witness entries table fs (NativePortfolio.select d wallet)
      s w bs z os c pre e post ∧
      Receipt table fs d plans s bs xs os (pre.filter relevant).length pre e post root op u v
  cells : ∀ i pre e post root op u v,
    Receipt table fs d plans s bs xs os i pre e post root op u v →
    ∀ c, Reconciled d w z pre e post u v c

theorem strengthen (abi : AssetABI.Complete entries all) (cert : AssetBinding.Complete table all fs)
    (seen : Linked derive bs xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (prior : NativeRequest.Report entries table fs d plans s w bs z os xs a) :
    Report entries table fs d plans s w bs z os xs a := by
  have pass := NativeOperationPaths.recover seen codec prior.released
  obtain ⟨order,funding⟩ := NativeOperationOrder.recorded prior
  have physical : ∀ i pre e post, RetainedEvent.At relevant (events os) i pre e post →
      ∃ root op u v, Receipt table fs d plans s bs xs os i pre e post root op u v :=
    fun _ _ _ _ hit => NativeOperation.receipt abi cert pass hit (prior.every _ _ _ hit.cut hit.live)
  refine ⟨prior,order,NativeOperationStates.verified initial prior order,?_,physical,?_,?_,?_⟩
  · rw [order,NativeScale.events,List.length_map,List.length_map]
  · intro i entry op row
    obtain ⟨pre,post,pos⟩ := NativeOperationOrder.locate order row
    obtain ⟨f,q,u,v,proof⟩ := physical _ _ _ _ pos
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (proof.frames.row.symm.trans row))
    exact ⟨pre,post,u,v,proof⟩
  · intro wallet listed c need
    obtain ⟨l,g,r,peak,auth⟩ := prior.threshold wallet listed c need
    have hit : RetainedEvent.At relevant (events os) (l.filter relevant).length l g r :=
      ⟨peak.1.miss.cut,peak.2.1,rfl⟩
    obtain ⟨entry,o,u,v,proof⟩ := NativeOperation.receipt abi cert pass hit auth
    exact ⟨l,g,r,entry,o,u,v,peak,proof⟩
  · exact fun _ _ _ _ _ _ _ _ proof c =>
      NativeOperationAmounts.reconcile order initial proof c (funding c)

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection), Linked derive bs xs →
    Provided derive a.credentials xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    release table fs d plans s w bs xs a = some os →
    Report entries table fs d plans s w bs z os xs a

theorem verified (abi : AssetABI.Complete entries all) (cert : AssetBinding.Complete table all fs)
    (prior : NativeRequest.Checked entries table fs) : Checked entries table fs := by
  intro n p d plans s w bs z os xs a seen inputs codec initial safe runs ok
  exact strengthen abi cert seen codec initial
    (prior d plans s w bs z os xs a seen inputs codec initial safe runs ok)

end SoraSwap.NativeSignedOperations
