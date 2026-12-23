/- SPDX-License-Identifier: Apache-2.0 -/
import NativeRequest
import SoraSwap.ApprovalSites

/-! Recover the binding review at any selected interval of the concrete
signed history. The prefix uses the actual committed balances. -/
namespace SoraSwap.NativeOperationPaths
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
open NativeInlineRelease (scanned extra)
open NativeCredentialPrivacy (history unpack pack)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)}
  {pre post : List LedgerEvent} {e : LedgerEvent}
  {a : Inspection}

open NativeSeries (packets review)
open MultiSigner (ledger)
open NativeSeriesProof (approvals)

def Aligned (table : List Rule) (fs : List AssetBinding.Function)
    (s : Ledger.State n) (bs : List (Block p n)) :=
  ∀ left b right, bs = left ++ b :: right →
    (approvals (ledger s (steps left)) b).all
      (AssetAlignment.review b.scope.network b.scope.users AssetSignatures.all
        b.scope.resolve table fs b.scope.word) = true

theorem packet {b : Block p n} {o : Record} (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : review table fs d (b.packet table d s w) = some o) :
    (approvals s b).all (AssetAlignment.review b.scope.network b.scope.users AssetSignatures.all
      b.scope.resolve table fs b.scope.word) = true := by
  rw [Block.packet,NativeSeries.review_iff (cfg := NativeDisclosure.verifier p) codec] at ok
  have accepted := ok.2
  unfold NativeShared.constrained NativeShared.audit NativeContinuity.audit NativeReview.audit at accepted
  dsimp only at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  rename_i checked
  exact (Bool.and_eq_true_iff.mp checked).1

theorem every (codec : ∀ k, p.fields k = BodyCodec.decode)
    (accepted : (packets table d s w bs).mapM (review table fs d) = some os) :
    Aligned table fs s bs := by
  intro left b right split
  induction left generalizing s w bs os with
  | nil =>
    subst bs
    rw [List.nil_append,packets,List.mapM_cons] at accepted
    obtain ⟨o,ok,_⟩ := Option.bind_eq_some_iff.mp accepted
    exact packet codec ok
  | cons c left ih =>
    subst bs
    rw [List.cons_append,packets,List.mapM_cons] at accepted
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨_,later,_⟩ := Option.bind_eq_some_iff.mp rest
    rw [show steps (c :: left) = c.steps ++ steps left from rfl,SharedSeries.ledger_append]
    exact ih later rfl

theorem recover (seen : Linked derive bs xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : NativeRequest.release table fs d plans s w bs xs a = some os) :
    Aligned table fs s bs := by
  have pub := (NativeRequest.release_iff.mp ok).2
  have signedOK := NativeEdRelease.underlying pub
  have passed := (NativeEdVerify.output_iff.mp signedOK).2
  have out := ((NativePrivateHistory.output_iff seen).mp passed).2
  obtain ⟨nonempty,all,_⟩ := NativePortfolioProof.run_iff.mp (NativeCredentials.run_iff.mp out).2.2
  obtain ⟨plan,listed⟩ := List.exists_mem_of_ne_nil plans nonempty
  have success := all plan listed
  rw [NativePortfolio.one,NativeLabelIssuer.run_eq,Option.map_eq_some_iff] at success
  obtain ⟨recs,yes,_⟩ := success
  rw [← NativePortfolio.packet_eq bs d plan s w] at yes
  exact every codec (NativeSeries.audit_iff.mp yes).2.2

end SoraSwap.NativeOperationPaths
