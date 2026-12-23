/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSourceReplay
import NativeBranchBooks
import NativeBranchCapture

/-!
Extract a private receipt from a checked native interval, using the
same model, signing history, typed operations and physical store. Recover
each prefix without the path function or proposed payments. The proof
of origin still requires the complete native and application audits.
-/
namespace SoraSwap.NativeBranchReplay
open Iroha (AccountId)
open NativeDisclosure (capture verifier)
open NativeContinuity (Window)
open NativeDirect (Row)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeScale (Layout Matches)
open NativeOwnerRules (Encoding)
open NativeCompact (Record)
open NativeShared (audit)
open MultiSigner (Directory Step invocations)
open SignerTimeline (Population)
open SignerAudit (inputs)
open AssetAccess (Entry)
open AssetPath (Rule Site)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open CanonicalRequest (Bytes)
open PostedHistory (Policy posted)
open SourceBatch (Inputs Tick)
open SharedSafety (Coherent)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {network : Bytes} {users : Directory}
  {ρ : Resolution n} {word : Ticket → List Site} {window : Window n}
  {book : List (Approval n)} {chain : UInt16} {enc : Encoding}
  {protect : AccountId → Bool} {m : Layout n} {out : Record}
  {s : Ledger.State n} {xs : List (Step p n)}
  {w z : Store} {cs : List Call} {rs : List Row}
open NativeSourceReview (policy evidence)
open NativeShared (constrained Limit)
open NativeContinuity (Continuous)


open SiteCandidates (forget)
open BranchTape (read replay)
open BranchArchive (Recorded width)
open NativeBranchCapture (extract Aligned)
open SourceReplay (requests)
open SiteJournal (payments)
open SourceStatement (actual)
open MultiSigner (ledger)
open NativeBranchBooks (Eligible)
open SourceAudit (Reviewed)

structure Ready (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop where
  direct : BranchDirect.Ready entries table fs
  abi : AssetABI.Complete entries AssetSignatures.all
  bindings : AssetBinding.Complete table AssetSignatures.all fs
  amounts : AmountBindingCoverage.Checked table AssetSignatures.all fs

theorem reviewed (ready : Ready entries table fs) {host : Bool} {opening : Iroha.Ledger}
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (made : audit table fs host (verifier p) network users ρ word window book chain enc protect m
      (capture s (inputs xs) protect opening rs cs) = some out)
    (ticks : Ticket → Option (Tick n))
    (hooks : (posted s xs).all (HookEvidence.check (policy network users ρ book s xs) ticks) = true) :
    Reviewed (policy network users ρ book s xs)
      ⟨entries,table,fs,word,window.venue,window.basket⟩ ticks s xs := by
  let d := policy network users ρ book s xs
  have accepted : SharedSafety.accept users s xs (WriterAudit.permits d) = true :=
    NativeSourceReview.unrestricted (NativeShared.accepted made)
  unfold audit NativeContinuity.audit NativeReview.audit at made
  dsimp only at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made <;> try contradiction
  rename_i reviews
  obtain ⟨aligned,hubs⟩ := Bool.and_eq_true_iff.mp reviews
  exact ⟨⟨ready.abi,ready.bindings,ready.amounts,aligned,(NativeSwapIntent.accepted.mp made).1,hubs⟩,
    (Bool.and_eq_true_iff.mp accepted).2,codec,hooks⟩

theorem fromOpening {model : WriterAmounts.Model n} {ticks : Ticket → Option (Tick n)}
    {d : Policy n} (ready : BranchDirect.Ready model.entries model.table model.functions)
    (ok : Reviewed d model ticks s xs) (continuity : Continuous d window s xs) :
    NativeBranchBooks.payments window (forget (SourceAudit.fromModel d model ticks)) (requests s xs) =
      some (payments s xs) ↔ Eligible window (posted s xs) := by
  refine ⟨?_,NativeBranchBooks.recovered ready ok continuity⟩
  intro paid
  cases window <;> try trivial
  have compatible := (BranchHistory.batch_iff ready ok (fs := fun _ => none)).mp paid
  intro b hit
  obtain ⟨_,_,valid⟩ := compatible b hit
  exact valid

structure Prefix (env : Inputs n) (s : Ledger.State n) (xs l : List (Step p n)) (code : List Nat) : Prop where
  paid : BranchArchive.Result env s l code
  key : ∀ k ∈ requests s l, SharedSafety.Protected xs k.1
  totals : ∀ f w a, BranchReader.statement (forget env) f w a (s.balance a w) (requests s l) code =
    some ⟨actual s l w a,(ledger s l).balance a w⟩

structure Result (d : Policy n) (window : Window n) (env : Inputs n)
    (s : Ledger.State n) (xs : List (Step p n)) (m : Layout n)
    (w z : Store) (out : Record) (limits : List (Limit n)) (tape : List Nat) : Prop where
  original : ∀ f, NativeSourceReplay.Result d window (SourcePrivate.isolate env f) s xs m w z out limits
  aligned : Aligned m out s xs
  extracted : extract m (forget env) (requests s xs) out = some tape
  exact : BranchArchive.Result env s xs tape
  books : NativeBranchBooks.payments window (forget env) (requests s xs) = some (payments s xs) ↔
    Eligible window (posted s xs)
  cuts : ∀ l r, xs = l ++ r →
    let count := width (forget env) (requests s l)
    Prefix env s xs l (tape.take count) ∧
      replay (forget env) (ledger s l) (requests (ledger s l) r) (tape.drop count) =
        some (payments (ledger s l) r,ledger s xs)

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (network : Bytes) (users : Directory) (ρ : Resolution n)
    (word : Ticket → List Site) (window : Window n) (book : List (Approval n))
    (s : Ledger.State n) (xs : List (Step p n)) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (w : Store) (cs : List Call) (rs : List Row)
    (z : Store) (out : Record) (limits : List (Limit n)),
    window.initial s → Coherent (MultiSigner.events xs) →
    (∀ k, p.fields k = BodyCodec.decode) →
    Matches m s w.numeric.ledger → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs z →
    constrained table fs (AssetPath.internal table s (invocations xs)) (verifier p)
      network users ρ word window book chain enc protect m limits
      (capture s (inputs xs) protect w.numeric.ledger rs cs) = some out →
    let d := policy network users ρ book s xs
    ∀ ticks, (posted s xs).all (HookEvidence.check d ticks) = true →
      ∃ tape, Result d window (evidence entries table fs d word window ticks) s xs m w z out limits tape

theorem suffix {env : Inputs n} {l r : List (Step p n)} (cut : xs = l ++ r)
    (full : SourceReplay.Rebuilt env s xs) (first : SourceReplay.Rebuilt env s l) :
    SiteReplay.applyBatch (ledger s l) (payments (ledger s l) r).flatten = some (ledger s xs) := by
  have left := (SiteJournal.member first).2
  have all := (SiteJournal.member full).2
  have parts : payments s xs = payments s l ++ payments (ledger s l) r := by
    rw [cut,payments,PostedHistory.append,List.map_append]; rfl
  rw [parts,List.flatten_append,SiteReplay.append,left] at all
  exact all

theorem verified (ready : Ready entries table fs)
    (base : NativeSourceReplay.Checked entries table fs) : Checked entries table fs := by
  intro n p network users ρ word window book s xs chain enc protect m w cs rs z out limits
    initial directory codec start safe budget exec made d ticks hooks
  let env := evidence entries table fs d word window ticks
  have original := base network users ρ word window book s xs chain enc protect m w cs rs z out limits
    initial directory codec start safe budget exec made ticks hooks
  let fallback : RequestBook.Ticket → SourceScope.Defaults n := fun k =>
    let t : Ticket := ⟨k.1,k.2,"","","",⟨"",[]⟩,[]⟩
    ⟨window.venue t,window.basket t⟩
  have aligned : Aligned m out s xs := NativeBranchGroups.grouped made
  have audited := made
  unfold constrained at audited
  split at audited <;> try contradiction
  have ok := reviewed ready codec audited ticks hooks
  have full : SourceCertificate.Result env s xs := SourceCertificate.result ok
  obtain ⟨tape,issued⟩ := NativeBranchCapture.exists_code aligned full.exact
  have record : Recorded env s xs tape := (NativeBranchCapture.exact aligned).mp issued
  refine ⟨tape,original,aligned,issued,BranchArchive.result ready.direct full record,
    fromOpening ready.direct ok (original fallback).continuous,?_⟩
  intro l r split
  have prior : SourceCertificate.Result env s l := SourceCertificate.result (ok.before split)
  obtain ⟨before,after⟩ := BranchArchive.prefixRead record prior.exact split
  have left := BranchArchive.result ready.direct prior before
  refine ⟨⟨left,fun _ mem => ((original fallback).verified l r split).secret mem,?_⟩,
    BranchTape.replay_iff.mpr ⟨after,suffix split full.exact prior.exact⟩⟩
  intro f i a
  rw [BranchReader.equivalent ready.direct.counts]
  exact left.wallet i a

end SoraSwap.NativeBranchReplay
