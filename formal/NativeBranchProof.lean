/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBranchStatement

/-! Lift event partitioning, wallet consensus and physical cuts to
the generated bundle, preserving the original audit and key evidence. -/
namespace SoraSwap.NativeBranchProof
open NativeBranchStream (Certificate log flat)
open NativeBranchAttribution (length offsets)
open NativeBranchStatement (view Agrees)
open NativePhysicalTrace (relevant)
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

structure Result (d : Policy n) (window : Window n) (env : Inputs n) (s : Ledger.State n)
    (xs : List (Step p n)) (m : Layout n) (w z : Store) (out : Record)
    (limits : List (Limit n)) (tape code : List Nat) : Prop where
  original : NativeBranchReplay.Result d window env s xs m w z out limits tape
  certificate : Certificate env s xs m out tape code
  forced : code = [] ↔ ∀ hs,
    BranchPartition.Compatible m.event (forget env) (requests s xs) (flat out) hs → hs = payments s xs
  cuts : ∀ l r, xs = l ++ r →
    let ns := offsets m (forget env) (requests s xs) (log out) (requests s l).length
    length s l ∈ ns ∧
    (∀ k ∈ requests s l, SharedSafety.Protected xs k.1) ∧
    (∀ who asset value, view env s xs l m out who asset = some value ↔
      Agrees env s xs l m out who asset ∧
        value = ⟨actual s l who asset,(ledger s l).balance asset who⟩) ∧
    ∀ i, ns = [i] →
      (∀ who asset, view env s xs l m out who asset =
        some ⟨actual s l who asset,(ledger s l).balance asset who⟩) ∧
      ∀ front back, log out = front ++ back → (front.filter relevant).length = i →
        ∃ u, Iroha.replay front w.numeric.ledger = .ok u ∧
          Iroha.replay back u = .ok z.numeric.ledger ∧ Matches m (ledger s l) u ∧
          (Ledger.Backed s → Ledger.Backed (ledger s l)) ∧
          front.filter relevant = (payments s l).flatten.map m.event

theorem attach {d : Policy n} {env : Inputs n} {limits : List (Limit n)} {tape : List Nat}
    (base : NativeBranchReplay.Result d window env s xs m w z out limits tape) :
    ∃ code, Result d window env s xs m w z out limits tape code := by
  obtain ⟨code,h⟩ := NativeBranchStream.granted base
  refine ⟨code,base,h,h.noRanks,?_⟩
  intro l r cut ns
  refine ⟨NativeBranchAttribution.possible base cut,(base.cuts l r cut).1.key,
    fun _ _ _ => NativeBranchStatement.exact base cut,?_⟩
  exact fun _ fixed => ⟨fun _ _ => NativeBranchStatement.determined base cut fixed,
    (NativeBranchAttribution.unique base cut fixed).2⟩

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
      ∃ tape code, Result d window (evidence entries table fs d word window ticks) s xs m w z out limits tape code

theorem verified (base : NativeBranchReplay.Checked entries table fs) :
    Checked entries table fs := by
  intro n p network users ρ word window book s xs chain enc protect m w cs rs z out limits
    initial directory codec start safe budget exec made d ticks hooks
  obtain ⟨tape,checked⟩ := base network users ρ word window book s xs chain enc protect m w
    cs rs z out limits initial directory codec start safe budget exec made ticks hooks
  exact ⟨tape,attach checked⟩

end SoraSwap.NativeBranchProof

