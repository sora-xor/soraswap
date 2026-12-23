/- SPDX-License-Identifier: Apache-2.0 -/
import NativeShared
import SoraSwap.SiteJournal

/-!
A constrained audit preserves the order and boundaries of nonempty
principal batches, even across adjacent calls with identical payments.
The comparison concerns only the projected principal events.
-/
namespace SoraSwap.NativeBranchGroups
open Iroha (AccountId)
open NativeDisclosure (Receipt Verification capture)
open NativeSlice (orders translate)
open NativeShared (constrained Limit)
open NativeCompact (Record)
open NativeContinuity (Window)
open NativeScale (Layout)
open NativeOwnerRules (Encoding)
open MultiSigner (Directory Step)
open SignerTimeline (Population)
open SignerAudit (inputs)
open AssetPath (Rule Site)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open CanonicalRequest (Bytes)
open PostedHistory (posted Batch)

variable {n : Nat} {p : Population} {table : List Rule} {fs : List AssetBinding.Function}
  {host : Bool} {cfg : Verification} {network : Bytes} {users : Directory}
  {ρ : Resolution n} {word : Ticket → List Site} {window : Window n}
  {book : List (Approval n)} {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool}
  {m : Layout n} {limits : List (Limit n)} {out : Record}
  {s : Ledger.State n} {xs : List (Step p n)} {opening : Iroha.Ledger}
  {rs : List NativeDirect.Row} {cs : List NativeProgram.Call}

theorem translated {x : Receipt n}
    (made : constrained table fs host cfg network users ρ word window book chain enc protect m
      limits x = some out) :
    orders out.groups = translate m (NativePath.posted x.notices) := by
  unfold constrained NativeShared.audit NativeContinuity.audit NativeReview.audit at made
  dsimp only at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made <;> try contradiction
  exact (NativeCompact.contents (NativeSwapIntent.accepted.mp made).2).2.2.1

theorem nonempty {x : Receipt n}
    (made : constrained table fs host cfg network users ρ word window book chain enc protect m
      limits x = some out) :
    ∀ order ∈ orders out.groups, order.2 ≠ [] := by
  rw [translated made]
  intro order mem
  obtain ⟨y,hit,rfl⟩ := List.mem_map.mp mem
  exact fun eq => NativePath.posted_nonempty x.notices y hit (List.map_eq_nil_iff.mp eq)

theorem paired
    (made : constrained table fs host cfg network users ρ word window book chain enc protect m
      limits (capture s (inputs xs) protect opening rs cs) = some out) :
    orders out.groups = (EffectAudit.batches s (inputs xs)).map
      (fun x => (x.inv.entry,x.inv.ops.map m.event)) := by
  rw [translated made,NativePath.posted_payments]
  simp only [translate,capture,NativeInput.payments,List.map_map]
  rfl

theorem grouped
    (made : constrained table fs host cfg network users ρ word window book chain enc protect m
      limits (capture s (inputs xs) protect opening rs cs) = some out) :
    (orders out.groups).map Prod.snd = (SiteJournal.payments s xs).map (List.map m.event) := by
  simp only [paired made,SiteJournal.payments,posted,List.map_map]
  rfl

theorem named
    (made : constrained table fs host cfg network users ρ word window book chain enc protect m
      limits (capture s (inputs xs) protect opening rs cs) = some out) :
    (orders out.groups).map (fun x => x.1.name) = (posted s xs).map Batch.name := by
  simp only [paired made,posted,List.map_map]
  rfl

end SoraSwap.NativeBranchGroups
