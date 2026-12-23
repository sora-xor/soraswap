/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSourceReview
import NativeSourceTrace

/-!
One constrained native audit supplies both the private application
replay and the physical event order. Tick captures must still agree with
the posted evidence. The capture, initial conditions, layout, owner
policy and bounds carry the same trust assumptions as the native audit.
-/
namespace SoraSwap.NativeSourceReplay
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

structure Result (d : Policy n) (window : Window n) (v : SourcePrivate.View n)
    (s : Ledger.State n) (xs : List (Step p n)) (m : Layout n)
    (w z : Store) (out : Record) (limits : List (Limit n)) : Prop where
  continuous : Continuous d window s xs
  limitsMet : ∀ limit ∈ limits, NativeShared.Bounded s xs limit
  verified : ∀ l r, xs = l ++ r → SourceProtection.Protected v s xs l
  physical : NativeSourceTrace.Result v s xs m w z out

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
      ∀ f, Result d window
        (SourcePrivate.isolate (evidence entries table fs d word window ticks) f) s xs m w z out limits

theorem verified (compact : NativeCompact.Checked entries table)
    (native : NativeShared.Checked entries table fs)
    (app : SourceProtection.Checked entries table fs) : Checked entries table fs := by
  intro n p network users ρ word window book s xs chain enc protect m w cs rs z out limits
    initial directory codec start safe budget exec made d ticks hooks f
  obtain ⟨continuous,_,_,_,bounds,_⟩ :=
    native network users ρ word window book s xs chain enc protect m w cs rs z out limits
      initial directory codec start safe budget exec made
  have accepted := made
  unfold constrained at accepted
  split at accepted <;> try contradiction
  have cuts := NativeSourceReview.protectedPrefix app directory codec accepted ticks hooks
  have result := cuts xs [] (List.append_nil _).symm f
  exact ⟨continuous,bounds,fun l r split => cuts l r split f,
    NativeSourceTrace.constrained result.localReplay compact start safe budget exec made⟩

end SoraSwap.NativeSourceReplay
