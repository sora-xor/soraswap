/- SPDX-License-Identifier: Apache-2.0 -/
import NativeShared
import SoraSwap.SourceProtection

/-!
Extract the application-level reviews from a successful native audit.
The owner check is a restriction of the same typed permits. The proof
only uses the implication from the stronger check to the weaker one.
-/
namespace SoraSwap.NativeSourceReview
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

def policy (network : Bytes) (users : Directory) (ρ : Resolution n)
    (book : List (Approval n)) (s : Ledger.State n) (xs : List (Step p n)) : Policy n :=
  ⟨network,users,ρ,NativeIntentFocus.select (NativeInput.capture s (inputs xs)) book⟩

def evidence (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Policy n) (word : Ticket → List Site) (window : Window n)
    (ticks : Ticket → Option (Tick n)) : Inputs n :=
  SourceAudit.fromModel d ⟨entries,table,fs,word,window.venue,window.basket⟩ ticks

theorem unrestricted {allow : EffectAudit.Permits n}
    (ok : SharedSafety.accept users s xs (NativeDisclosure.restrict (verifier p)
      chain enc protect m allow) = true) :
    SharedSafety.accept users s xs allow = true := by
  rw [NativeDisclosure.restriction] at ok
  simp only [SharedSafety.accept,EffectAudit.accept,EffectAudit.replay,Bool.and_eq_true,
    List.all_eq_true] at ok ⊢
  refine ⟨ok.1,ok.2.1,?_⟩
  intro x hit
  have pass := ok.2.2 x hit
  cases tag : x.tag with
  | none => simp [EffectAudit.permitted,tag] at pass
  | some pair =>
    obtain ⟨k,q⟩ := pair
    simp only [EffectAudit.permitted,tag,Bool.and_eq_true,decide_eq_true_eq] at pass ⊢
    exact ⟨pass.1,(NativeOwnerRules.restrict_iff.mp pass.2).1⟩

theorem protectedPrefix {host : Bool} {opening : Iroha.Ledger}
    (checked : SourceProtection.Checked entries table fs)
    (directory : Coherent (MultiSigner.events xs))
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (made : audit table fs host (verifier p) network users ρ word window book chain enc protect m
      (capture s (inputs xs) protect opening rs cs) = some out)
    (ticks : Ticket → Option (Tick n))
    (hooks : (posted s xs).all (HookEvidence.check (policy network users ρ book s xs) ticks) = true) :
    ∀ l r, xs = l ++ r → ∀ f,
      SourceProtection.Protected (SourcePrivate.isolate
        (evidence entries table fs (policy network users ρ book s xs) word window ticks) f) s xs l := by
  let d := policy network users ρ book s xs
  have accepted : SharedSafety.accept users s xs (WriterAudit.permits d) = true :=
    unrestricted (NativeShared.accepted made)
  unfold audit NativeContinuity.audit NativeReview.audit at made
  dsimp only at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made <;> try contradiction
  rename_i reviews
  obtain ⟨aligned,hubs⟩ := Bool.and_eq_true_iff.mp reviews
  have swaps := (NativeSwapIntent.accepted.mp made).1
  exact checked d word window.venue window.basket ticks s xs aligned swaps hubs hooks
    directory accepted codec

end SoraSwap.NativeSourceReview
