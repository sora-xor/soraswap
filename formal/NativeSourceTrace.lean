/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourcePrivate
import NativeSharedOrder
import NativeOperationReplay

/-!
The same ordered principal operations are recovered from isolated
request inputs and from the relevant physical events of a native capture.
A cut counts relevant events, even inside a batch. Matches compares
visible specifications, supplies and amounts in the fixed layout.
The full native replay retains account events and zero-quantity events.
-/
namespace SoraSwap.NativeSourceTrace

open Iroha (AccountId LedgerEvent)
open NativeDisclosure (capture verifier)
open NativeContinuity (Window)
open NativeEffects (trace)
open NativeDirect (Row)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeScale (Layout Matches)
open NativePhysicalTrace (relevant)
open NativeOwnerRules (Encoding)
open NativeSlice (rows)
open NativeCompact (Record)
open MultiSigner (Directory Step invocations ledger)
open SignerTimeline (Population)
open SignerAudit (inputs)
open AssetAccess (Entry)
open AssetPath (Rule Site)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open CanonicalRequest (Bytes)
open SourcePrivate (View Exact collect)
open SourceReplay (requests)
open PostedHistory (Batch posted)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {network : Bytes} {users : Directory}
  {ρ : Resolution n} {word : Ticket → List Site} {window : Window n}
  {book : List (Approval n)} {chain : UInt16} {enc : Encoding}
  {protect : AccountId → Bool} {m : Layout n} {out : Record}
  {s t : Ledger.State n} {xs : List (Step p n)} {v : View n}
  {w z : Store} {cs : List Call} {rs : List Row} {limits : List (NativeShared.Limit n)}
  {bs : List (Batch n)} {pre post : List LedgerEvent}

structure Boundary (m : Layout n) (s t : Ledger.State n) (w z : Store)
    (bs : List (Batch n)) (pre post : List LedgerEvent)
    (u : Ledger.State n) (l : Iroha.Ledger) : Prop where
  prior : Iroha.replay pre w.numeric.ledger = .ok l
  remaining : Iroha.replay post l = .ok z.numeric.ledger
  count : (pre.filter relevant).length ≤ (bs.flatMap Batch.ops).length
  order : pre.filter relevant =
    ((bs.flatMap Batch.ops).take (pre.filter relevant).length).map m.event
  before : Ledger.run (fun _ _ => true) s
    ((bs.flatMap Batch.ops).take (pre.filter relevant).length) = some u
  after : Ledger.run (fun _ _ => true) u
    ((bs.flatMap Batch.ops).drop (pre.filter relevant).length) = some t
  matched : Matches m u l
  backing : Ledger.Backed s → Ledger.Backed u

theorem Boundary.unique {a b : Ledger.State n} {l f : Iroha.Ledger}
    (one : Boundary m s t w z bs pre post a l) (two : Boundary m s t w z bs pre post b f) :
    a = b ∧ l = f :=
  ⟨Option.some.inj (one.before.symm.trans two.before),Except.ok.inj (one.prior.symm.trans two.prior)⟩

structure Result (v : View n) (s : Ledger.State n) (xs : List (Step p n))
    (m : Layout n) (w z : Store) (out : Record) : Prop where
  batches : collect v (requests s xs) = some (posted s xs)
  ordered : ∀ bs, collect v (requests s xs) = some bs →
    (trace (rows out.groups)).filter relevant = (bs.flatMap Batch.ops).map m.event
  physical : Iroha.replay (trace (rows out.groups)) w.numeric.ledger = .ok z.numeric.ledger
  closing : Matches m (ledger s xs) z.numeric.ledger
  cuts : ∀ bs, collect v (requests s xs) = some bs →
    ∀ pre post, trace (rows out.groups) = pre ++ post →
      ∃ u l, Boundary m s (ledger s xs) w z bs pre post u l

theorem combine (source : Exact v s xs) (start : Matches m s w.numeric.ledger)
    (order : (trace (rows out.groups)).filter relevant =
      NativeScale.events m (AssetHistory.journal s (invocations xs)))
    (physical : Iroha.replay (trace (rows out.groups)) w.numeric.ledger = .ok z.numeric.ledger) :
    Result v s xs m w z out := by
  have paid : AssetReplay.replay s (AssetHistory.journal s (invocations xs)) = some (ledger s xs) := by
    have done := source.closing
    simp only [SourcePrivate.run,source.batches,Option.bind_eq_bind,Option.bind_some,
      SourceReplay.projection] at done
    exact done
  refine ⟨source.batches,?_,physical,NativeOperationReplay.aligned start order paid physical,?_⟩
  · intro batches got
    obtain rfl := Option.some.inj (source.batches.symm.trans got)
    rw [SourceReplay.projection]
    exact order
  intro batches got pre post split
  obtain rfl := Option.some.inj (source.batches.symm.trans got)
  obtain ⟨u,l,cut⟩ := NativeOperationReplay.cut start order paid physical split
  refine ⟨u,l,cut.prior,cut.remaining,?_,?_,?_,?_,cut.matched,cut.backing⟩
  · rw [SourceReplay.projection,List.length_map]
    exact cut.count
  · rw [SourceReplay.projection,← List.map_take]
    exact cut.order
  · rw [SourceReplay.projection,← List.map_take]
    exact cut.before
  · rw [SourceReplay.projection,← List.map_drop]
    exact cut.after

theorem verified (source : Exact v s xs) (checked : NativeCompact.Checked entries table)
    (start : Matches m s w.numeric.ledger) (safe : LedgerScale.Safe m.scale s)
    (budget : LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)))
    (exec : Chain w cs rs z)
    (made : NativeShared.audit table fs (AssetPath.internal table s (invocations xs)) (verifier p)
      network users ρ word window book chain enc protect m
      (capture s (inputs xs) protect w.numeric.ledger rs cs) = some out) :
    Result v s xs m w z out := by
  unfold NativeShared.audit NativeContinuity.audit NativeReview.audit at made
  dsimp only at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made <;> try contradiction
  obtain ⟨_,same,_,report,_⟩ := checked users s xs _ chain enc protect m w cs rs z out
    start safe budget exec (NativeSwapIntent.accepted.mp made).2
  apply combine source start
  · rw [same]
    exact report.order
  · rw [same]
    exact exec.history.segmented.replayed

theorem constrained (source : Exact v s xs) (checked : NativeCompact.Checked entries table)
    (start : Matches m s w.numeric.ledger) (safe : LedgerScale.Safe m.scale s)
    (budget : LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)))
    (exec : Chain w cs rs z)
    (made : NativeShared.constrained table fs (AssetPath.internal table s (invocations xs)) (verifier p)
      network users ρ word window book chain enc protect m limits
      (capture s (inputs xs) protect w.numeric.ledger rs cs) = some out) :
    Result v s xs m w z out := by
  unfold NativeShared.constrained at made
  split at made
  · exact verified source checked start safe budget exec made
  contradiction

end SoraSwap.NativeSourceTrace
