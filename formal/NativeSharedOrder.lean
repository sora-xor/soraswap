/- SPDX-License-Identifier: Apache-2.0 -/
import NativeShared

/-!
The constrained audit preserves the order of the whole committed journal,
including the empty case. Every cut through the physical trace has a gross
debit bounded by that journal, even if the cut falls inside a batch.
-/
namespace SoraSwap.NativeSharedOrder

open Iroha (AccountId AssetKey LedgerEvent)
open NativeDisclosure (capture verifier)
open NativeContinuity (Window)
open NativeEffects (trace)
open NativeDirect (Row)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeScale (Layout Matches events)
open NativePhysicalTrace (relevant)
open NativeOwnerRules (Encoding)
open NativeSlice (rows)
open NativeCompact (Record)
open NativeShared (constrained Limit)
open NativeWallet (volume paid)
open MultiSigner (Directory Step invocations)
open SignerTimeline (Population)
open SignerAudit (inputs)
open AssetAccess (Entry)
open AssetPath (Rule Site)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open CanonicalRequest (Bytes)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {network : Bytes} {users : Directory}
  {ρ : Resolution n} {word : Ticket → List Site} {window : Window n}
  {book : List (Approval n)} {chain : UInt16} {enc : Encoding}
  {protect : AccountId → Bool} {m : Layout n} {out : Record}
  {s : Ledger.State n} {xs : List (Step p n)}
  {w z : Store} {cs : List Call} {rs : List Row} {limits : List (Limit n)}

theorem order (checked : NativeCompact.Checked entries table)
    (start : Matches m s w.numeric.ledger) (safe : LedgerScale.Safe m.scale s)
    (budget : LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)))
    (exec : Chain w cs rs z)
    (made : constrained table fs (AssetPath.internal table s (invocations xs)) (verifier p)
      network users ρ word window book chain enc protect m limits
      (capture s (inputs xs) protect w.numeric.ledger rs cs) = some out) :
    (trace (rows out.groups)).filter relevant = events m (AssetHistory.journal s (invocations xs)) := by
  unfold constrained NativeShared.audit NativeContinuity.audit NativeReview.audit at made
  dsimp only at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made <;> try contradiction
  obtain ⟨_,same,_,report,_⟩ := checked users s xs _ chain enc protect m w cs rs z out
    start safe budget exec (NativeSwapIntent.accepted.mp made).2
  rw [same]
  exact report.order

theorem ignored (k : AssetKey) {e : LedgerEvent} (skip : relevant e = false) :
    paid k e = 0 := by
  cases e <;> simp [paid,relevant] at skip ⊢
  all_goals simp [skip]

theorem paid_filter (k : AssetKey) (es : List LedgerEvent) :
    volume (paid k) (es.filter relevant) = volume (paid k) es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    unfold volume at ih ⊢
    cases keep : relevant e with
    | true => simp [keep,ih]
    | false => simp [keep,ih,ignored k keep]

variable {es pre post : List LedgerEvent} {e : LedgerEvent}

theorem paid_prefix (k : AssetKey) (cut : es = pre ++ post) :
    volume (paid k) pre ≤ volume (paid k) (es.filter relevant) := by
  rw [paid_filter,cut]
  simp [volume,List.sum_append]

theorem filtered_prefix (k : AssetKey) (cut : es = pre ++ post) :
    volume (paid k) (pre.filter relevant) ≤ volume (paid k) (es.filter relevant) := by
  rw [paid_filter]
  exact paid_prefix k cut

theorem paid_cut (k : AssetKey) (cut : es = pre ++ e :: post) :
    volume (paid k) pre + paid k e ≤ volume (paid k) (es.filter relevant) := by
  rw [paid_filter,cut]
  simp [volume,List.sum_append,← Nat.add_assoc]

theorem filtered_cut (k : AssetKey) (cut : es = pre ++ e :: post) :
    volume (paid k) (pre.filter relevant) + paid k e ≤ volume (paid k) (es.filter relevant) := by
  rw [paid_filter]
  exact paid_cut k cut

end SoraSwap.NativeSharedOrder
