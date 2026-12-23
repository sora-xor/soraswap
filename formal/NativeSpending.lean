/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWallet
import SoraSwap.SpendAudit

/-!
Apply the signed spending audit to exact native balance keys. A transfer
to the same key has two native legs and consumes no spending allowance.
An offsetting credit in a different instruction never cancels a charge.
Use the same ordered journal, from one kernel environment.
-/
namespace SoraSwap.NativeSpending
open Ledger (State Asset)
open Iroha (AssetKey LedgerEvent)
open NativeScale (Layout Matches Ready Receipt events)
open NativeWallet (volume paid received)
open AssetHistory (journal)
open MultiSigner (Step Directory invocations)
open JointBudget (Books Limits spend allowance)
open SignerTimeline (Population)
open SignerAudit (inputs)

variable {n : Nat} {p : Population} {s : State n} {xs : List (Step p n)}
  {m : Layout n} {l v : Iroha.Ledger} {users : Directory}
  {keys : List Nat} {a : Asset} {i : Fin n} {book : Books} {limit : Limits}

/-- Subtract only the opposite leg of this very same instruction. -/
def outgoing (k : AssetKey) (e : LedgerEvent) := paid k e - received k e
def incoming (k : AssetKey) (e : LedgerEvent) := received k e - paid k e
def selfAmount (k : AssetKey) (e : LedgerEvent) := min (paid k e) (received k e)

theorem split (es : List LedgerEvent) (k : AssetKey) :
    volume (paid k) es = volume (outgoing k) es + volume (selfAmount k) es ∧
    volume (received k) es = volume (incoming k) es + volume (selfAmount k) es := by
  induction es with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    simp only [volume, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih.1, ih.2]
    unfold outgoing incoming selfAmount
    omega

private theorem receipts (m : Layout n) (a : Asset) (i : Fin n) (rows : List (MultiSigner.Row n)) :
    volume (incoming (m.key a i)) (events m (rows.map MultiSigner.Row.drop)) =
    JointBudget.incoming a i rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have one := NativeWallet.volumes m [row.drop] a i
    simp only [volume, NativeScale.events, AssetHistory.total, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil, Nat.add_zero] at one
    simp only [volume, NativeScale.events, JointBudget.incoming, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, incoming, one.1, one.2]
    by_cases same : row.op.asset = a <;>
      simp [SignedHistory.movement, MultiSigner.Row.project, MultiSigner.Row.drop, same]

/-- State the limit on native events, including cuts *inside* a committed
    invocation. The full audit evidence includes origin and exposure checks
    for each selected key, and disallows charges from unselected keys. -/
structure Bounded (users : Directory) (keys : List Nat) (a : Asset) (i : Fin n)
    (s : State n) (xs : List (Step p n)) (limit : Limits) (book : Books)
    (k : AssetKey) (es : List LedgerEvent) : Prop where
  evidence : SpendAudit.Covered users keys a i s xs limit book
  charged : volume (outgoing k) es = (keys.map (spend a i s xs)).sum
  gross : volume (paid k) es = (keys.map (spend a i s xs)).sum + volume (selfAmount k) es
  cap : ∀ before after, es = before ++ after →
    volume (outgoing k) before ≤ (keys.map (allowance limit book)).sum

theorem bounded (prior : Matches m s l)
    (final : Matches m (MultiSigner.ledger s xs) v)
    (replayed : Iroha.replay (events m (journal s (invocations xs))) l = .ok v)
    (audit : SpendAudit.Covered users keys a i s xs limit book) :
    Bounded users keys a i s xs limit book (m.key a i) (events m (journal s (invocations xs))) := by
  let es := events m (journal s (invocations xs))
  let k := m.key a i
  have native := (NativeWallet.reconcile replayed).allKeys (m.key a i)
  have amounts := split es k
  have receivedTotal : volume (incoming k) es = JointBudget.incoming a i (MultiSigner.journal s xs) := by
    unfold es k
    rw [← MultiSigner.forget]
    exact receipts ..
  rw [final.balances, prior.balances, amounts.1, amounts.2, receivedTotal] at native
  have tot := audit.total
  have flow := audit.exactFlow
  have charge : volume (outgoing k) es = (keys.map (spend a i s xs)).sum := by omega
  refine ⟨audit, charge, amounts.1.trans (congrArg (· + _) charge), ?_⟩
  intro before after cut
  change es = _ at cut
  have bound : volume (outgoing k) es ≤ (keys.map (allowance limit book)).sum := by omega
  rw [cut, volume, List.map_append, List.sum_append] at bound
  exact Nat.le_trans (Nat.le_add_right _ _) bound

def Checked (entries : List AssetAccess.Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (keys : List Nat) (a : Asset) (i : Fin n)
    (s : State n) (xs : List (Step p n)) (limit : Limits) (book : Books)
    (m : Layout n) (l : Iroha.Ledger),
    AssetTrace.Mapped entries (invocations xs) →
    SpendAudit.replay p.sha p.fields users keys a i s (inputs xs) limit book = true →
    Matches m s l → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    (∀ row ∈ journal s (invocations xs), Ready m l row.2) →
    ∃ v, Receipt entries m s (invocations xs) l v ∧
      Bounded users keys a i s xs limit book (m.key a i) (events m (journal s (invocations xs)))

theorem verified {entries : List AssetAccess.Entry} (pass : AssetAccess.approved entries) :
    Checked entries := by
  intro n p users keys a i s xs limit book m l mapped replayed start safe room ready
  obtain ⟨v, receipt⟩ := NativeScale.verified pass m s (invocations xs) l mapped start safe room ready
  rw [SpendAudit.replay_eq] at replayed
  exact ⟨v, receipt, bounded start receipt.result receipt.replay (SpendAudit.sound replayed)⟩

end SoraSwap.NativeSpending

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeSpending.split, `SoraSwap.NativeSpending.bounded,
      `SoraSwap.NativeSpending.verified] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked request spending limits at every native event prefix"
