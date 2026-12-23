/- SPDX-License-Identifier: Apache-2.0 -/
import NativeScale

/-!
Measure each native account, asset definition and balance scope directly in
the Iroha replay. Both legs of a self-transfer count, even though it leaves
the balance unchanged. A debit must be affordable before its own credit.
-/
namespace SoraSwap.NativeWallet

open Iroha (AssetKey LedgerEvent replay)
open NativeScale (events Layout Receipt)
open AssetHistory (Journal journal total)

def principal : LedgerEvent → Prop
  | .move .. | .burn .. | .mint .. | .define .. => True
  | _ => False

def paid (k : AssetKey) : LedgerEvent → Nat
  | .move src _ q | .burn src q => if k = src then q else 0
  | _ => 0

def received (k : AssetKey) : LedgerEvent → Nat
  | .move _ dst q | .mint dst q => if k = dst then q else 0
  | _ => 0

def volume (f : LedgerEvent → Nat) (es : List LedgerEvent) := (es.map f).sum

variable {l u v : Iroha.Ledger} {e : LedgerEvent} {es pre post : List LedgerEvent}

/-- A successful native debit is funded before this event executes. -/
theorem one (ok : e.apply l = .ok v) (kind : principal e) (k : AssetKey) :
    paid k e ≤ l.amount k ∧ v.amount k + paid k e = l.amount k + received k e := by
  cases e with
  | move src dst q =>
    obtain ⟨_, enough, _, _, _, _, _, _, amounts⟩ := Iroha.Ledger.move_ok ok
    rw [amounts]
    by_cases same : src = dst
    · subst dst
      by_cases hs : k = src <;> simp [hs, paid, received, enough]
    · by_cases hs : k = src
      · subst k
        simp [same, paid, received, enough, Nat.sub_add_cancel]
      · by_cases ht : k = dst <;> simp [same, Ne.symm same, hs, ht, paid, received]
  | mint dst q =>
    obtain ⟨_, _, _, _, _, amounts⟩ := Iroha.Ledger.mint_ok ok
    rw [amounts]
    by_cases ht : k = dst <;> simp [ht, paid, received]
  | burn src q =>
    obtain ⟨enough, _, _, _, _, _, _, amounts⟩ := Iroha.Ledger.burn_ok ok
    rw [amounts]
    by_cases hs : k = src <;> simp [hs, paid, received, enough, Nat.sub_add_cancel]
  | define d s =>
    simp only [LedgerEvent.apply] at ok
    split at ok
    · contradiction
    · cases ok
      simp [Iroha.Ledger.amount, paid, received]
  | account | retire | relocate => contradiction

/-- For every key, independent of any mapping to the application. -/
theorem balance (ok : replay es l = .ok v) (only : ∀ x ∈ es, principal x) (k : AssetKey) :
    v.amount k + volume (paid k) es = l.amount k + volume (received k) es := by
  induction es generalizing l with
  | nil => cases ok; rfl
  | cons x xs ih =>
    obtain ⟨mid, step, rest⟩ := Iroha.replay_cons_ok ok
    have next := ih rest (fun y mem => only y (.tail _ mem))
    have here := (one step (only x (.head _)) k).2
    simp only [volume, List.map_cons, List.sum_cons] at next ⊢
    omega

/-- No later event, or credit from this same event, can fund this debit. -/
theorem funded (ok : replay (pre ++ e :: post) l = .ok v)
    (only : ∀ x ∈ pre ++ e :: post, principal x) (k : AssetKey) :
    volume (paid k) pre + paid k e ≤ l.amount k + volume (received k) pre := by
  rw [Iroha.replay_append] at ok
  cases cut : replay pre l with
  | error err => rw [cut] at ok; contradiction
  | ok mid =>
    rw [cut] at ok
    obtain ⟨_, here, _⟩ := Iroha.replay_cons_ok ok
    have before := balance cut (fun x mem => only x (List.mem_append_left _ mem)) k
    have funds := (one here (only e (List.mem_append_right _ (.head _))) k).1
    omega

variable {n : Nat} {m : Layout n}

theorem projected (m : Layout n) (rows : Journal n) :
    ∀ x ∈ events m rows, principal x := by
  intro x mem
  obtain ⟨⟨a, act⟩, _, rfl⟩ := List.mem_map.mp mem
  cases act <;> trivial

/-- Reconcile *gross* charges and credits separately, including loops and
    duplicate transfers. Net balance equality alone would be insufficient. -/
theorem volumes (m : Layout n) (rows : Journal n) (a : Ledger.Asset) (i : Fin n) :
    volume (paid (m.key a i)) (events m rows) = total a (Ledger.debit i) rows ∧
    volume (received (m.key a i)) (events m rows) = total a (Ledger.credit i) rows := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons row rest ih =>
    rcases row with ⟨entry, b, act⟩
    simp only [volume, events, total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih.1, ih.2]
    by_cases same : a = b <;> cases act <;>
      simp [Layout.event, paid, received, Ledger.debit, Ledger.credit, same, Ne.symm, eq_comm]

/-- Covers every native key and every position in the committed journal,
    including multiple events with identical fields. -/
structure Reconciled (m : Layout n) (rows : Journal n) (l v : Iroha.Ledger) : Prop where
  allKeys : ∀ k, v.amount k + volume (paid k) (events m rows) =
    l.amount k + volume (received k) (events m rows)
  before : ∀ pre e post, events m rows = pre ++ e :: post →
    ∀ k, volume (paid k) pre + paid k e ≤ l.amount k + volume (received k) pre
  charges : ∀ a i, volume (paid (m.key a i)) (events m rows) = total a (Ledger.debit i) rows
  credits : ∀ a i, volume (received (m.key a i)) (events m rows) = total a (Ledger.credit i) rows

theorem reconcile {rows : Journal n} (ok : replay (events m rows) l = .ok v) :
    Reconciled m rows l v := by
  have only := projected m rows
  refine ⟨balance ok only, ?_, fun a i => (volumes m rows a i).1, fun a i => (volumes m rows a i).2⟩
  intro pre e post cut
  rw [cut] at ok only
  exact funded ok only

open AssetTrace (Invocation Mapped)
open NativeScale (Matches Ready)
open LedgerScale (Safe Budget)
open ScaleHistory (planned)

def Checked (entries : List AssetAccess.Entry) : Prop :=
  ∀ {n : Nat} (m : Layout n) (s : Ledger.State n) (xs : List (Invocation n)) (l : Iroha.Ledger),
    Mapped entries xs → Matches m s l → Safe m.scale s → Budget m.scale s (planned xs) →
    (∀ row ∈ journal s xs, Ready m l row.2) →
    ∃ v, Receipt entries m s xs l v ∧ Reconciled m (journal s xs) l v

theorem verified {entries : List AssetAccess.Entry} (principalRun : NativeScale.Checked entries) :
    Checked entries := by
  intro n m s xs l mapped prior safe room ready
  obtain ⟨v, receipt⟩ := principalRun m s xs l mapped prior safe room ready
  exact ⟨v, receipt, reconcile receipt.replay⟩

end SoraSwap.NativeWallet

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeWallet.one, `SoraSwap.NativeWallet.balance,
      `SoraSwap.NativeWallet.funded, `SoraSwap.NativeWallet.volumes,
      `SoraSwap.NativeWallet.reconcile, `SoraSwap.NativeWallet.verified] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked gross debits, credits and prior funding for all native balance keys"
