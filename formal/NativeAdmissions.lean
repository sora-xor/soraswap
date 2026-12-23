/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEffectCheck

/-!
Native account admission in complete ledger traces. Actual transfers and
mints require presence at their own positions. Principal replay separately
uses the union of the opening accounts and all successful admissions.
-/
namespace SoraSwap.NativeAdmissions

open Iroha (LedgerEvent AccountId replay)
open NativeScale (Layout Matches Ready events)
open NativeEffects (Segment trace principal)

variable {l u v : Iroha.Ledger} {a : AccountId} {e : LedgerEvent}
  {es pre post : List LedgerEvent} {n : Nat} {m : Layout n}

/-- Starting point for principal replay, with the original quantities. -/
def prepared (l : Iroha.Ledger) (es : List LedgerEvent) : Iroha.Ledger :=
  { l with account := fun a => l.account a || decide (.account a true ∈ es) }

theorem prepared_preserves {s : Ledger.State n} (start : Matches m s l)
    (es : List LedgerEvent) : Matches m s (prepared l es) :=
  ⟨start.spec, start.supply, start.balances⟩

/-- The presence check in the move and mint kernels also covers self-moves. -/
def recipient : LedgerEvent → Option AccountId
  | .move _ dst _ | .mint dst _ => some dst.account
  | _ => none

/-- Presence has a source with no intervening removal. -/
def Active (l : Iroha.Ledger) (pre : List LedgerEvent) (a : AccountId) : Prop :=
  (l.account a = true ∧ .account a false ∉ pre) ∨
    ∃ head tail, pre = head ++ .account a true :: tail ∧ .account a false ∉ tail

private theorem step (ok : e.apply l = .ok u) (present : u.account a = true) :
    e = .account a true ∨ l.account a = true ∧ e ≠ .account a false := by
  cases e with
  | account b p =>
    cases ok
    by_cases same : a = b
    · subst b
      simp at present
      exact .inl (by rw [present])
    · simp only [same, ite_false] at present
      exact .inr ⟨present, by simp [Ne.symm same]⟩
  | move =>
    obtain ⟨_,_,_,_,_,_,_,same,_⟩ := Iroha.Ledger.move_ok ok
    exact .inr ⟨same ▸ present, by simp⟩
  | mint =>
    obtain ⟨_,_,_,same,_⟩ := Iroha.Ledger.mint_ok ok
    exact .inr ⟨same ▸ present, by simp⟩
  | burn =>
    obtain ⟨_,_,_,_,_,same,_⟩ := Iroha.Ledger.burn_ok ok
    exact .inr ⟨same ▸ present, by simp⟩
  | relocate =>
    obtain ⟨_,_,_,_,_,same,_⟩ := Iroha.Ledger.relocate_ok ok
    exact .inr ⟨same ▸ present, by simp⟩
  | define | retire =>
    simp only [LedgerEvent.apply] at ok
    split at ok
    · contradiction
    · cases ok
      exact .inr ⟨present, by simp⟩

theorem active (ok : replay pre l = .ok u) (present : u.account a = true) :
    Active l pre a := by
  induction pre generalizing l with
  | nil => cases ok; exact .inl ⟨present, by simp⟩
  | cons x xs ih =>
    obtain ⟨_,first,rest⟩ := Iroha.replay_cons_ok ok
    rcases ih rest with ⟨alive,kept⟩ | ⟨head,tail,rfl,kept⟩
    · rcases step first alive with rfl | ⟨prior,ne⟩
      · exact .inr ⟨[],xs,rfl,kept⟩
      · exact .inl ⟨prior, by simp [Ne.symm ne, kept]⟩
    · exact .inr ⟨x :: head, tail, rfl, kept⟩

/-- Position-specific admission in the actual replay, independently of
    any later writes to the account or retirement of an asset. -/
theorem prior (ok : replay (pre ++ e :: post) l = .ok v) (target : recipient e = some a) :
    ∃ before after, replay pre l = .ok before ∧ e.apply before = .ok after ∧
      replay post after = .ok v ∧ before.account a = true ∧ Active l pre a := by
  rw [Iroha.replay_append] at ok
  cases cut : replay pre l with
  | error _ => rw [cut] at ok; contradiction
  | ok before =>
    rw [cut] at ok
    obtain ⟨after,here,rest⟩ := Iroha.replay_cons_ok ok
    have present : before.account a = true := by
      cases e <;> simp [recipient] at target
      · subst a
        exact (Iroha.Ledger.move_ok here).2.2.2.1
      · subst a
        exact (Iroha.Ledger.mint_ok here).1
    exact ⟨before,after,rfl,here,rest,present,active cut present⟩

theorem prepared_credit (ok : replay es l = .ok v) (seen : e ∈ es)
    (target : recipient e = some a) : (prepared l es).account a = true := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem seen
  obtain ⟨_,_,_,_,_,_,source⟩ := prior ok target
  simp only [prepared, Bool.or_eq_true, decide_eq_true_eq]
  rcases source with ⟨opened,_⟩ | ⟨head,tail,rfl,_⟩
  · exact .inl opened
  · exact .inr (List.mem_append_left _ (List.mem_append_right _ (.head _)))

/-- Principal replay can use all admitted recipients without a separate
    assumption that they were already present in the opening ledger. -/
theorem ready {rows : List Segment} {journal : AssetHistory.Journal n}
    (ok : replay (trace rows) l = .ok v) (ordered : events m journal = principal rows) :
    ∀ row ∈ journal, Ready m (prepared l (trace rows)) row.2 := by
  intro row mem
  have selected : m.event row.2 ∈ principal rows := by
    rw [← ordered]
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨row,mem,rfl⟩,rfl⟩
  obtain ⟨seg,seen,same⟩ := List.mem_map.mp selected
  have full : m.event row.2 ∈ trace rows := by
    rw [← same]
    exact List.mem_flatMap.mpr ⟨seg,seen,List.mem_append_right _ (.head _)⟩
  obtain ⟨entry,asset,action⟩ := row
  cases action with
  | transfer | mint => exact prepared_credit ok full rfl
  | registerOnce | burn => trivial

end SoraSwap.NativeAdmissions

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeAdmissions.prepared_preserves, `SoraSwap.NativeAdmissions.active,
      `SoraSwap.NativeAdmissions.prior, `SoraSwap.NativeAdmissions.prepared_credit,
      `SoraSwap.NativeAdmissions.ready] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked exact recipient admission before native credits and readiness for principal replay"
