/- SPDX-License-Identifier: Apache-2.0 -/
import NativePosting
import NativeHandlerSegments

/-!
Executable reconciliation of ordered principal events and separate limits
on every auxiliary debit. Handler provenance comes from a successful run.
The Boolean check alone does not authenticate an event list.
-/
namespace SoraSwap.NativeEffectCheck

open Iroha (AssetKey LedgerEvent replay touchedKeys)
open NativeEffects (Segment trace principal)
open NativePosting (mark full selected auxiliary)
open NativeHandlerSegments (Segmented)

variable {rows : List Segment} {l v : Iroha.Ledger}
  {expected : List LedgerEvent} {limit : AssetKey → Nat}

/-- The first unequal position, including an early end on either side. -/
def Difference (want got : List LedgerEvent) : Prop :=
  ∃ common a b, want = common ++ a ∧ got = common ++ b ∧ a.head? ≠ b.head?

theorem difference {want got : List LedgerEvent} : Difference want got ↔ want ≠ got := by
  constructor
  · rintro ⟨common,a,b,rfl,rfl,ne⟩ same
    exact ne (congrArg List.head? (List.append_cancel_left same))
  · induction want generalizing got with
    | nil =>
      cases got with
      | nil => exact fun ne => (ne rfl).elim
      | cons y ys => exact fun _ => ⟨[], [], y :: ys, rfl, rfl, by simp⟩
    | cons x xs ih =>
      intro ne
      cases got with
      | nil => exact ⟨[], x :: xs, [], rfl, rfl, by simp⟩
      | cons y ys =>
        by_cases same : x = y
        · subst y
          obtain ⟨pre, a, b, left, right, head⟩ := ih (got := ys) (by intro eq; rw [eq] at ne; contradiction)
          exact ⟨x :: pre, a, b, by rw [left]; rfl, by rw [right]; rfl, head⟩
        · exact ⟨[], x :: xs, y :: ys, rfl, rfl, by simp [same]⟩

theorem absent (l : Iroha.Ledger) (k : AssetKey) (xs : List NativePosting.Tagged)
    (unseen : k ∉ touchedKeys (full xs)) : auxiliary Native.debit k l xs = 0 := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,e⟩ := x
    change k ∉ touchedKeys (e :: full xs) at unseen
    simp only [touchedKeys, List.flatMap_cons, List.mem_append, not_or] at unseen
    have none : Native.debit l k e = 0 := by
      have h := unseen.1
      cases e <;> simp [LedgerEvent.touched, Native.debit] at h ⊢ <;> simp [h]
    cases step : e.apply l with
    | error _ => simp [auxiliary, step]
    | ok u => simp [auxiliary, step, none, ih u unseen.2]

def check (l : Iroha.Ledger) (rows : List Segment) (expected : List LedgerEvent)
    (limit : AssetKey → Nat) : Bool :=
  match replay (trace rows) l with
  | .error _ => false
  | .ok _ => decide (expected = principal rows) &&
    (touchedKeys (trace rows)).all fun k => decide (auxiliary Native.debit k l (mark rows) ≤ limit k)

theorem check_iff : check l rows expected limit = true ↔
    (∃ v, replay (trace rows) l = .ok v) ∧ expected = principal rows ∧
    ∀ k, auxiliary Native.debit k l (mark rows) ≤ limit k := by
  unfold check
  cases ok : replay (trace rows) l with
  | error err => simp
  | ok v =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨agree,safe⟩
      refine ⟨⟨v,rfl⟩,agree,?_⟩
      intro k
      by_cases touched : k ∈ touchedKeys (trace rows)
      · exact safe k touched
      · rw [absent l k (mark rows) (by rw [NativePosting.full_mark]; exact touched)]
        exact Nat.zero_le _
    · exact fun h => ⟨h.2.1, fun k _ => h.2.2 k⟩

def Rejected (l : Iroha.Ledger) (rows : List Segment) (expected : List LedgerEvent)
    (limit : AssetKey → Nat) : Prop :=
  Difference expected (principal rows) ∨
    ∃ k ∈ touchedKeys (trace rows), limit k < auxiliary Native.debit k l (mark rows)

theorem rejected_iff (run : Segmented l rows v) :
    check l rows expected limit = false ↔ Rejected l rows expected limit := by
  constructor
  · intro fail
    by_cases same : expected = principal rows
    · right
      apply Classical.byContradiction
      intro missing
      have ok : check l rows expected limit = true := by
        apply check_iff.mpr
        refine ⟨⟨v,run.replayed⟩,same,?_⟩
        intro k
        by_cases mem : k ∈ touchedKeys (trace rows)
        · exact Nat.le_of_not_gt (fun over => missing ⟨k,mem,over⟩)
        · rw [absent l k (mark rows) (by rw [NativePosting.full_mark]; exact mem)]
          exact Nat.zero_le _
      rw [ok] at fail
      contradiction
    · exact .inl (difference.mpr same)
  · intro bad
    cases ok : check l rows expected limit with
    | false => rfl
    | true =>
      obtain ⟨_,same,safe⟩ := check_iff.mp ok
      rcases bad with diff | ⟨k,_,over⟩
      · exact (difference.mp diff same).elim
      · exact (Nat.not_lt_of_le (safe k) over).elim

end SoraSwap.NativeEffectCheck

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeEffectCheck.difference, `SoraSwap.NativeEffectCheck.absent,
      `SoraSwap.NativeEffectCheck.check_iff, `SoraSwap.NativeEffectCheck.rejected_iff] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked ordered trace matching and separate debit limits for all keys"
