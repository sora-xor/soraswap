/- SPDX-License-Identifier: Apache-2.0 -/
import Lean
import Iroha.Core.Events
import SoraSwap.LedgerScale

/-!
Both ledgers express principal amounts in units of 10⁻²⁸. Connect the
full-scale bound to Iroha's own precision, representation and checked
arithmetic predicates, then discharge the numeric ledger operations.
Definition lookup, account existence, and funding are premises. These
lemmas concern ledger primitives, before any handler-specific policies.
-/
namespace SoraSwap.NativeQuantities

open LedgerScale
set_option exponentiation.threshold 512

variable {s x y : Nat} {spec : Iroha.NumericSpec}

/-- The digit guard is explicit because Iroha searches only scales 0 through 28. -/
theorem fitsAt_iff :
    AtScale s x ↔ s ≤ 28 ∧ Iroha.fitsAt x s = true := by
  by_cases digits : s ≤ 28
  · rw [atScale_iff (sc := fun _ => s) (a := 0) digits, and_iff_right digits]
    simp only [tick, limit, Iroha.fitsAt, Iroha.maxScale, Bool.and_eq_true,
      Nat.ble_eq, beq_iff_eq, Nat.dvd_iff_mod_eq_zero]
    unfold Iroha.maxMantissa
    rw [Nat.le_sub_one_iff_lt (Nat.pow_pos (by decide)),
      Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
  · exact ⟨fun h => False.elim (digits h.1), fun h => False.elim (digits h.1)⟩

/-- The host can also store quantities that fit only at a coarser scale. -/
theorem representable_iff (x : Nat) :
    Iroha.representable x = true ↔ ∃ s, AtScale s x := by
  unfold Iroha.representable
  simp only [List.any_eq_true, List.mem_range, Iroha.maxScale, Nat.lt_succ_iff, fitsAt_iff]

theorem host (ok : AtScale (spec.scale.getD 28) x) :
    Iroha.representable x = true ∧ spec.admits x = true := by
  refine ⟨(representable_iff x).mpr ⟨_, ok⟩, ?_⟩
  cases spec with
  | mk scale =>
    cases scale with
    | none => rfl
    | some => exact (Bool.and_eq_true_iff.mp (fitsAt_iff.mp ok).2).1

theorem sub (left : AtScale s x) (right : AtScale s y) : AtScale s (x - y) := by
  have criterion := fun z => atScale_iff (sc := fun _ => s) (a := 0) (x := z) left.1
  obtain ⟨aligned, bound⟩ := (criterion x).mp left
  exact (criterion _).mpr ⟨Nat.dvd_sub aligned ((criterion y).mp right).1,
    Nat.lt_of_le_of_lt (Nat.sub_le ..) bound⟩

private theorem difference (left : AtScale s x) (right : AtScale s y) (enough : y ≤ x) :
    Iroha.checkedSub x y = some (x - y) :=
  Iroha.checkedSub_eq_some.mpr ⟨enough, (representable_iff _).mpr ⟨_, sub left right⟩, rfl⟩

private theorem addition (sum : AtScale s (x + y)) :
    Iroha.checkedAdd x y = some (x + y) :=
  Iroha.checkedAdd_eq_some.mpr ⟨(representable_iff _).mpr ⟨_, sum⟩, rfl⟩

variable {l : Iroha.Ledger} {src dst : Iroha.AssetKey} {q : Nat}

private theorem present_balance (positive : 0 < q) (funded : q ≤ l.amount src) :
    l.bal src = some (l.amount src) := by
  cases h : l.bal src with
  | none =>
    simp [Iroha.Ledger.amount, h] at funded
    omega
  | some => simp [Iroha.Ledger.amount, h]

/-- When the keys coincide, the credit is applied to the debited balance.
    The initial balance plus the amount need never be representable. -/
theorem move (same : src.definition = dst.definition)
    (present : l.spec src.definition = some spec) (account : l.account dst.account = true)
    (positive : 0 < q) (funded : q ≤ l.amount src)
    (qty : AtScale (spec.scale.getD 28) q)
    (source : AtScale (spec.scale.getD 28) (l.amount src))
    (target : AtScale (spec.scale.getD 28) (l.amount dst))
    (sum : src ≠ dst → AtScale (spec.scale.getD 28) (l.amount dst + q)) :
    ∃ v, l.move src dst q = .ok v := by
  let base := if src = dst then l.amount src - q else l.amount dst
  have aligned : AtScale (spec.scale.getD 28) base := by
    unfold base
    split
    · exact sub source qty
    · exact target
  have final : AtScale (spec.scale.getD 28) (base + q) := by
    unfold base
    split
    · rwa [Nat.sub_add_cancel funded]
    · exact sum ‹src ≠ dst›
  have credit := (host aligned).2
  have result := addition final
  dsimp [base] at credit result
  unfold Iroha.Ledger.move
  simp only [show (src.definition ≠ dst.definition) = False from eq_false (not_not_intro same), ite_false]
  simp [present, (host qty).2, present_balance positive funded, (host source).2,
    difference source qty funded, account, credit, result]
  split <;> exact ⟨_, rfl⟩

theorem mint (present : l.spec dst.definition = some spec)
    (account : l.account dst.account = true) (qty : AtScale (spec.scale.getD 28) q)
    (target : AtScale (spec.scale.getD 28) (l.amount dst))
    (supply : AtScale (spec.scale.getD 28) (l.supply dst.definition))
    (sum : AtScale (spec.scale.getD 28) (l.amount dst + q))
    (total : AtScale (spec.scale.getD 28) (l.supply dst.definition + q)) :
    ∃ v, l.mint dst q = .ok v := by
  simp [Iroha.Ledger.mint, present, account, (host qty).2, (host target).2, (host supply).2,
    addition sum, addition total]

theorem burn (present : l.spec src.definition = some spec)
    (positive : 0 < q) (funded : q ≤ l.amount src) (enough : q ≤ l.supply src.definition)
    (qty : AtScale (spec.scale.getD 28) q)
    (source : AtScale (spec.scale.getD 28) (l.amount src))
    (supply : AtScale (spec.scale.getD 28) (l.supply src.definition)) :
    ∃ v, l.burn src q = .ok v := by
  simp [Iroha.Ledger.burn, present, (host qty).2, present_balance positive funded,
    (host source).2, difference source qty funded, (host supply).2, difference supply qty enough]

end SoraSwap.NativeQuantities

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeQuantities.fitsAt_iff, `SoraSwap.NativeQuantities.representable_iff,
      `SoraSwap.NativeQuantities.host, `SoraSwap.NativeQuantities.sub,
      `SoraSwap.NativeQuantities.move, `SoraSwap.NativeQuantities.mint,
      `SoraSwap.NativeQuantities.burn] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked quantity representation and native move, mint and burn arithmetic"
