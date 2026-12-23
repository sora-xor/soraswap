/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammTrace

/-!
A trace records payments for one selected order. Its endpoints also satisfy
the accounting invariant for every other order, including never-used keys
and refunded rows. Reindexing keeps the calls and changes which amounts count.
-/
namespace SoraSwap.TwammPayments
open TickPublic (Accounted)

variable {n m : Nat} {s t : Book n m} {k : Fin m} {r p : Int}

theorem Step.reindex (step : Step k s t r p) (j : Fin m) :
    ∃ refund payout, Step j s t refund payout := by
  cases step with
  | quiet h => exact ⟨_, _, .quiet h⟩
  | tick h c => exact ⟨_, _, .tick h c⟩
  | schedule h => exact ⟨_, _, .schedule h⟩
  | close h => exact ⟨_, _, .close h⟩
  | claim h => exact ⟨_, _, .claim h⟩

theorem Trace.reindex (calls : Trace k s t r p) (j : Fin m) :
    ∃ refund payout, Trace j s t refund payout := by
  induction calls with
  | start => exact ⟨0, 0, .start⟩
  | next _ step ih =>
    obtain ⟨_, _, before⟩ := ih
    obtain ⟨_, _, last⟩ := step.reindex j
    exact ⟨_, _, .next before last⟩

theorem Step.accounted (step : Step k s t r p) (opening : Accounted s.toView) :
    Accounted t.toView := by
  have row (j : Fin m) :
      t.remaining j + t.input j ≤ t.placed j ∧ 0 ≤ t.input j ∧ t.claimed j ≤ t.output j ∧
      (0 < t.placed j → ∃ who, t.owner j = some who) := by
    obtain ⟨_, _, current⟩ := step.reindex j
    rcases current.change_or_schedule with change | ⟨_, _, who, _, _, _, start⟩
    · refine ⟨?_, Int.le_trans (opening.started j) change.forward.1,
        change.due (opening.entitled j), ?_⟩
      · rw [change.terms.2.1]
        have prior := opening.principal j
        have principal := change.principal
        have refund := change.positive.1
        omega
      · rw [change.owner, change.terms.2.1]
        exact opening.owned j
    · have reset := start.reset
      have deposit := start.funded
      have placed := start.placed.1
      exact ⟨by omega, by omega, by omega, fun _ => ⟨who, start.escrowed.2.1⟩⟩
  exact ⟨fun j => (row j).1, fun j => (row j).2.1, fun j => (row j).2.2.1,
    fun j => (row j).2.2.2⟩

theorem Trace.accounted (calls : Trace k s t r p) (opening : Accounted s.toView) :
    Accounted t.toView := by
  induction calls with
  | start => exact opening
  | next _ step ih => exact step.accounted ih

end SoraSwap.TwammPayments
