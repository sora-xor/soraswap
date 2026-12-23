/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WalletRows

namespace SoraSwap.WalletRows.Examples
open FundingPlan (Flow total paid)

/-- The zero boundary records whether a statement was released. -/
theorem withheld (q : Nat) :
    answer none q 0 = none ∧ answer (some []) q 0 = some (q,0) ∧
    answer (some []) q 1 = none := by
  simp [answer,total,FundingPlan.empty,FundingPlan.close,paid]

/-- All three one-row balances close at seven. The spend distinguishes
    the two self-payments from one another and from a zero row. -/
theorem self :
    answer (some [⟨7,7⟩]) 7 1 = some (7,7) ∧
    answer (some [⟨2,2⟩]) 7 1 = some (7,2) ∧
    answer (some [⟨0,0⟩]) 7 1 = some (7,0) ∧
    answer (some [⟨7,7⟩]) 6 1 = none := by
  decide +kernel

def creditFirst : List Flow := [⟨0,7⟩,⟨7,0⟩]
def debitFirst : List Flow := [⟨7,0⟩,⟨0,7⟩]

/-- The closing balance and gross payment at the end do not encode order. -/
theorem order :
    answer (some creditFirst) 7 2 = some (7,7) ∧
    answer (some debitFirst) 7 2 = some (7,7) ∧
    answer (some creditFirst) 7 1 = some (14,0) ∧
    answer (some debitFirst) 7 1 = some (0,7) ∧
    answer (some creditFirst) 0 2 = some (0,7) ∧
    answer (some debitFirst) 0 2 = none := by
  decide +kernel

def repeated : List Flow := [⟨4,4⟩,⟨4,4⟩,⟨4,0⟩]

/-- Each self-payment funds the next debit. All three rows can be read
    with only four units despite twelve units of gross spend. -/
theorem reused :
    (total id repeated).need = 4 ∧ paid id repeated = 12 ∧
    answer (some repeated) 4 1 = some (4,4) ∧
    answer (some repeated) 4 2 = some (4,8) ∧
    answer (some repeated) 4 3 = some (0,12) ∧
    (List.range 4).map (recover (answer (some repeated) 4)) =
      [some ⟨4,4⟩,some ⟨4,4⟩,some ⟨4,0⟩,none] := by
  decide +kernel

/-- Omitting a zero row preserves the final numbers but moves the last
    supported boundary. -/
theorem omission :
    answer (some [⟨0,0⟩,⟨2,0⟩]) 2 2 = some (0,2) ∧
    answer (some [⟨2,0⟩]) 2 1 = some (0,2) ∧
    answer (some [⟨2,0⟩]) 2 2 = none := by
  decide +kernel

/-- A failed debit can hide a nonempty suffix at a single opening.
    Coverage in the fixed-opening equivalence is essential. -/
theorem unfunded (i : Nat) :
    answer (some [⟨2,0⟩,⟨1,1⟩]) 2 i = answer (some [⟨2,0⟩]) 2 i := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => decide +kernel
      | succ i => simp [answer]

end SoraSwap.WalletRows.Examples
