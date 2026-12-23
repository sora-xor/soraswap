/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmRefinement
import SoraSwap.FarmMonitorExamples

/-!
Exercise successful and rejected public calls directly through the operational
model. Quantities are synthetic integer mantissas. The two users and donor
share one asset with the farm treasury.
-/
namespace SoraSwap.FarmProgramExamples
open FarmPrecisionExamples
open FarmMonitorExamples (denied before syncAt)
open FarmProgram

def error : Outcome 4 → Option Failure
  | .accepted _ _ => none
  | .failed e => some e

def result : Outcome 4 → Option Nat
  | .accepted _ out => out
  | .failed _ => none

def unaligned := {venue with tick := 3, positive := by decide}
def late := request 8 2 (.unstake "alpha" 1)
def refused : FarmCalls.Request 4 := ⟨2,2,fun _ _ => false,.stake "new" 2⟩

theorem outcomes :
    result (invoke venue start (request 0 3 (.fundRewards 8))) = some 8 ∧
    result (invoke venue before (syncAt 1)) = some 0 ∧
    result (invoke venue before (syncAt 4)) = some 3 ∧
    result (invoke venue before (syncAt 100)) = some 7 ∧
    (commit venue before (syncAt 100)).farm.budget = 0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem guards :
    error (invoke venue before (request 1 1 (.claim "missing"))) = some .positionMissing ∧
    error (invoke venue before late) = some .stakerMismatch ∧
    error (invoke venue before (syncAt 0)) = some .slotRewind ∧
    error (invoke venue before (request 1 3 (.fundRewards 0))) = some .invalidRewardAmount ∧
    error (invoke venue before (request 1 1 (.stake "alpha" 0))) = some .invalidStakeAmount ∧
    error (invoke venue before (request 1 1 (.unstake "alpha" 2))) = some .insufficientStake ∧
    error (invoke venue before (request 1 1 (.claim "alpha"))) = some .noReward ∧
    error (invoke venue before (request 1 0 (.stake "new" 1))) = some .selfTransfer ∧
    error (invoke unaligned start (request 1 3 (.fundRewards 2))) = some .denied := by
  decide +kernel

/-- Stake synchronizes before checking ownership. Unstake checks it first. -/
theorem priority :
    invoke venue before (request 0 2 (.stake "alpha" 1)) = .failed .slotRewind ∧
    invoke venue before (request 0 2 (.unstake "alpha" 1)) = .failed .stakerMismatch := by
  exact ⟨rfl,rfl⟩

theorem rollbacks :
    invoke venue before denied = .failed .denied ∧
    invoke venue before refused = .failed .denied ∧
    run venue before [denied,refused] = before ∧
    FarmCalls.find "new" (commit venue before refused).positions = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem payments :
    (run venue start requests).payments.map (fun y => (y.method,y.amount)) =
      [(.fund,8),(.stake,1),(.stake,2),(.stake,2),(.stake,1),(.unstake,1),(.claim,1)] ∧
    (run venue start requests).ledger.balance 10 0 = 17 ∧
    run venue start requests = closing := by
  exact ⟨rfl,rfl,FarmRefinement.replay ⟨_,.start 0⟩ requests⟩

end SoraSwap.FarmProgramExamples
