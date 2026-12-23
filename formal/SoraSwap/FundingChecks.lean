/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingPassage
import SoraSwap.N3xIntentExamples

/-! Kernel evaluation across whole-token and sub-token boundaries.
Offsets are per cell in units of the ledger, including mint and burn. -/
namespace SoraSwap.FundingChecks
open Ledger (Op State Admit)
open FundingRoute (route root)
open FundingCausality (draw)
open FundingLedger (change)
open FundingPassage (inspect)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

def zero : State 3 := ⟨fun _ => .absent,fun _ => 0,fun _ _ => 0⟩
def grant : Admit 3 := fun _ _ => true
def steps : List (Op 3) := [
  ⟨7,.registerOnce⟩,⟨7,.mint 0 5⟩,⟨7,.transfer 0 1 4⟩,
  ⟨7,.transfer 1 1 2⟩,⟨7,.transfer 1 0 3⟩,⟨7,.burn 0 3⟩]
def closed := Ledger.commit grant zero steps

theorem settlement :
    Ledger.run grant zero steps = some closed ∧
    closed.supply 7 = 2 ∧ closed.balance 7 0 = 1 ∧ closed.balance 7 1 = 1 ∧
    closed.policy 7 = .closed ∧ (Ledger.run grant closed [⟨7,.mint 2 1⟩]).isSome = false := by
  refine ⟨rfl,?_⟩
  decide +kernel

-- The first two transferred units return to the back of the same queue.
-- The unspent fifth mint unit is first in line at account zero.
theorem roundTrip :
    route zero closed steps 7 (0,.row 1 4) = some (0,.row 5 0) ∧
    route zero closed steps 7 (0,.row 1 2) = some (0,.row 5 1) ∧
    root zero closed steps 7 (0,.row 5 2) = some (0,.row 1 3) ∧
    root zero closed steps 7 (1,.boundary 0) = some (0,.row 1 1) ∧
    inspect zero closed steps 7 (1,.row 3 0) (1,.row 3 0) =
      some ((0,.row 1 0),(0,.boundary 0)) ∧
    draw (change (.supply 7)) 0 steps 5 2 = some (.row 1 2) := by
  decide +kernel

theorem invalid :
    route zero closed steps 7 (0,.row 0 0) = none ∧
    route zero closed steps 7 (0,.row 1 5) = none ∧
    route zero closed steps 8 (0,.row 1 0) = none ∧
    root zero closed steps 7 (1,.row 5 0) = none ∧
    root zero closed steps 7 (0,.row 4 0) = none ∧
    inspect zero closed steps 7 (0,.row 2 1) (1,.row 2 2) = none ∧
    inspect zero closed steps 7 (0,.row 2 1) (1,.row 4 1) = none ∧
    root zero closed steps 7 (1,.boundary 1) = none := by
  decide +kernel

def short : List (Op 3) := [⟨7,.registerOnce⟩,⟨7,.transfer 0 0 1⟩,⟨7,.mint 0 5⟩]

theorem rollback :
    draw (change (.balance 7 0)) 0 short 1 0 = none ∧
    Ledger.run grant zero short = none ∧ Ledger.commit grant zero short = zero := by
  refine ⟨by decide +kernel,?_⟩
  exact FundingJournal.refused (op := ⟨7,.transfer 0 0 1⟩) (c := .balance 7 0)
    (i := 1) (k := 0) rfl (by decide) (by decide +kernel)

open N3xIntentExamples (opening paidLedger mintedPlan burnedPlan paidPlan units)
def hub := mintedPlan.ops ++ burnedPlan.ops ++ paidPlan.ops

theorem basket :
    route opening paidLedger hub 12 (0,.boundary (units 17 - 1)) =
      some (0,.boundary (units 17 - 1)) ∧
    route opening paidLedger hub 12 (0,.boundary (units 17)) = some (2,.boundary 0) ∧
    root opening paidLedger hub 12 (2,.boundary (units 3 - 1)) =
      some (0,.boundary (units 20 - 1)) ∧
    root opening paidLedger hub 13 (0,.row 4 (units 36 - 1)) =
      some (0,.row 3 (units 36 - 1)) := by
  decide +kernel

end SoraSwap.FundingChecks
