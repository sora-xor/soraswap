/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmClock
import SoraSwap.FarmPrecisionExamples

namespace SoraSwap.FarmClockExamples
open FarmCalls
open FarmPrecision (Covered)
open FarmPrecisionExamples (request opening venue setup requests closing)

/-- The absolute height exceeds the scale by three orders of magnitude. -/
def launch := 1000000000000

def late (r : Request 4) : Request 4 := {r with height := launch + r.height}

def batch := requests.map late ++ [request 1 1 (.stake "rewind" 2)]

def finalState := run venue (initial opening launch) batch

theorem shift :
    finalState.farm.slot = launch + 4 ∧ finalState.positions.length = 2 ∧
    finalState.farm.index.remainder = closing.farm.index.remainder ∧
    finalState.ledger.balance 10 0 = 17 ∧ FarmClock.span launch finalState = 3 ∧
    FarmWindow.ceiling finalState = 3 := by
  decide +kernel

theorem every_prefix (left right : List (Request 4)) (splitAt : batch = left ++ right) :
    Covered venue opening (run venue (initial opening launch) left) := by
  apply FarmClock.prefixes _ _ _ _ right
  rw [← splitAt]
  change FarmClock.span launch finalState < _
  rw [shift.2.2.2.2.1]
  decide

theorem two_positions :
    Covered venue opening finalState ∧
    opening.balance venue.principal venue.treasury + Cohorts.total
      (FarmPrecision.table finalState.positions) ≤
      finalState.ledger.balance venue.principal venue.treasury := by
  have history : Traced venue opening finalState := (traced venue opening launch batch).1
  have small : FarmWindow.ceiling finalState < Staking.Farm.scale := by
    rw [shift.2.2.2.2.2]
    decide
  exact ⟨FarmWindow.covered history small,FarmWindow.principal history small⟩

/-- Arbitrary attempts at other names are allowed. No stake request
    can open a second position. -/
theorem unlimited (rs : List (Request 4))
    (only : ∀ r ∈ rs, FarmPrecision.depositsTo "alpha" r) :
    Covered venue opening (run venue (initial opening 0)
      (request 0 1 (.stake "alpha" 1) :: rs)) := by
  apply FarmPrecision.single_position _ _ _ _ "alpha"
  intro r mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact rfl
  exact only _ tail

end SoraSwap.FarmClockExamples
