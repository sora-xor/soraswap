/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmClock
import SoraSwap.FarmPosted

/-!
Supply the custody history, name uniqueness and full reserve inequality
required by posted farm audits from the public interpreter. No historical
reserve verdict or assertion of correct ownership is an input here.
-/
namespace SoraSwap.FarmOpening
open FarmCalls (Request run initial traced)
open FarmPosted (Manager Ready)
open FarmPrecision (Covered changes depositsTo)
open Staking.Farm (scale)

variable {n : Nat}
def replay (c : Manager n) (height : Nat) (requests : List (Request n)) :=
  run c.venue (initial c.origin height) requests

theorem opening (c : Manager n) (height : Nat) (requests : List (Request n))
    (coverage : Covered c.venue c.origin (replay c height requests)) :
    Ready c (replay c height requests) := by
  obtain ⟨history,unique⟩ := traced c.venue c.origin height requests
  exact ⟨history,unique,coverage.reserve⟩

theorem from_changes (c : Manager n) (height : Nat) (requests : List (Request n))
    (small : (changes c.venue (initial c.origin height) requests).sum < (scale : Int)) :
    Ready c (replay c height requests) :=
  opening c height requests (FarmPrecision.reserve _ _ _ _ small)

theorem from_snapshot (c : Manager n) (height : Nat) (requests : List (Request n))
    (small : FarmWindow.ceiling (replay c height requests) < scale) :
    Ready c (replay c height requests) :=
  opening c height requests (FarmWindow.reserve _ _ _ _ small)

theorem from_interval (c : Manager n) (height : Nat) (before after : List (Request n))
    (small : FarmClock.span height (replay c height (before ++ after)) < scale) :
    Ready c (replay c height before) :=
  opening c height before (FarmClock.prefixes _ _ _ before after small)

theorem single (c : Manager n) (height : Nat) (requests : List (Request n)) (key : String)
    (only : ∀ r ∈ requests, depositsTo key r) :
    Ready c (replay c height requests) :=
  opening c height requests (FarmPrecision.single_position _ _ _ _ key only)

end SoraSwap.FarmOpening
