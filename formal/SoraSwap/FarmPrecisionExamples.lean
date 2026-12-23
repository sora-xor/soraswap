/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmPrecision

/-!
The treasury holds the stake and rewards in asset 10. Positions alpha and
beta start with one and two units. At slot one, the emission leaves a
carry of one over three. Increasing alpha from three to four then back
to three adds and removes one scaled unit of rounding exposure.
-/
namespace SoraSwap.FarmPrecisionExamples
open FarmCalls
open FarmPrecision

def venue : FarmCustody.Venue 4 := ⟨0,10,10,1,by decide,1⟩

def opening : Ledger.State 4 where
  policy c := if c = 10 then .closed else .absent
  supply c := if c = 10 then 35 else 0
  balance c x := if c = 10 then if x = 0 then 5 else 10 else 0

def request (height : Nat) (caller : Fin 4) (action : Action) : Request 4 :=
  ⟨height,caller,fun _ _ => true,action⟩

def start := initial opening 0
def setup := [request 0 3 (.fundRewards 8),request 0 1 (.stake "alpha" 1),
              request 0 2 (.stake "beta" 2),request 1 1 (.stake "alpha" 2)]
def ready := run venue start setup
def raiseStake := request 1 1 (.stake "alpha" 1)
def wrongOwner := request 1 2 (.unstake "alpha" 1)
def lowerStake := request 1 1 (.unstake "alpha" 1)
def cycle := [raiseStake,wrongOwner,lowerStake]
def raised := commit venue ready raiseStake
def restored := run venue ready cycle
def requests := setup ++ cycle ++ [request 4 1 (.claim "alpha")]
def closing := run venue start requests

theorem backed : Ledger.Backed opening := by
  intro c
  by_cases listed : c = 10
  · subst c; decide
  simp [opening,listed,List.finRange]

theorem positions :
    address ready.positions "alpha" = some (1,0) ∧ address ready.positions "beta" = some (2,1) ∧
    ready.totals.stake = 5 ∧ ready.farm.index.remainder = 1 ∧ ready.farm.index.basis = 3 ∧
    ready.farm.budget = 7 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rejected :
    attempt venue raised wrongOwner = none ∧ commit venue raised wrongOwner = raised ∧
    restored = commit venue raised lowerStake := by
  exact ⟨rfl,rfl,rfl⟩

theorem offset :
    changes venue ready cycle = [1,-1] ∧ (changes venue ready cycle).sum = 0 ∧
    exposure ready = -333333334 ∧ exposure raised = -333333333 ∧
    exposure restored = exposure ready ∧ raised.totals.stake = 6 ∧ restored.totals.stake = 5 := by
  decide +kernel

theorem rounding :
    changes venue start requests = [0,0,0,-333333334,1,-1,-799999999] ∧
    (changes venue start requests).sum = -1133333333 ∧
    exposure closing = (changes venue start requests).sum := by
  decide +kernel

theorem aggregate :
    (¬ ∀ d ∈ changes venue start requests, d ≤ 0) ∧ Covered venue opening closing := by
  constructor
  · rw [rounding.1]
    intro all
    have impossible := all 1 (by simp)
    contradiction
  · apply FarmPrecision.reserve
    change (changes venue start requests).sum < _
    rw [rounding.2.1]
    decide

theorem closing_backed : Ledger.Backed closing.ledger := by
  obtain ⟨h,_⟩ := (traced venue opening 0 requests).1
  exact (FarmCustody.supply h 10).2.2 backed

theorem closing_balances :
    closing.totals.distributed = 1 ∧ closing.farm.budget = 4 ∧
    FarmLedger.unpaid closing.farm.index (table closing.positions) = 1 ∧
    Cohorts.total (table closing.positions) = 5 ∧ closing.totals.resizes = 5 ∧
    closing.ledger.balance 10 0 = 17 ∧ closing.ledger.balance 10 1 = 8 ∧
    closing.ledger.balance 10 2 = 8 ∧ closing.ledger.balance 10 3 = 2 ∧
    closing.ledger.supply 10 = 35 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SoraSwap.FarmPrecisionExamples
