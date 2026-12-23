/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmMonitor
import SoraSwap.FarmPrecisionExamples

/-!
Two positions with stakes one and two. At slot one and slot four the
treasury has one whole unit above all protected balances. In between,
the two fractional claims both become whole. The minimum must see this
even when the only successful intervening call is a standalone sync.
-/
namespace SoraSwap.FarmMonitorExamples
open FarmPrecisionExamples
open FarmCalls
open FarmMonitor (audit minimum)
open FarmMargin (margin residue)
open FarmPrecision (table exposure)
open Staking.Farm (scale)

def syncAt (h : Nat) := request h 3 .syncSlot

def firstCalls := [request 0 3 (.fundRewards 8),request 0 1 (.stake "alpha" 1),
  request 0 2 (.stake "beta" 2),syncAt 1]

def before := run venue start firstCalls
def middle := commit venue before (syncAt 3)
def denied : Request 4 := ⟨3,1,fun _ _ => false,.claim "alpha"⟩
def suffix := [denied,syncAt 3,syncAt 2,syncAt 4]
def after := run venue before suffix

theorem balances :
    margin venue opening before = 1 ∧ margin venue opening middle = 0 ∧
    margin venue opening after = 1 ∧ exposure before = 0 ∧
    residue before.farm.index (table before.positions) = scale ∧
    residue middle.farm.index (table middle.positions) = 0 := by
  decide +kernel

theorem refused :
    attempt venue before denied = none ∧
    (commit venue before denied).farm.slot = 1 ∧
    attempt venue middle (syncAt 2) = none ∧ after.farm.slot = 4 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem measured :
    minimum venue opening before [denied] = 1 ∧
    minimum venue opening before suffix = 0 ∧
    minimum venue opening before [syncAt 4] = 1 ∧
    audit venue opening 0 requests = 0 := by
  decide +kernel

theorem intermediate :
    ¬ ∀ k, 1 ≤ margin venue opening (run venue before (suffix.take k)) := by
  have ok : Traced venue opening before := (traced venue opening 0 firstCalls).1
  rw [← FarmMonitor.minimum_iff ok suffix,measured.2.1]
  decide

theorem all_covered (k : Nat) :
    FarmPrecision.Covered venue opening (run venue start (requests.take k)) := by
  apply (FarmMonitor.every_prefix venue opening 0 requests).mp _ k
  rw [measured.2.2.2]
  decide

theorem offsets :
    margin venue opening closing = 2 ∧
    residue closing.farm.index (table closing.positions) = 866666667 ∧
    margin venue opening closing * scale + (FarmPrecision.changes venue start requests).sum =
      residue closing.farm.index (table closing.positions) := by
  exact ⟨by decide +kernel,by decide +kernel,FarmMargin.treasury venue opening 0 requests⟩

end SoraSwap.FarmMonitorExamples
