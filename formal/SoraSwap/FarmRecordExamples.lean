/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmRecord
import SoraSwap.FarmTicketExamples

/-!
Two positions already exist before the signed browser delivery. The
stake updates alpha and leaves beta intact even though the ledger,
total stake and shared slot all change.
-/
namespace SoraSwap.FarmRecordExamples
open FarmTicketExamples
open FarmPostedExamples (manager venue unit)
open FarmPosted (Ready clean step)
open FarmCalls (initial commit address)
open FarmRecord (read)
open PostedExamples (allow)
open PostedHistory (batch scan posted)

def config := {manager 7 with origin := otherOpening}
def deposits : List (FarmCalls.Request 3) :=
  [⟨3,0,allow,.stake "alpha" unit⟩,⟨3,2,allow,.stake "beta" (2 * unit)⟩]
def start := FarmCalls.run venue (initial otherOpening 3) deposits
def closing := commit venue start ⟨4,0,allow,.stake "alpha" (2 * unit)⟩

theorem ready : Ready config start := by
  have h := FarmCalls.traced venue otherOpening 3 deposits
  exact ⟨h.1,h.2,FarmPosted.reserve h.1 (by decide +kernel)⟩

set_option exponentiation.threshold 512 in
set_option maxRecDepth 16384 in
theorem accepted :
    scan (step policy config) (clean start) (posted start.ledger history) = some (clean closing) := by
  have list : posted start.ledger history = [batch purchase] := rfl
  have route : FarmPosted.route (batch purchase).name = some .stake := rfl
  have input : FarmPosted.read approval.ticket .stake = some (.stake "alpha" (2 * unit)) := rfl
  simp only [list,scan,step,picked,route,input,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem changed :
    start.totals.stake = 3 * unit ∧ closing.totals.stake = 5 * unit ∧
    start.farm.slot = 3 ∧ closing.farm.slot = 4 ∧
    FarmRecord.Named policy config start history "alpha" 0 := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  have old : address start.positions "alpha" = some (0,0) := rfl
  apply FarmRecord.changed ready accepted timed (fun _ => rfl) old
  intro eq
  have impossible := congrArg (fun row => row.map fun x => x.2.stake) eq
  change some unit = some (3 * unit) at impossible
  have ne : unit ≠ 3 * unit := by decide
  exact ne (Option.some.inj impossible)

theorem protected_owner :
    read start.positions "beta" = some (2,⟨2 * unit,0,0,0,0⟩) ∧
    read start.positions "beta" = read closing.positions "beta" := by
  refine ⟨rfl,?_⟩
  have old : address start.positions "beta" = some (2,1) := rfl
  apply FarmRecord.quiet ready accepted timed (fun _ => rfl) old
  intro l x b split k account
  change some (0 : Fin 3) = some 2 at account
  contradiction

end SoraSwap.FarmRecordExamples
