# SPDX-License-Identifier: Apache-2.0
"""Classify farm paths for one symbolic frame, independent of transaction history."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_farm_image import _farm, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeFarmPaths
open SoraSwap CodeFarmMachine CodeFarmPaths
open CodeFarmQuestions (paths)
open CodeFarmGuards (inspect satisfies)
open CodeFarmSelect (Input select)
open CodeFarmSpec (spec)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
"""


class FarmPathsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeFarmPaths")

    def test_classification_and_replay(self):
        image = f"def farm : CodeImage.File := {_farm(_table(), _words())}\n"
        check_bundle(MODEL + image + """
#guard paths.length == 65 && (paths.filterMap witness).length == 59
#guard paths.filter (fun p => (witness p).isNone) ==
  [.advance (.emit true false),.advance (.emit false false),
   .accrue false (.fractional false true true),.accrue false (.fractional false true false),
   .accrue false (.fractional false false true),.accrue false (.fractional false false false)]
#guard paths.all fun p =>
  match witness p with
  | none => !feasible p
  | some f => feasible p && f.method == p.frame && select f == p && decide (Valid f) &&
      satisfies f p && inspect farm f == some (spec p)
-- The full transcript alone does not always distinguish the selected path.
#guard spec (.accrue false .empty) == spec (.accrue true .empty)
example {x : CodePolicy.Loaded} (ok : CodeFarmImage.Checked x) (p : Path) :
    witness p = none ↔ ¬ ∃ f, inspect x.file f = some (spec p) := by
  rw [noWitness,classification,transcripts ok]
""", ROOT / "formal")

    def test_emission_boundaries(self):
        check_bundle(MODEL + """
def active : Input :=
  {method := .advance, height := 9, rate := 2, total := 3, farm := ⟨6,6,⟨0,0,0⟩⟩}
#guard select active == .advance (.emit false true)
#guard select {active with height := 10} == .advance (.emit true true)
#guard select {active with height := 8} == .advance (.emit false true)
#guard select {active with height := 6} == .advance .same
#guard select {active with height := 5} == .advance .rewind
#guard select {active with rate := 0} == .advance .idle
#guard select {active with total := 0} == .advance .empty
#guard select {active with farm := ⟨6,0,⟨0,0,0⟩⟩} == .advance .unfunded
example (cap : Bool) : ¬ ∃ f, select f = .advance (.emit cap false) := by
  rw [classification]
  cases cap <;> decide
""", ROOT / "formal")

    def test_carry_presence_and_earned_credit(self):
        check_bundle(MODEL + """
def accrued : Input :=
  {method := .accrue, total := 3, position := ⟨3,1,0,0,0⟩, farm := ⟨0,0,⟨2,0,0⟩⟩}
#guard select accrued == .accrue false (.simple true)
#guard select {accrued with stored := true} == .accrue true (.simple true)
#guard select {accrued with position := ⟨3,1,3,0,0⟩} == .accrue true (.fractional false false true)
#guard select {accrued with position := ⟨3,1,2,0,0⟩} == .accrue true (.fractional false true true)
#guard select {accrued with farm := ⟨0,0,⟨1,1,4⟩⟩} == .accrue false (.fractional true false true)
#guard select {accrued with farm := ⟨0,0,⟨1,2,4⟩⟩, total := 4} ==
  .accrue false (.fractional true true false)
example (f : Input) (earned sole : Bool) :
    ¬ satisfies f (.accrue false (.fractional false earned sole)) = true := by
  intro h
  have bad := necessary h
  simp [feasible] at bad
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
