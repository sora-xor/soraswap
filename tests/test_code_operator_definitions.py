# SPDX-License-Identifier: Apache-2.0
"""Partial operator asset definitions and the exact definition lookup guard."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_operator_commit import ASSETS
from test_code_operator_history import MODEL as HISTORY
from test_code_operator_image import ARTIFACT, _operator, _retained, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeOperatorDefinitions\n" + HISTORY + ASSETS + """
open CodeOperatorDefinitions (effective adapt adjust queried observed Agrees Matches)
set_option maxHeartbeats 20000000
def sparse : Registry := fun a => if a = 10 then some (some 26) else none
def missing : Registry := fun _ => none
def implicitScale : Registry := fun _ => some none
def prior := (run tick start firstSet).1
def early := [act 2 0 20 (.request 100),act 0 0 20 (.request 0),act 0 0 20 (.request 701),
  {firstReq with ctx := who 0 20 .entry},act 2 0 21 (.accrue 100)]
def partialQty := act 0 0 20 (.request 101)
def later := [partialQty,firstReq,claim,withdraw 7220]
def summary (s : State 4 3) := (currency s,row s 0,due s 0)
"""

CHECKS = """
#guard observed file missing start firstReq == some []
#guard early.all fun a => observed file missing prior a == some [] && queried prior a == none
#guard [missing,sparse,implicitScale].all fun defs => [partialQty,firstReq].all fun a =>
  observed file defs prior a == some [10] && queried prior a == some 10
#guard (CodeOperatorBatch.run file missing prior later).2.1 == [false,false,true,false]
#guard (CodeOperatorBatch.run file implicitScale prior later).2.1 == [true,true,true,true]
#guard (CodeOperatorBatch.run file sparse prior later).2.1 == [false,true,true,true]
#guard [missing,sparse,implicitScale].all fun defs =>
  let actual := CodeOperatorBatch.run file defs start (firstSet ++ later)
  let projected := run (effective defs) start (adapt defs start (firstSet ++ later))
  actual.2.1 == projected.2 && summary actual.1 == summary projected.1
#guard let actual := CodeOperatorBatch.run file sparse start requests
  actual.2.1 == result.2 && summary actual.1 == summary finish && actual.2.2.length == 5
#guard !(adjust missing prior firstReq).ctx.granted .assetOps &&
  (adjust missing prior claim).ctx.granted .assetOps &&
  (adjust missing prior (delay 9)).ctx.granted .admin &&
  (adjust missing prior (beat 11 0)).ctx.granted .entry
"""


class OperatorDefinitionsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeOperatorDefinitions")

    def test_missing_implicit_and_explicit_scale(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_operator(_table(), _words())}\n" + CHECKS,
                     ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained OperatorRegistry image")
    def test_retained_partial_definitions(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_retained()}\n" + CHECKS, ROOT / "formal")

    def test_only_lookup_prefixes_require_agreement(self):
        check_bundle(MODEL + """
example : ¬ Complete sparse tick := by
  intro all
  obtain ⟨d,eq,_⟩ := all 20
  cases eq
example : ¬ Agrees missing tick prior partialQty := by
  intro compatible
  obtain ⟨d,eq,_⟩ := compatible 10 rfl
  cases eq
theorem queriedOnly : Matches sparse tick prior later := by
  refine ⟨?_,?_,?_,?_,trivial⟩
  all_goals
    intro coin actual
    cases actual <;> exact ⟨some 26,rfl,rfl⟩
example : Matches missing tick prior early := by
  refine ⟨?_,?_,?_,?_,?_,trivial⟩
  all_goals intro coin actual; cases actual
example {x : CodePolicy.Loaded} (ok : CodeOperatorImage.Checked x) :
    CodeOperatorBatch.run x.file sparse prior later =
      ((run tick prior later).1,(run tick prior later).2,packets (journal tick prior later)) :=
  CodeOperatorDefinitions.localRun ok queriedOnly
example {x : CodePolicy.Loaded} (ok : CodeOperatorImage.Checked x) (defs : Registry)
    (xs : List (Attempt 4 3)) :
    let ys := adapt defs start xs
    let y := CodeOperatorBatch.run x.file defs start xs
    y.2.1 = (run (effective defs) start ys).2 ∧
      replay till ys (journal (effective defs) start ys) = some y.1.ledger := by
  simp only [CodeOperatorDefinitions.exactRun ok]
  exact ⟨trivial,replayExact (effective defs) start (adapt defs start xs)⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
