# SPDX-License-Identifier: Apache-2.0
"""Operator bytecode batches, effective health and protected custody."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_operator_commit import ASSETS
from test_code_operator_image import ARTIFACT, _operator, _retained, _table, _words
from test_code_operator_scale import MODEL as SCALE
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeOperatorHealth\n" + SCALE + ASSETS + """
set_option maxHeartbeats 30000000
def transfer (op : Ledger.Op 4) := match op.action with
  | .transfer a b q => (op.asset,a.val,b.val,q)
  | _ => (0,0,0,0)
def sent := [(10,0,1,700),(10,2,1,400),(10,2,1,200),(10,1,0,200),(10,1,0,400)]
def guardedRequests := requests ++
  [act 1 2 140 (.accrue 99),act 1 2 141 (.accrue 200),act 1 2 142 (.accrue 100)]
def scores := firstPart ++ [beat 31 (almost+2),beat 33 7,beat 32 (-1),beat 32 (10000*10^28+1),
  act 0 0 32 (.heartbeat 32 0),register 0 3 2]
def observed (file : CodeImage.File) (xs : List (Attempt 4 3)) :=
  let y := CodeOperatorHealth.run file assets start (fun _ => 0) xs
  let z := CodeOperatorBatch.run file assets start xs
  let expected := CodeOperatorHealth.latest (fun _ => 0) xs z.2.1
  let ctx := who 3 400 .entry
  ([0,1,2] : List (Fin 3)).all fun i =>
    y.2 i == expected i && [CodeOperatorRead.View.state i,.unbond i].all fun v =>
      CodeOperatorRead.ask file ctx y.1 y.2 v == some (CodeOperatorRead.visible z.1 expected v)
"""
CHECKS = """
def actual := CodeOperatorBatch.run file assets start requests
#guard actual.2.1 == List.replicate 11 true ++ [false,true,false,true,false,false,false,true,false]
#guard actual.2.2.map transfer == sent
#guard currency actual.1 == [1400,800,200,0] && actual.1.ledger.supply 10 == 2400
#guard row actual.1 0 == some (300,0,0,32,false) && due actual.1 0 == 130
#guard owed actual.1 10 1 == 700 && free actual.1 10 1 == 100
#guard let keep := accepted requests actual.2.1
  let replayed := CodeOperatorBatch.run file assets start keep
  replayed.2.1 == List.replicate keep.length true && replayed.2.2.map transfer == sent &&
    currency replayed.1 == currency actual.1
#guard let protectedRun := CodeOperatorBatch.run file assets start (guarded sc start guardedRequests)
  protectedRun.2.1 == actual.2.1 ++ [false,false,true] &&
    protectedRun.2.2.map transfer == sent ++ [(10,1,3,100)] &&
    currency protectedRun.1 == [1400,700,200,100] && owed protectedRun.1 10 1 == 700
#guard [[],firstSet,scores,requests].all (observed file)
#guard let y := CodeOperatorHealth.run file assets start (fun _ => 0) scores
  y.2 0 == 5000 * 10^28 - 1 && y.2 1 == 10000 * 10^28 && row y.1 0 == some (300,400,200,31,true)
#guard let y := CodeOperatorHealth.run file assets start (fun _ => 0) requests
  y.2 0 == 5000 * 10^28 && row y.1 0 == some (300,0,0,32,false)
"""


class OperatorBatchTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeOperatorHealth")

    def test_ordered_payments_and_health_snapshots(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_operator(_table(), _words())}\n" + CHECKS,
                     ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained OperatorRegistry image")
    def test_retained_ordered_payments_and_health_snapshots(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_retained()}\n" + CHECKS, ROOT / "formal")

    def test_verified_arbitrary_batches(self):
        check_bundle(MODEL + """
example {x : CodePolicy.Loaded} (ok : CodeOperatorImage.Checked x) (xs : List (Attempt 4 3)) :
    let y := CodeOperatorBatch.run x.file assets start (guarded sc start xs)
    Solvent y.1 ∧ LedgerScale.Safe sc y.1.ledger ∧ CodeOperatorScale.Fits sc y.2.2 := by
  obtain ⟨solvent,_,_,checked,_,fits⟩ :=
    CodeOperatorBatch.fresh ok (show Complete assets (LedgerScale.tick sc) by rw [units]; exact complete)
      precise xs
  exact ⟨solvent,checked,fits⟩
example {x : CodePolicy.Loaded} (ok : CodeOperatorImage.Checked x) (xs : List (Attempt 4 3))
    (ctx : Context 4) (v : CodeOperatorRead.View 3) :
    let y := CodeOperatorHealth.run x.file assets start (fun _ => 0) xs
    let z := CodeOperatorBatch.run x.file assets start xs
    CodeOperatorHealth.Accurate y.1 y.2 ∧ CodeOperatorRead.ask x.file ctx y.1 y.2 v =
      some (CodeOperatorRead.visible z.1 (CodeOperatorHealth.latest (fun _ => 0) xs z.2.1) v) :=
  CodeOperatorHealth.observed ok complete till xs ctx v
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
