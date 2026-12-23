# SPDX-License-Identifier: Apache-2.0
"""Operator views after mixed requests, withdrawals and public queries."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_operator_history import MODEL as HISTORY
from test_code_operator_image import ARTIFACT, _operator, _retained, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeOperatorRead\n" + HISTORY + """
open CodeOperatorRead
open CodeOperatorSelect (base Frame)
open CodeOperatorRuntime (inspect)
open CodeOperatorDecode (parse writes packets)
set_option maxHeartbeats 20000000

def caller : Context 4 := ⟨3,0,fun _ => false,fun _ _ => false⟩
def fresh : Fin 3 → Nat := fun _ => 10000 * 10^28
def prior : Fin 3 → Nat := fun i => if i = 0 then almost.toNat else fresh i
def latest : Fin 3 → Nat := fun i => if i = 0 then almost.toNat + 1 else fresh i
def ready := (run tick start firstSet).1
def waiting := (run tick start firstPart).1
def inspectViews (file : CodeImage.File) (s : State 4 3) :=
  ([0,1,2] : List (Fin 3)).all fun i =>
    [CodeOperatorBlocks.Action.main,.state,.unbond].all fun method =>
      let f := base caller s.delay (s.book i) method
      match inspect file f with
      | none => false
      | some r => (writes r.log).isEmpty && (packets r.log).isEmpty && (parse r).isNone &&
          r.log.all lookup && r.log.length == (if method = .main then 0 else method.width)
"""

CHECKS = """
#guard ask file caller start fresh .main == some [1]
#guard ask file caller start fresh (.state 0) == some [0,0,0,0,0,0,0]
#guard ask file caller start fresh (.unbond 0) == some [0,0,7200]
#guard ask file caller {start with delay := some 77} fresh (.unbond 2) == some [0,0,77]
#guard ask file caller ready fresh (.state 0) == some [1,300,700,10000*10^28,0,200,0]
#guard ask file caller ready fresh (.state 2) == some [1,300,0,10000*10^28,0,0,1]
#guard ask file caller ready fresh (.unbond 0) == some [0,0,7200]
#guard ask file caller waiting prior (.state 0) == some [1,300,300,5000*10^28-1,31,200,1]
#guard ask file caller waiting prior (.unbond 0) == some [400,130,200]
#guard ask file caller finish latest (.state 0) == some [1,300,300,5000*10^28,32,0,0]
#guard ask file caller finish latest (.unbond 0) == some [0,130,200]
#guard [start,ready,waiting,finish].all (inspectViews file)
"""


def _model():
    return MODEL + f"def file : CodeImage.File := {_operator(_table(), _words())}\n"


class OperatorReadTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeOperatorRead", "SoraSwap.CodeOperatorHistory")

    def test_public_outputs_before_and_after_withdrawal(self):
        check_bundle(_model() + CHECKS, ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained OperatorRegistry image")
    def test_retained_bytecode_views(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_retained()}\n" + CHECKS, ROOT / "formal")

    def test_adaptive_queries_and_identity_changes(self):
        check_bundle(_model() + """
def classify : Plan 3 := .ask (.state 0) fun row =>
  if row.getLast? = some 1 then .ask (.unbond 0) (fun _ => .stop)
  else .ask .main (fun _ => .stop)
def single : Context 1 := ⟨0,400,fun _ => true,fun _ _ => true⟩
def other : Ledger.State 1 := ⟨fun _ => .absent,fun _ => 0,fun _ _ => 0⟩
def replaceTerms (_ : Fin 3) : Terms 1 := ⟨0,57,0,99,0,11⟩
#guard collect file caller waiting prior classify == some
  [(.state 0,[1,300,300,5000*10^28-1,31,200,1]),(.unbond 0,[400,130,200])]
#guard collect file caller finish latest classify == some
  [(.state 0,[1,300,300,5000*10^28,32,0,0]),(.main,[1])]
#guard collect file caller waiting prior classify ==
  collect file single (reassign waiting other replaceTerms) prior classify
example {x : CodePolicy.Loaded} (ok : CodeOperatorImage.Checked x) (p : Plan 3) :
    collect x.file caller finish latest p =
      collect x.file single (reassign finish other replaceTerms) latest p :=
  identities ok _ _ _ _ _ _ _
example {x : CodePolicy.Loaded} (ok : CodeOperatorImage.Checked x) :
    ¬ (∀ p, collect x.file caller finish latest p = collect x.file caller finish prior p) := by
  intro all
  have seen := congrFun ((observations ok _ _ _ _ _ _).mp all) (.state 0)
  exact (by decide : visible finish latest (.state 0) ≠ visible finish prior (.state 0)) seen
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
