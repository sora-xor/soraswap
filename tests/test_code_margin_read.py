# SPDX-License-Identifier: Apache-2.0
"""Five public margin views, caller independence and storage-presence replies."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_margin_history import MODEL as HISTORY
from test_code_margin_image import ARTIFACT, _margin, _retained, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeMarginRead\n" + HISTORY + """
open CodeMarginRead
open CodeMarginBook (Book single)
open CodeMarginRuntime (inspect)
open CodeMarginDecode (parse writes packets)
set_option maxHeartbeats 20000000

def initialBook := single cfg start false (fun _ => false)
def active := single cfg before true (fun _ => true)
def closed := single cfg finish true (fun _ => true)
def vacant : Book 4 3 1 := {initialBook with markets := fun _ => none}
def expected : List (View 3 1) := [.main,.market 0,.penalty 0,.health 0,.health 2,.approval 0,.approval 2]
def readonly (file : CodeImage.File) (s : Book 4 3 1) :=
  expected.all fun v =>
    let f := frame 3 s v
    match inspect file f with
    | none => false
    | some r => (writes r.log).isEmpty && (packets r.log).isEmpty && (parse r).isNone &&
        r.log.all lookup && ask file 3 s v == some (visible s v) &&
        trace file 3 s v == some (presence s v)
"""

CHECKS = """
#guard ask file 0 vacant .main == some [1]
#guard ask file 0 vacant (.market 0) == some [0,0,0]
#guard ask file 0 vacant (.penalty 0) == some [500*S]
#guard ask file 1 initialBook (.market 0) == some [1,10000*S,10000*S]
#guard ask file 1 initialBook (.health 0) == some [0,0,0,10000*S,0]
#guard ask file 1 initialBook (.approval 0) == some [0]
#guard ask file 2 active (.health 0) == some [1,500,900,500*10000*S/900,0]
#guard ask file 2 active (.penalty 0) == some [1000*S]
#guard ask file 3 active (.approval 0) == some [901]
#guard ask file 3 closed (.approval 0) == some [901]
#guard ask file 3 closed (.health 0) == some [1,0,0,10000*S,1]
#guard [vacant,initialBook,active,closed].all (readonly file)
example : active.localState 0 = before := CodeMarginBook.project _ _ _ _
example : closed.localState 0 = finish := CodeMarginBook.project _ _ _ _
"""


def _model():
    return MODEL + f"def file : CodeImage.File := {_margin(_table(), _words())}\n"


class MarginReadTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMarginRead", "SoraSwap.CodeMarginHistory")

    def test_public_outputs_before_and_after_liquidation(self):
        check_bundle(_model() + CHECKS, ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained PortfolioMargin image")
    def test_retained_bytecode_views(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_retained()}\n" + CHECKS, ROOT / "formal")

    def test_adaptive_queries_and_identity_changes(self):
        check_bundle(_model() + """
def classify : Plan 3 1 := .ask (.health 0) fun values =>
  if values.getLast? = some 1 then .ask (.approval 0) (fun _ => .stop)
  else .ask (.penalty 0) (fun _ => .stop)
def emptyLedger : Ledger.State 2 := ⟨fun _ => .absent,fun _ => 0,fun _ _ => 0⟩
def assign : Assignment 2 3 1 :=
  ⟨emptyLedger,fun _ => ⟨0,0,57,1,2,1000⟩,fun _ => 1,fun _ => none,fun _ => false,fun _ => false⟩
#guard collect file 3 active classify == some
  [(.health 0,[1,500,900,500*10000*S/900,0]),(.penalty 0,[1000*S])]
#guard collect file 3 closed classify == some
  [(.health 0,[1,0,0,10000*S,1]),(.approval 0,[901])]
#guard collect file 3 active classify == collect file 1 (reassign active assign) classify
example {x : CodePolicy.Loaded} (ok : CodeMarginImage.Checked x) (p : Plan 3 1) :
    collect x.file 3 closed p = collect x.file 1 (reassign closed assign) p :=
  identities ok _ _ _ _ _
example {x : CodePolicy.Loaded} (ok : CodeMarginImage.Checked x) :
    ¬ (∀ p, collect x.file 3 active p = collect x.file 3 closed p) := by
  intro all
  have seen := congrFun ((observations ok _ _ _ _).mp all) (.health 0)
  exact (by decide +kernel : visible active (.health 0) ≠ visible closed (.health 0)) seen
""", ROOT / "formal")

    def test_absent_vs_stored_defaults(self):
        check_bundle(_model() + """
def deposited := commit cfg start (deposit 100)
def absent := single cfg deposited false (fun _ => false)
def stored := single cfg deposited true (fun _ => true)
#guard ask file 1 absent (.penalty 0) == some [500*S]
#guard ask file 1 absent (.approval 0) == some [0]
#guard expected.all fun v => ask file 3 absent v == ask file 1 stored v
#guard trace file 3 absent (.approval 0) == some [some false]
#guard trace file 3 stored (.approval 0) == some [some true]
#guard trace file 1 absent (.penalty 0) == some [some false]
#guard trace file 1 stored (.penalty 0) == some [some true]
#guard trace file 3 stored (.approval 1) == some [some false]
example {x : CodePolicy.Loaded} (ok : CodeMarginImage.Checked x) :
    ¬ (∀ v, trace x.file 3 absent v = trace x.file 1 stored v) := by
  intro all
  have seen := all (.approval 0)
  rw [host ok,host ok] at seen
  exact (by decide +kernel : presence absent (.approval 0) ≠ presence stored (.approval 0))
    (Option.some.inj seen)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
