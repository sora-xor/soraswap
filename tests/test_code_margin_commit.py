# SPDX-License-Identifier: Apache-2.0
"""Run compiled PortfolioMargin writers on the synthetic and retained images."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_margin_history import MODEL as HISTORY
from test_code_margin_image import ARTIFACT, _margin, _retained, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeMarginBatch\n" + HISTORY + """
open CodeMarginCommit (Presence proposal)
def flags : Presence := ⟨true,true,true⟩
def tags : CodeMarginBatch.Tags 4 3 := fun _ _ => flags
def staged := fun file => proposal (k := 3) file flags cfg
def acceptedBy (file : CodeImage.File) (s : State 4 3) (a : Attempt 4 3) :=
  CodeMarginCommit.execute file flags cfg s a
def rejected (file : CodeImage.File) (s : State 4 3) (a : Attempt 4 3) :=
  (acceptedBy file s a).isNone && (CodeMarginCommit.posted file flags cfg s a).isEmpty
def checkCalls (file : CodeImage.File) (actions : List (Attempt 4 3)) :=
  let u := CodeMarginBatch.run file tags cfg start actions
  let v := run cfg start actions
  u.2.1 == v.2 && u.2.2.map transfer == (journal cfg start actions).map transfer &&
    row u.1 0 == row v.1 0 && currency u.1 == currency v.1 && u.1.penalty == v.1.penalty
"""


def program(retained=False):
    code = _retained() if retained else _margin(_table(), _words())
    return MODEL + "def file : CodeImage.File := " + code + "\n"


CHECKS = """
#guard checkCalls file calls
#guard rejected file start (act 1 0 (.deposit 100))
#guard rejected file start (deny (deposit 500)) && rejected file start (deposit 1700)
#guard rejected file before (withdraw 1) && rejected file before (release 901)
#guard rejected file before (other (deposit 200)) && rejected file before (other (approve 1200))
#guard rejected file before (revoke liquidate) && rejected file before (missing liquidate)
#guard (staged file before (deny liquidate)).isSome && rejected file before (deny liquidate)
#guard (staged file before liquidate).bind (·.returned) == some 500
#guard (CodeMarginCommit.posted file flags cfg before liquidate).map transfer == [(10,1,2,500)]
#guard (acceptedBy file before liquidate).map currency == some [1000,100,1300,0]
#guard rejected file finish liquidate && rejected file finish (price (-1))
#guard rejected file finish (price (2000*10^28+1))
#guard (acceptedBy file finish (price 0)).map (·.penalty) == some 0
#guard checkCalls file [deposit 100,withdraw 100,approve 300,lock 200,deny liquidate,liquidate]
"""


class MarginCommitTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMarginBatch")

    def test_synthetic_writers(self):
        check_bundle(program() + CHECKS, ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained PortfolioMargin image")
    def test_retained_writers(self):
        check_bundle(program(True) + CHECKS, ROOT / "formal")

    def test_authority_and_failures(self):
        check_bundle(program() + """
#guard checkCalls file [revoke (deposit 1),deposit 700,other (approve 100),
  approve 300,lock 301,lock 300,approve 299,withdraw 401,withdraw 400,
  other (release 100),release 300,approve 0,lock 1]
#guard checkCalls file [revoke (price 100),price (2000*10^28),price 0,
  {price 0 with actor := 3},deposit 300,approve 301,lock 301,liquidate]
def selfCfg := {cfg with controller := 1}
def shared := CodeMarginBatch.run file tags selfCfg start
  [deposit 500,approve 900,act 1 0 (.lock 900),deny liquidate,liquidate]
#guard shared.2.2.map transfer == [(10,0,1,500),(10,1,1,500)]
#guard row shared.1 0 == some (0,0,0,900,10000*S,1)
#guard currency shared.1 == [1000,600,800,0]
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
