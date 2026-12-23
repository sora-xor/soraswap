# SPDX-License-Identifier: Apache-2.0
"""Per-operation disclosures, including partial state and rejected calls."""
import unittest

from lean_test_support import build_lean_modules
from test_code_margin_commit import ROOT, program
from test_code_margin_image import ARTIFACT
from check_asset_access import check_bundle

COMMON = """
open CodeMarginMachine (Path)
open CodeMarginSelect (input)
open CodeMarginPaths (sample)
open CodeMarginSpec (paths spec)
open CodeMarginRuntime (inspect)
open CodeMarginPublic (Receipt)
open CodeMarginReceipt (report)
open CodeMarginMask (mask)
open CodeMarginDecode (packets writes)
def fields (r : Receipt 4) :=
  (r.trace,r.publications,r.proposal.map fun p => (p.1.map transfer,p.2))
def same (p : Path) :=
  let f := sample p
  (report file f).isSome && (report file f).map fields == (report file (mask f)).map fields &&
    (inspect file f).any fun r => r == spec p &&
      writes r.log == CodeMarginFootprint.edits p && r.log.all (CodeMarginFootprint.allowed p)
def audience (s : State 4 3) (a : Attempt 4 3) :=
  report file (input cfg s a true true true)
def details (s : State 4 3) (a : Attempt 4 3) :=
  (audience s a).map (·.publications)
"""
CHECKS = """
#guard paths.length == 82 && paths.all same
#guard details before (act 3 0 (.withdraw 100)) ==
  some [.account 0,.account 3,.table 17]
#guard details before (withdraw 100) ==
  some [.account 0,.account 0,.quantity 900,.quantity 400,.table 17]
#guard details before liquidate ==
  some [.asset 10,.account 1,.account 2,.asset 10,.quantity 500,.scope 0]
#guard details before (other (approve 1)) ==
  some [.account 0,.account 0,.market true,.market false,.table 17]
#guard (audience before liquidate).map fields == (audience before (deny liquidate)).map fields
#guard (acceptedBy file before liquidate).isSome && rejected file before (deny liquidate)
"""


def model(retained=False):
    return ("import SoraSwap.CodeMarginPrivacy\nimport SoraSwap.CodeMarginPaths\n"
            + program(retained) + COMMON)


class MarginPrivacyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMarginPrivacy", "SoraSwap.CodeMarginPaths",
                           "SoraSwap.CodeMarginBatch")

    def test_masked_publications(self):
        check_bundle(model() + CHECKS, ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained PortfolioMargin image")
    def test_retained_publications(self):
        check_bundle(model(True) + CHECKS, ROOT / "formal")

    def test_staged_writes_before_abort(self):
        check_bundle(model() + """
def selfPay := act 1 0 (.deposit 100)
def aborts (s : State 4 3) (a : Attempt 4 3) (count : Nat) :=
  rejected file s a && (audience s a).any fun r =>
    r.proposal.isNone && (packets r.trace.log).isEmpty && (writes r.trace.log).length == count
#guard aborts start selfPay 6 && aborts before (withdraw 100) 2
#guard aborts before (act 3 0 (.withdraw 100)) 0 && aborts before (other (approve 300)) 0
#guard aborts before (missing liquidate) 0
#guard details start selfPay == some [.account 1,.account 1,.table 17]
#guard details before (missing liquidate) == some [.asset 10,.table 17]
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
