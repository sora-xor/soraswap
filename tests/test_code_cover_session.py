# SPDX-License-Identifier: Apache-2.0
"""Exercise the mixed histories with role changes, expiry, refused calls and two claim routes."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_cover_image import ARTIFACT, _cover, _table, _words
from check_asset_access import check_bundle
from code_header import parse

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeCoverSession
import SoraSwap.CoverPostedExamples
open SoraSwap CoverPostedExamples
open CodeCoverSession (Request run)
open CoverExecution.Projection (lookup)
set_option Elab.async false
set_option maxRecDepth 65536

def host : CodeCoverInputs.Definition := ⟨true,some 0⟩
def entries : List AssetAccess.Entry :=
  CoverPosted.routes.map fun m => ⟨m.name,true,.assetOps,.write .transfer⟩
def permit : CodeCoverGate.Permit 3 := fun _ _ role => role == .assetOps
def saleRequest : Request 3 := ⟨controls,allow,0,5,.buy terms⟩
def obs (h price : Nat) : Request 3 := ⟨controls,allow,2,h,.observe 1 ⟨price,h,0,1⟩⟩
def sell := [saleRequest,obs 6 unit,obs 7 0,obs 9 0]
def direct : Request 3 := ⟨controls,allow,0,9,.claim 1 false⟩
def late : Request 3 := ⟨controls,allow,2,7209,.claim 1 true⟩
def start := CodeCoverSession.opening opening
def session (file : CodeImage.File) := run file entries permit host cfg start
def summary (s : CodeCoverHistory.Snapshot 3) :=
  (s.1.ledger.balance 10 0,s.1.ledger.balance 10 1,s.1.settled,s.1.reserved,s.1.live,
    s.2.index 1,s.2.count,(lookup s.1 1).map (·.status))
"""


class CoverSessionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeCoverSession", "SoraSwap.CoverPostedExamples")
        cls.source = MODEL + "def file : CodeImage.File := " + _cover(_table(), _words()) + "\n"

    def test_paid_once_in_either_order(self):
        check_bundle(self.source + """
#guard summary (session file sell) == (0,4*unit,0,4*unit,1,1,1,some 2)
#guard [[direct,late],[late,direct],[late,late],[direct,direct]].all fun rest =>
  summary (session file (sell ++ rest)) == (4*unit,0,4*unit,0,0,0,0,some 3)
#guard summary (session file (sell ++ [{late with now := 7208},{direct with actor := 2}])) ==
  summary (session file sell)
""", ROOT / "formal")

    def test_reservation_released_on_expiry(self):
        check_bundle(self.source + """
def expire : Request 3 := ⟨controls,allow,2,19,.expire 1⟩
def takeAll : Request 3 := ⟨controls,allow,0,20,.withdraw 0 (4 * unit)⟩
#guard summary (session file [saleRequest,takeAll]) == (0,4*unit,0,4*unit,1,1,1,some 1)
#guard summary (session file [saleRequest,expire,takeAll,late]) == (4*unit,0,0,0,0,0,0,some 4)
""", ROOT / "formal")

    def test_controls_and_authorization(self):
        check_bundle(self.source + """
#guard summary (run file entries (fun _ _ _ => false) host cfg start sell) == summary start
#guard summary (session file [{saleRequest with auth := fun _ _ => false}]) == summary start
#guard [{controls with withdrawalOnly := true},{controls with safeMode := true},
    {controls with stale := 0},{controls with backlog := 5},{controls with configured := false}].all
  fun k => summary (session file [{saleRequest with controls := k}]) == summary start
#guard summary (session file (sell ++ [{late with auth := fun _ _ => false}])) ==
  summary (session file sell)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
