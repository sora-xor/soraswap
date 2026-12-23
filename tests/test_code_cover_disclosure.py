# SPDX-License-Identifier: Apache-2.0
"""Per-frame cover data, rejection paths and the committed public result."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_cover_image import _cover, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeCoverDisclosure
import SoraSwap.CoverPostedExamples
open SoraSwap CodeCoverDisclosure
open CoverPostedExamples (cfg controls issue ready paid terms unit)
open CodeCoverMachine (Path Event Cell End)
open CodeCoverSpec (key global atKey spec)
open CodeCoverQuestions (Subject Tree tree)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
"""


class CoverDisclosureTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeCoverDisclosure", "SoraSwap.CoverPostedExamples")
        cls.image = MODEL + f"def file : CodeImage.File := {_cover(_table(), _words())}\n"

    def test_all_paths_and_operand_sources(self):
        check_bundle(MODEL + """
def roots : List Subject := [.register,.fund,.withdraw,.route,.push,.pay,.existsCheck,
  .close,.move,.ownerCheck,.balance]
def leaves : Tree → List Path
  | .leaf p => [p]
  | .ask _ a b => leaves a ++ leaves b
def paths := roots.flatMap fun m => leaves (tree m)
#guard paths.length == 65 && paths.eraseDups.length == 65
#guard paths.all fun p => (CodeCoverMachine.execute CodeCoverBlocks.known p).any
  fun r => decide (Describes p r)
#guard !(origin [] (.returned [atKey 5]) [])
#guard !(origin [] (.returned [.out 123]) [.call 124 .balance []])
#guard !(origin [] (.aborted 2 33) [.test 1 0x5f .authority (global 0)])
#guard !(origin [.id] (.aborted 2 20) [.publish (atKey 5),.lookup (key 5)])
#guard origin [.id] (.aborted 2 20) [.lookup (key 5),.publish (atKey 5)]
#guard !decide (Describes (.route .owner)
  {spec (.route .owner) with log := [.lookup (key 5),.publish (atKey 5)]})
#guard !decide (Describes (.pay .send) {spec (.pay .send) with final := .returned [atKey 5]})
""", ROOT / "formal")

    def test_registration_errors_and_exact_host_inputs(self):
        check_bundle(MODEL + """
#guard result (.opening .reversed) == .aborted 2 5
#guard result (.opening .negative) == .aborted 2 5
#guard result (.opening .width) == .aborted 2 43
#guard publications (.opening .width) == [global 36,.lit 2]
#guard publications (.opening .missing) == [global 36,global 46,.lit 2]
#guard [false,true].all fun scale =>
  publications (.pricing scale .premium) == [global 36,global 46,.premium,.payout,global 30,.lit 2] &&
  publications (.pricing scale .sold) == [global 36,global 46,.premium,.payout,global 30] &&
  result (.pricing scale .sold) == .returned [global 58] &&
  !(keys (.pricing scale .insufficient)).contains (.lit 58) &&
  keys (.pricing scale .sold) ==
    [12,11,10,9,37,28,36,35,46,31,32,33,34,30,18,16,16,58,27,52,18].map Cell.lit
#guard keys (.push .pay) == [key 22,key 72]
#guard keys (.route .owner) == [key 5,.lit 0]
#guard keys (.pay .send) == [key 22,key 70,key 14,.lit 27,key 5,.lit 53]
#guard result (.close .corrupt) == .aborted 2 34 && result (.close .reserve) == .aborted 2 37
#guard (keys (.close .swap)).length == (keys (.close .last)).length + 1
""", ROOT / "formal")

    def test_owner_exposure_on_rejections(self):
        check_bundle(self.image + """
#guard routed file cfg ready 2 9 999 == some ([],.aborted 2 19)
#guard routed file cfg ready 2 9 1 == some ([0,2],.aborted 2 20)
#guard routed file cfg issue 0 9 1 == some ([0,0],.aborted 2 22)
#guard routed file cfg ready 0 9 1 == some ([0,0],.returned [.out 6925])
#guard routed file cfg paid 0 9 1 == some ([0,0],.aborted 2 22)
#guard comparison file .ownerCheck (CodeCoverInputs.owner cfg 2) cfg 2 none ==
  some ([0,2],.aborted 2 1)
#guard comparison file .ownerCheck (CodeCoverInputs.owner cfg 0) cfg 0 none ==
  some ([0,0],.returned [.raw 0])
""", ROOT / "formal")

    def test_proposed_payments_and_committed_return_projection(self):
        check_bundle(self.image + """
#guard candidate file cfg 1 1 unit == some [.account 1,.account 1,.errorTable]
#guard candidate file cfg 1 0 (4*unit) ==
  some [.account 1,.account 0,.account 1,.account 0,.asset 10,.quantity (4*unit),.scope 0]
#guard publicValue ready (.buy terms) == some (.integer 2)
#guard publicValue ready (.fund unit) == publicValue ready (.withdraw 2 unit)
#guard publicValue ready (.claim 1 false) == publicValue ready (.claim 1 true)
#guard publicValue ready (.claim 1 true) == some (.quantity (4*unit))
#guard (publicValue ready (.claim 999 true)).isNone
#guard (publicValue ready (.expire 1)).isNone
def receipt (actor : Fin 3) (allow : Bool) :=
  (CodeCoverRuntime.run file ⟨true,some 0⟩ cfg controls (fun _ _ => allow) ready
    (CodeCoverLive.append CodeCoverLive.empty 1) actor 9 (.claim 1 false)).map
      CodeCoverRuntime.Receipt.value
#guard receipt 0 true == publicValue ready (.claim 1 false)
#guard (receipt 2 true).isNone && (receipt 0 false).isNone
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
