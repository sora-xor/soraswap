# SPDX-License-Identifier: Apache-2.0
"""Check ordered farm helper prefixes independently of caller continuations."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_farm_image import _farm, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeFarmPrefix
open SoraSwap CodeFarmMachine
open CodeFarmGuards (inspect)
open CodeFarmSelect (Input)
open CodeFarmPrefix (call registration)
open CodeFarmSpec (auth sync)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
def effects (file : CodeImage.File) (f : Input) :=
  (inspect file f).map fun r => (CodeFarmDecode.project r).log
def frame : Input := {method := .root .claim, qty := 2, position := ⟨3,10,1,7,0⟩}
"""


class FarmPrefixTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeFarmPrefix")
        cls.image = MODEL + f"def farm : CodeImage.File := {_farm(_table(), _words())}\n"

    def test_claim_and_unstake_prefixes(self):
        check_bundle(self.image + """
#guard [none,some true,some false].all fun definition =>
  [0,1,101].all fun qty => (effects farm {frame with definition,qty}).any fun log =>
    log.take 3 == [auth 782,sync 794,.call 804 .accrue [.id]]
#guard effects farm (call {frame with qty := 0} .unstake) == some [auth 2493]
#guard effects farm (call {frame with qty := 4} .unstake) == some [auth 2493,sync 2514]
#guard (effects farm (call frame .unstake)).any fun log =>
  log.take 3 == [auth 2493,sync 2514,.call 2562 .accrue [.id]]
#guard [none,some false].all fun owner =>
  let f := {frame with method := .owner,owner}
  effects farm f == some [] &&
    (inspect farm f).map Result.final == some (.aborted 21 (if owner.isSome then 2 else 1))
example {x : CodePolicy.Loaded} (ok : CodeFarmImage.Checked x) (f g : Input) {r s : Result}
    (l : inspect x.file (call f .claim) = some r) (h : inspect x.file (call g .claim) = some s) :
    (CodeFarmDecode.project r).log.take 3 = (CodeFarmDecode.project s).log.take 3 :=
  CodeFarmPrefix.same (CodeFarmPrefix.claim ok f) (CodeFarmPrefix.claim ok g) l h
""", ROOT / "formal")

    def test_slot_before_registration_or_payment(self):
        check_bundle(self.image + """
#guard effects farm (call frame .sync) == some [sync 2107]
#guard effects farm (call {frame with qty := 0} .fund) == some []
#guard effects farm (call {frame with qty := 0} .stake) == some []
#guard (effects farm (call frame .fund)).any fun log =>
  log.take 2 == [sync 1199,.call 1223 .move [.authority,.field (.lit 29),.field (.lit 26),.qty]]
#guard (effects farm (call frame .stake)).any fun log =>
  log.take 8 == [sync 1824] ++ registration ++ [.call 1852 .accrue [.id],
    .call 1873 .move [.authority,.field (.lit 29),.field (.lit 34),.qty]]
#guard [true,false].all fun ok =>
  (effects farm (call {frame with owner := some ok} .stake)).any fun log =>
    log.take 3 == [sync 1824,auth 1846,.call 1852 .accrue [.id]]
""", ROOT / "formal")

    def test_child_conversion_refusals(self):
        check_bundle(self.image + """
def before : Staking.Farm.Farm := ⟨6,100,⟨1000000010,2,5⟩⟩
#guard effects farm (CodeFarmSlot.input before 5 2 6) == some []
#guard (inspect farm (CodeFarmSlot.input before 5 2 6)).map Result.final == some (.aborted 21 3)
#guard (effects farm (CodeFarmSlot.input before 7 2 6)).any fun log =>
  log.take 1 == [.call 2230 .checked [CodeFarmSpec.rawEmission]]
#guard (CodeFarmSlot.run farm false before 7 2 6).isNone
#guard (effects farm (CodeFarmAccrue.input before.index 6 frame.position false)).any fun log =>
  log.take 2 == [.call 136 .carry [CodeFarmSpec.atKey 1],
    .call 190 .checked [CodeFarmSpec.floor28 (CodeFarmSpec.credit true)]]
#guard (CodeFarmAccrue.run farm false false before.index 6 frame.position).isNone
#guard effects farm {method := .checked, conversion := false} == some [.convert .amount]
#guard (inspect farm {method := .checked,conversion := false}).map Result.final == some (.aborted 21 8)
#guard CodeFarmPrefix.helpers.all fun helper =>
  !CodeFarmPrefix.helperOnly helper (.payment 1656 44 []) &&
    !CodeFarmPrefix.helperOnly helper (.call 908 .move [])
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
