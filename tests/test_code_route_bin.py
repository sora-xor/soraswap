# SPDX-License-Identifier: Apache-2.0
"""Router quote_bin and the one-bin DLMM settlement model in scale-28 units."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.RouteBinQuote
open SoraSwap SoraSwap.RouteBinQuote
open SoraSwap.SwapArithmetic (Config Snapshot)
open SoraSwap.SwapArithmetic.Projection (unit offer output run)
set_option Elab.async false
set_option maxHeartbeats 3000000

def plain : Config := ⟨true,none,none,0,0,0,0,by decide⟩
def book : Snapshot := ⟨unit,by decide,51,104⟩
def sample := request plain book 0 100000 15
theorem center : BinPrice.price 0 100000 = some book.price := by decide +kernel
"""


class CodeRouteBinTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.RouteBinQuote")

    def test_guards_price_and_direction(self):
        check_bundle(MODEL + """
-- Each present definition defaults to 28 decimal places.
example : quoteBin sample = some 15 := by decide +kernel
example : quoteBin {sample with binId := 1} = some 16 := by decide +kernel
example : quoteBin {sample with binId := 1, inputIsBase := 0} = some 13 := by decide +kernel
example : quoteBin {sample with binId := -1, inputIsBase := 0} = some 16 := by decide +kernel
example : quoteBin {sample with feePips := 999999} = some 0 := by decide +kernel
example : [{sample with baseAsset := none}, {sample with quoteAsset := none},
           {sample with baseAsset := some (some 27)}, {sample with amount := 0},
           {sample with inputIsBase := -1}, {sample with inputIsBase := 2},
           {sample with feePips := -1}, {sample with feePips := 1000000},
           {sample with binStep := 0}, {sample with binStep := 100001},
           {sample with binId := 200001}, {sample with binId := 104}].all
    (fun q => (quoteBin q).isNone) = true := by decide +kernel
""", ROOT / "formal")

    def test_liquidity_cap_and_fee(self):
        check_bundle(MODEL + """
-- Room 25 rounds to two input ticks. The fee leaves 15 atomic units.
def limited : Config := ⟨true,some 27,none,0,0,76,250000,by decide⟩
def q := request limited book 0 100000 40
theorem quoted : quoteBin q = some 15 := by decide +kernel
example : Safe limited book 40 15 := bounds center quoted
example : offer limited book 40 = (20,15) := by decide +kernel
example : run limited [book] 40 15 false = some (20,15) := by decide +kernel
example : run limited [book] 40 15 true = none := by decide +kernel
example : quoteBin {q with cap := 0} = some 30 := by decide +kernel
example : quoteBin {q with cap := 51} = some 0 := by decide +kernel
example : quoteBin {q with cap := 60} = some 0 := by decide +kernel
example : quoteBin {q with minQuote := 104} = some 0 := by decide +kernel
example : quoteBin {q with amount := 39} = none := by decide +kernel
""", ROOT / "formal")

    def test_equality_dust_and_slippage(self):
        check_bundle(MODEL + """
-- Output reserve 104 minus floor 83 rounds down to 20. The forward
-- quote also rounds to 20, but only 20 of the 29 input units are needed.
def floorCfg : Config := ⟨true,none,some 27,0,83,0,0,by decide⟩
theorem hit : quoteBin (request floorCfg book 0 100000 29) = some 20 := by decide +kernel
example : payable floorCfg book = output floorCfg book (limit floorCfg book 29) := by decide +kernel
example : offer floorCfg book 29 = (20,20) := by decide +kernel
example : run floorCfg [book] 29 20 false = some (20,20) := by
  rw [settled_iff center hit]; decide +kernel
example : run floorCfg [book] 29 20 true = none := by decide +kernel
example : run floorCfg [book] 29 21 false = none := by decide +kernel
example : run floorCfg [book] 20 20 true = some (20,20) := by decide +kernel
example : quoteBin (request floorCfg book 0 100000 9) = some 0 := by decide +kernel
example : offer floorCfg book 9 = (9,0) := by decide +kernel
example : run floorCfg [book] 9 0 false = none := by decide +kernel
""", ROOT / "formal")
