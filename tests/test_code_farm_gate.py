# SPDX-License-Identifier: Apache-2.0
"""Test authorization before mutation and audit the resulting subsequence."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_farm_commit import program
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
open CodeFarmGate
open AssetAccess (Entry Role)
def grants : List Entry :=
  [⟨"farms.farm.hajimari",false,.initializer,.none⟩,
   ⟨"farms.farm.sync_slot",true,.entry,.none⟩,
   ⟨"farms.farm.fund_rewards",true,.assetOps,.none⟩,
   ⟨"farms.farm.stake",true,.assetOps,.none⟩,
   ⟨"farms.farm.unstake",true,.assetOps,.none⟩,
   ⟨"farms.farm.claim",true,.assetOps,.none⟩]
def allRoles : Permit 4 := fun _ _ => true
def onlyEntry : Permit 4 := fun _ r => decide (r = .entry)
def payOnly : Permit 4 := fun _ r => decide (r = .assetOps)
def startWith (e : List Entry) (grant : Permit 4) :=
  boot file e grant host venue opening 0 none
def attempt (p : Permit 4) (r : FarmCalls.Request 4) := authorize grants p r
def stream := requests ++ [syncAt 100]
"""


class FarmGateTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeFarmGate", "SoraSwap.FarmProgramExamples")
        cls.source = "import SoraSwap.CodeFarmGate\n" + program() + MODEL

    def test_initialization_and_role_filter(self):
        check_bundle(self.source + """
#guard (startWith grants allRoles requests).map state == some (state closing)
#guard (boot file grants allRoles host venue opening 0 (some closing) []).isNone
#guard (startWith grants.tail allRoles []).isNone
#guard (startWith (grants ++ grants) allRoles stream).isNone
#guard requests.all (attempt payOnly) && !(attempt payOnly (syncAt 1))
#guard requests.all fun r => !attempt onlyEntry r
#guard (startWith grants onlyEntry stream).map paid == some []
#guard (startWith grants onlyEntry stream).map (·.farm.slot) == some 100
#guard (startWith grants payOnly stream).map (·.farm.slot) == some 4
#guard (startWith (grants ++ grants.tail) allRoles stream).map state == some (state start)
""", ROOT / "formal")

    def test_prefix_monitor(self):
        check_bundle(self.source + """
def filtered (rs : List (FarmCalls.Request 4)) :=
  (startWith grants payOnly rs).map state == some (state (run file host venue start (permitted payOnly rs)))
#guard (List.range (stream.length + 2)).all fun n => filtered (stream.take n)
#guard FarmMonitor.audit venue opening 0 (permitted payOnly stream) == 0
example {xs es x} (bundle : CodeFarmImage.Bundle xs es) (checked : CodeFarmImage.Checked x)
    (rs : List (FarmCalls.Request 4)) :
    0 ≤ FarmMonitor.audit venue opening 0 (permitted payOnly rs) ↔
      ∀ k, ∃ s, boot x.file es payOnly host venue opening 0 none (rs.take k) = some s ∧
        FarmPrecision.Covered venue opening s :=
  audit bundle checked (g := host) ⟨rfl,rfl,rfl,by decide,by decide⟩ payOnly opening 0 rs
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
