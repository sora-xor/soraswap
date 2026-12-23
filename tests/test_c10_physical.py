# SPDX-License-Identifier: Apache-2.0
"""Keep C10 nested calls distinct from direct writes even at an identical PC."""
import unittest

from lean_test_support import build_lean_modules
from test_c10_targets import projection
from check_asset_access import check_bundle, theorem_audit
from verify_contract_proofs import ROOT


class PhysicalTest(unittest.TestCase):
    def test_all_positions_and_collisions(self):
        build_lean_modules("SoraSwap.CodeC10Physical")
        # The synthetic router deliberately has only one nested call and
        # none of the direct transfers listed by the real router catalog.
        source = "import SoraSwap.CodeC10Physical\n" + projection()
        proofs = """
open SoraSwap.CodeC10Physical
def router : Loaded := ⟨raw1,roots1,certified1⟩
def sampleSites := index compiled targetCalls

theorem actualWord : Has router 6 0xa9 :=
  ⟨by decide +kernel,rfl,by decide +kernel⟩
theorem wrongService : ¬ Has router 6 0x2c := by
  intro h
  have eq := (word actualWord).symm.trans (word h)
  contradiction
theorem extraRow :
    ("dlmm.dlmm_router",6,0xa9) ∈ CodePhysical.sites sampleSites ∧
    (CodePhysical.totals sampleSites).getLast? = some 1 ∧
    roots compiled targetCalls = true ∧
    ¬ ((CodePhysical.sites (sampleSites ++ [("dlmm.dlmm_router",[(6,0x2c)])])).map
      (fun s => (s.1,s.2.1))).Nodup := by
  decide +kernel

-- No certificate can establish exact coverage of nonexistent writes.
theorem incomplete : ¬ CodeC10Physical.Result compiled bundle targetCalls sampleSites
    [34,4,3,1,1] := by
  intro h
  have missing : CodePhysical.totals sampleSites ≠ [34,4,3,1,1] := by decide +kernel
  exact missing h.counted
"""
        check_bundle(source + proofs + theorem_audit(
            ("actualWord", "wrongService", "extraRow", "incomplete")), ROOT / "formal")
