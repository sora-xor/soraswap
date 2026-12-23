# SPDX-License-Identifier: Apache-2.0
"""C10 bounded order scan, funding and corrupted instruction regressions."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle, theorem_audit


PRELUDE = """
import Lean
import SoraSwap.CodeEpochCrossing
set_option Elab.async false
set_option maxHeartbeats 25000000
set_option maxRecDepth 32768
open SoraSwap CodeEpochPrefix
open CodeEpochBlocks (known)
open AuctionSettlement (Slot Epoch)
open AuctionSettlement.Projection (prior)

def market : Epoch := ⟨2,1000000,7,10,14,none,none⟩
def settled : Slot := ⟨false,7,900000,3⟩
def cancelled : Slot := {settled with status := 2}
def expensive : Slot := {settled with limit := 1000001}
def opposite : Slot := {settled with bid := true,limit := 1200000}
def offer : Slot := ⟨false,7,1000000,1⟩
def book (pos : Nat) : Search :=
  ⟨40,9,101,false,market,fun j =>
    if j = 101+pos then some ⟨40,9,offer⟩ else some ⟨j,9,settled⟩⟩
"""


class PrefixTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEpochCrossing")

    def test_first_and_last_slot(self):
        check_bundle(PRELUDE + """
theorem bounds :
    (search (book 0) 65 0).map List.length = some 0 ∧
    (search (book 63) 65 0).map List.length = some 63 ∧
    (search (book 64) 65 0).isNone = true ∧
    (search {book 2 with index := fun _ => none} 65 0).isNone = true ∧
    (search {book 2 with index := fun _ => some ⟨101,8,settled⟩} 65 0).isNone = true := by
  decide +kernel

theorem statuses :
    prior market false [cancelled,expensive,opposite,settled] = 7 ∧
    branch (book 7) cancelled = .cancelled ∧
    branch (book 7) settled = .crosses true true ∧
    branch (book 7) expensive = .crosses true false ∧
    branch (book 7) opposite = .crosses true false := by
  decide +kernel
""" + theorem_audit(("bounds", "statuses")), ROOT / "formal")

    def test_movement_and_bad_carry(self):
        check_bundle(PRELUDE + """
def offerPrice := CodeEpochPayout.model market offer 7

theorem pricing :
    CodeEpochPayout.read offerPrice CodeEpochFill.baseOut = some 4 ∧
    CodeEpochPayout.read offerPrice CodeEpochFill.quote = some 4 ∧
    CodeEpochPayout.read offerPrice (CodeEpochFill.refund false) = some 3 ∧
    CodeEpochPayout.funds offerPrice false = true ∧
    CodeEpochPayout.funds {offerPrice with deposit := 3} false = false := by
  decide +kernel

-- Replace the capacity addition at PC 4869 by a subtraction.
def wrong := {known with settle := known.settle.set (4869-3818) 0x60010144}
def sample := CodeEpochScan.Case.crosses true true

theorem changed :
    CodeEpochScan.execute wrong (CodeEpochScan.host sample) ≠ some (CodeEpochScan.spec sample) := by
  decide +kernel

theorem noPrice :
    CodeEpochPrefix.update none 10 CodeEpochScan.increase = none ∧
    CodeEpochPrefix.update none 10 CodeEpochScan.carried = some 10 := by
  decide +kernel
""" + theorem_audit(("pricing", "changed", "noPrice")), ROOT / "formal")
