# SPDX-License-Identifier: Apache-2.0
"""Exercise the farm interpreter through ownership checks, accrual and settlement."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_farm_image import ARTIFACT, _farm, _table, _words
from check_asset_access import check_bundle
from code_header import parse

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeFarmHistory
import SoraSwap.FarmProgramExamples
open SoraSwap FarmPrecisionExamples
open FarmMonitorExamples (denied before syncAt)
open FarmProgramExamples (refused error result)
open CodeFarmRuntime
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def host : CodeFarmClaim.Host := {scale := none, stored := fun _ => false}
def fail (file : CodeImage.File) (r : FarmCalls.Request 4) :=
  (execute file host venue before r).bind error
def emitted (file : CodeImage.File) (h : Nat) :=
  (execute file host venue before (syncAt h)).bind result
def paid (s : FarmCalls.Snapshot 4) := s.payments.map fun y => (y.method,y.caller.val,y.amount)
def state (s : FarmCalls.Snapshot 4) :=
  (s.farm.slot,s.farm.budget,s.farm.index.value,s.farm.index.remainder,s.farm.index.basis,
   s.totals.stake,s.totals.distributed,s.positions.map fun row =>
    (row.1,row.2.1.val,row.2.2.stake,row.2.2.accrued,row.2.2.claimed,row.2.2.debt,row.2.2.carryDebt))
"""

SEQUENCE = """
def finish := run file host venue start requests
#guard state finish == state closing && finish.ledger.balance 10 0 == 17
#guard paid finish == [(.fund,3,8),(.stake,1,1),(.stake,2,2),(.stake,1,2),(.stake,1,1),
  (.unstake,1,1),(.claim,1,1)]
#guard emitted file 1 == some 0 && emitted file 4 == some 3 && emitted file 100 == some 7
#guard (commit file host venue before (syncAt 100)).farm.budget == 0
#guard state (run file {host with scale := some 28,stored := fun _ => true} venue start requests)
  == state closing
"""


def program(retained=False):
    if retained:
        raw = ARTIFACT.read_bytes()
        _, offset, _ = parse(raw)
        image = f'⟨"farms.farm",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
    else:
        image = _farm(_table(), _words())
    return MODEL + f"def file : CodeImage.File := {image}\n"


class FarmCommitTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeFarmHistory", "SoraSwap.FarmProgramExamples")
        cls.source = program()

    def test_payments_carry_and_index(self):
        check_bundle(self.source + SEQUENCE, ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained farm image")
    def test_retained(self):
        check_bundle(program(True) + SEQUENCE, ROOT / "formal")

    def test_priority_and_rollback(self):
        check_bundle(self.source + """
#guard fail file (request 0 2 (.stake "alpha" 1)) == some .slotRewind
#guard fail file (request 0 2 (.unstake "alpha" 1)) == some .stakerMismatch
#guard fail file (request 0 2 (.claim "missing")) == some .positionMissing
#guard fail file (request 1 3 (.fundRewards 0)) == some .invalidRewardAmount
#guard fail file (request 1 1 (.stake "alpha" 0)) == some .invalidStakeAmount
#guard fail file (request 1 1 (.unstake "alpha" 2)) == some .insufficientStake
#guard fail file (request 1 1 (.claim "alpha")) == some .noReward
#guard fail file (request 1 0 (.stake "new" 1)) == some .selfTransfer
#guard fail file denied == some .denied && fail file refused == some .denied
def endState := run file host venue before [denied,refused]
#guard state endState == state before && paid endState == paid before
#guard (FarmCalls.find "new" endState.positions).isNone
""", ROOT / "formal")

    def test_missing_asset_and_invalid_conversion(self):
        check_bundle(self.source + """
def harvest := request 4 1 (.claim "alpha")
#guard (report file host venue restored harvest).isSome
#guard (execute file {host with found := false} venue restored harvest).isNone
#guard (execute file {host with emissionOK := false} venue restored harvest).isNone
#guard (execute file {host with creditOK := false} venue restored harvest).isNone
#guard state (commit file {host with found := false} venue restored harvest) == state restored
#guard (execute file {host with emissionOK := false} venue before (syncAt 1)).isSome
#guard (execute file {host with scale := some 27} {venue with tick := 10, positive := by decide}
  restored harvest).bind error == some .noReward
""", ROOT / "formal")

    def test_packet_and_nested_mutations(self):
        check_bundle(self.source + """
def changed (pc : Nat) := {file with raw := file.raw ^^^ (1 <<< (8 * file.offset + 32 * pc))}
def harvest := request 4 1 (.claim "alpha")
#guard (report file host venue restored harvest).isSome
#guard [519,782,794,804,879,908,1602,1656,2117,2230,2288].all fun pc =>
  (report (changed pc) host venue restored harvest).isNone
#guard (report file host venue start (request 0 1 (.stake "fresh" 1))).isSome
#guard [1,1790,1824,1852,1873,1954].all fun pc =>
  (report (changed pc) host venue start (request 0 1 (.stake "fresh" 1))).isNone
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
