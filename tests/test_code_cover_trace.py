# SPDX-License-Identifier: Apache-2.0
"""Exercise the the shortest error prefixes and all successful instruction transcripts."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_cover_image import ARTIFACT, _cover, _table, _words
from check_asset_access import check_bundle
from code_header import parse

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeCoverDecode
open SoraSwap CodeCoverBlocks CodeCoverMachine CodeCoverSpec
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
def paths : List Path := [
  .balance,.fund true,.fund false,
  .move true,.move false,.ownerCheck true,
  .ownerCheck false,.existsCheck true,.existsCheck false,
  .opening .withdrawal,.opening .safeMode,.opening .backlog,
  .opening .unconfigured,.opening .stale,.opening .negative,
  .opening .reversed,.opening .width,.opening .payout,
  .opening .missing,.pricing true .precision,.pricing false .precision,
  .pricing true .notional,.pricing false .notional,.pricing true .short,
  .pricing false .short,.pricing true .long,.pricing false .long,
  .pricing true .duration,.pricing false .duration,.pricing true .late,
  .pricing false .late,.pricing true .few,.pricing false .few,
  .pricing true .many,.pricing false .many,.pricing true .premium,
  .pricing false .premium,.pricing true .limit,.pricing false .limit,
  .pricing true .uncovered,.pricing false .uncovered,.pricing true .insufficient,
  .pricing false .insufficient,.pricing true .sold,.pricing false .sold,
  .close .reserve,.close .zero,.close .high,
  .close .corrupt,.close .last,.close .swap,
  .pay .status,.pay .paid,.pay .zero,
  .pay .send,.route .owner,.route .status,
  .route .cash,.route .pay,.push .status,
  .push .delay,.push .pay,.withdraw .zero,
  .withdraw .cash,.withdraw .send]
"""


class CoverTraceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeCoverDecode")
        cls.source = MODEL + "def file : CodeImage.File := " + _cover(_table(), _words()) + "\n"

    def test_all_transcripts(self):
        check_bundle(self.source + """
#guard paths.length == 65 && paths.eraseDups.length == paths.length
#guard paths.all fun p => interpret file p == some (spec p)
#guard (paths.filter fun p => (CodeCoverDecode.expected p).isSome).length == 13
""", ROOT / "formal")

    def test_errors_and_staged_writes(self):
        check_bundle(self.source + """
def err (p : Path) := (interpret file p).map (·.final)
#guard err (.route .owner) == some (.aborted 2 20)
#guard err (.pay .paid) == some (.aborted 2 23)
#guard err (.push .delay) == some (.aborted 2 45)
#guard err (.opening .width) == some (.aborted 2 43)
#guard err (.pricing false .premium) == some (.aborted 2 8)
#guard err (.pricing true .limit) == some (.aborted 2 25)
#guard err (.move true) == some (.aborted 2 42)
#guard (interpret file (.close .corrupt)).any fun r =>
  r.final == .aborted 2 34 && (CodeCoverDecode.project r).log ==
    [put 16 15 (subQ (global 16) (atKey 14))] && (CodeCoverDecode.parse .close r).isNone
#guard (interpret file (.close .reserve)).any fun r =>
  r.final == .aborted 2 37 && (CodeCoverDecode.project r).log == []
""", ROOT / "formal")

    def test_decode_requires_comparisons_and_operands(self):
        check_bundle(self.source + """
def closed := spec (.close .swap)
def edit (f : Event → Event) := CodeCoverDecode.parse .close {closed with log := closed.log.map f}
#guard edit id == some true
#guard (edit fun | .test 202 _ l r => .test 202 0x1014e l r | e => e).isNone
#guard (edit fun | .test 488 op l r => .test 488 op r l | e => e).isNone
#guard (edit fun | .write (.lit 18) v => .write (.lit 16) v | e => e).isNone
#guard (CodeCoverDecode.parse .close {closed with log := closed.log.reverse}).isNone
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
