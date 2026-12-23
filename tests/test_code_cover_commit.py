# SPDX-License-Identifier: Apache-2.0
"""Exercise the cover instructions, live slots, payments, and rejection behavior."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_cover_image import ARTIFACT, _cover, _table, _words
from check_asset_access import check_bundle
from code_header import parse

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeCoverCommit
import SoraSwap.CoverPostedExamples
open SoraSwap CoverPostedExamples
open CodeCoverRuntime
open CoverExecution.Projection (initial lookup)
open CodeCoverLive (empty append)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def host : CodeCoverInputs.Definition := ⟨true,some 0⟩
def start := initial opening
def one := append empty 1
def invoke (file : CodeImage.File) (s : CoverExecution.State 3) (b : CoverScan.Table)
    (actor : Fin 3) (now : Nat) (i : CoverExecution.Call 3) :=
  run file host cfg controls allow s b actor now i
def summary (r : Receipt 3) :=
  (r.value,r.after.reserved,r.after.premiums,r.after.settled,r.after.ledger.balance 10 0,
   r.after.ledger.balance 10 1,r.after.live,r.table.count,r.table.slot 1,r.table.index 1)
"""

SEQUENCE = """
def purchaseResult := invoke file start empty 0 5 (.buy terms)
#guard purchaseResult.map summary ==
  some (.integer 1,4*unit,unit,0,0,4*unit,1,1,1,1)
#guard (purchaseResult.bind fun r => lookup r.after 1).any fun x =>
  x.owner == 0 && x.status == 1 && x.track.last == -1 && x.opened == 5 &&
  x.terms.duration == 2 && x.terms.required == 2 && x.terms.notional == 20*unit
#guard (invoke file start empty 0 1 (.fund unit)).map summary ==
  some (.unit,0,0,0,0,4*unit,0,0,0,0)
#guard (invoke file start empty 0 1 (.withdraw 0 (3*unit))).map summary ==
  some (.unit,0,0,0,4*unit,0,0,0,0,0)
def direct := invoke file ready one 0 9 (.claim 1 false)
def delayed := invoke file ready one 2 7209 (.claim 1 true)
#guard [direct,delayed].all fun out =>
  out.map summary == some (.quantity (4*unit),0,unit,4*unit,4*unit,0,0,0,0,0)
#guard delayed.any fun r => r.payment == ⟨10,.transfer 1 0 (4*unit)⟩ &&
  (lookup r.after 1).any fun x => x.status == 3 && x.paid == 4*unit
#guard (invoke file paid empty 2 10000 (.claim 1 true)).isNone
"""


def program(retained=False):
    if retained:
        raw = ARTIFACT.read_bytes()
        _, offset, _ = parse(raw)
        image = f'⟨"cover.policy_manager",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
    else:
        image = _cover(_table(), _words())
    return MODEL + f"def file : CodeImage.File := {image}\n"


class CoverCommitTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeCoverCommit", "SoraSwap.CoverPostedExamples")
        cls.source = program()

    def test_receipts(self):
        check_bundle(self.source + SEQUENCE, ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained cover image")
    def test_retained(self):
        check_bundle(program(True) + SEQUENCE, ROOT / "formal")

    def test_denied_routes(self):
        check_bundle(self.source + """
#guard (invoke file start empty 1 1 (.fund unit)).isNone
#guard (invoke file start empty 0 1 (.fund 0)).isNone
#guard (invoke file start empty 2 1 (.withdraw 2 unit)).isNone
#guard (invoke file start empty 0 1 (.withdraw 1 unit)).isNone
#guard (invoke file CoverPostedExamples.issue one 0 6 (.withdraw 0 1)).isNone
#guard (invoke file start empty 0 1 (.claim 1 false)).isNone
#guard (invoke file breach one 0 7 (.claim 1 false)).isNone
#guard (invoke file ready one 2 7209 (.claim 1 false)).isNone
#guard (invoke file ready one 2 7208 (.claim 1 true)).isNone
#guard (invoke file {ready with reserved := 1} one 0 9 (.claim 1 false)).isNone
#guard (invoke file ready {one with slot := fun _ => 2} 0 9 (.claim 1 false)).isNone
#guard (run file host cfg controls (fun _ _ => false) ready one 0 9 (.claim 1 false)).isNone
""", ROOT / "formal")

    def test_interior_policy(self):
        check_bundle(self.source + """
def two := append one 2
def pair := {ready with book := ready.book ++ ready.book, live := 2, reserved := 8 * unit}
#guard (invoke file pair two 0 9 (.claim 1 false)).any fun r =>
  r.after.live == 1 && r.table.count == 1 && r.table.slot 1 == 2 && r.table.slot 2 == 0 &&
  r.table.index 1 == 0 && r.table.index 2 == 1 && r.after.reserved == 4 * unit
""", ROOT / "formal")

    def test_scale_cap_and_premium(self):
        check_bundle(self.source + """
def valid (g : CodeCoverInputs.Definition) (a : CoverExecution.Terms) :=
  (run file g cfg controls allow start empty 0 5 (.buy a)).isSome
def fraction := {terms with payout := 4*unit - 1}
#guard !valid host fraction && valid ⟨true,none⟩ fraction && valid ⟨true,some 28⟩ fraction
#guard !valid ⟨false,none⟩ terms
#guard !valid host {terms with premium := unit / 3}
#guard !valid host {terms with lower := -1}
#guard !valid host {terms with upper := terms.lower + 1}
#guard !valid host {terms with required := 65}
#guard !valid host {terms with duration := terms.term + 1}
#guard !valid host {terms with payout := 5 * unit}
#guard (invoke file {start with live := 64} empty 0 5 (.buy terms)).isNone
""", ROOT / "formal")

    def test_nested_mutations(self):
        check_bundle(self.source + """
def changed (pc : Nat) := {file with raw := file.raw ^^^ (1 <<< (8 * file.offset + 32 * pc))}
#guard [43,150,202,488,2002,2019,2055,2525,2611,2709,2717,6761,6778,6823,6877,6925].all fun pc =>
  (invoke (changed pc) ready one 0 9 (.claim 1 false)).isNone
#guard [1018,1043,2055,5507,5666,5700,5731,5849,5878,5917,5979].all fun pc =>
  (invoke (changed pc) start empty 0 5 (.buy terms)).isNone
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
