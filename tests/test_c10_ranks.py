# SPDX-License-Identifier: Apache-2.0
"""Check C10 single-activation ranks, control-flow changes and return identities."""
from dataclasses import replace
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle
from check_c10_ranks import plan

ALLOC = 0x20FFFFC0
RETURN = 0x48004000
CALL = 0x460FFFFE
JUMP = 0x4607FFFE
BRANCH = 0x40000002
WORDS = [ALLOC, BRANCH, CALL, RETURN]


def example(words, witness, accept, offset=0):
    text = sum(w << (32*i) for i, w in enumerate(words))
    return (f"example : check ⟨{offset + len(words)},{text:#x} <<< {32*offset}⟩ "
            f"(job {offset}) {witness.lean()} = {str(accept).lower()} := by decide +kernel")


class CodeC10RanksTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10Ranks")

    def test_proposals(self):
        # The back-edge of CALL goes into the child activation.
        self.assertEqual(plan(WORDS, 0).levels, 0x0001000200030004)
        self.assertEqual(plan([ALLOC, BRANCH, 0x4BFFFFFE, RETURN], 0), plan(WORDS, 0))
        for words, reason in [
            ([ALLOC, BRANCH, 0x4AFFFFFE, RETURN], "cycle"),
            ([ALLOC, BRANCH, JUMP, RETURN], "cycle"),
            ([ALLOC, 0x40000000, CALL, RETURN], "cycle"),
            ([ALLOC, BRANCH, RETURN, RETURN], "2 distinct return sites"),
            ([ALLOC, 0x49000000], "0 distinct return sites"),
            ([ALLOC, 0x40000003, CALL, RETURN], "leaves the image"),
        ]:
            with self.subTest(words=words), self.assertRaisesRegex(ValueError, reason):
                plan(words, 0)

    def test_kernel_rechecks_instructions_and_annotations(self):
        p = plan(WORDS, 0)
        cases = [
            example(WORDS, p, True),
            example([ALLOC, BRANCH, 0x4BFFFFFE, RETURN], p, True),
            example([ALLOC, BRANCH, 0x4AFFFFFE, RETURN], p, False),
            example([ALLOC, BRANCH, CALL, 0x48000100], p, False),
            example([ALLOC, BRANCH, JUMP, RETURN], p, False),
            example([ALLOC, 0x40000000, CALL, RETURN], p, False),
            example([ALLOC, BRANCH, RETURN, RETURN], p, False),
            example([ALLOC, BRANCH, CALL, 0x49000000], p, False),
            example([ALLOC, BRANCH, 0x47000000, RETURN], p, False),
            example(WORDS, replace(p, depth=1), False),
            example(WORDS, replace(p, exit=2), False),
            example(WORDS, replace(p, levels=p.levels-4), False),
            example(WORDS, replace(p, levels=p.levels-(2 << 32)), False),
            example(WORDS, replace(p, levels=p.levels+(1 << 32)), False),
            # The private helper rooted at 657 must return at 740.
            example(WORDS, replace(p, first=657, exit=660), False, 657),
        ]
        check_bundle("""
import SoraSwap.CodeC10Ranks
open SoraSwap SoraSwap.CodeC10Ranks
def job (start : Nat) : CodeRecipes.Job := ⟨"rwa.market","",start,64,[],[],[]⟩
""" + "\n".join(cases), ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
