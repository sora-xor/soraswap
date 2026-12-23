# SPDX-License-Identifier: Apache-2.0
"""C10 capture, preservation and coverage tests on synthetic helper code."""
from dataclasses import replace
import os
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_c10_header import artifact
from test_c10_writes import EXECUTOR, FRAME, HALT, RET, SELECT, SITE, TRANSFER, _code, _copy, _images
from check_asset_access import check_bundle, theorem_audit
import check_c10 as flow
import check_c10_helpers as helpers
from verify_contract_proofs import ROOT


def _load(d, off):
    return 0x30000000 | d << 19 | 27 << 14 | off


CAPTURE = (_copy(27, 10), _load(24, 0), _load(23, 8), _load(9, 16), _load(8, 24))
SLOTS = [(24, 0), (23, 1), (9, 2), (8, 3)]


def _seed(capture=CAPTURE, *, entry=0):
    # The helper is called at 0, captures arguments at 468, and can
    # take the side path 514..523 before entering selection at 480.
    words = (0x46080000 | 468, *([HALT] * 467), *capture, *([_copy(10, 8)] * 6),
             0x40000000 | 35, *SELECT, *FRAME, TRANSFER, RET, *([HALT] * 11),
             *([_copy(10, 8)] * 9), 0x46000000 | ((480-523) & 0x7ffff))
    return artifact(_code(words), "seed_liquidity", 4*entry)


class HelperPlanTest(unittest.TestCase):
    def test_capture_and_missing_words(self):
        self.assertEqual(helpers.plan(EXECUTOR, _seed(), [SITE]),
                         helpers.Plan(468, 4, SLOTS, [(514, 523)]))
        for bad in ((_copy(27, 11), *CAPTURE[1:]), (*CAPTURE[:-1], _load(8, 16))):
            with self.assertRaisesRegex(ValueError, "argument loads"):
                helpers.plan(EXECUTOR, _seed(bad), [SITE])
        with self.assertRaisesRegex(ValueError, "one helper transfer"):
            helpers.plan(EXECUTOR, _seed(), [SITE, SITE])
        with self.assertRaisesRegex(ValueError, "expected C10 transfer"):
            helpers.plan(EXECUTOR, _seed(), [replace(SITE, pc=500)])

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
    def test_current_images(self):
        base = Path(os.environ["SORASWAP_C10_ARTIFACTS"])
        book = helpers.catalog()
        plans = {}
        for name, sites in book.items():
            if any(s.method in helpers.METHODS for s in sites):
                raw = (base / Path(*name.split(".")).with_suffix(".to")).read_bytes()
                plans[name] = helpers.plan(name, raw, sites)
        self.assertEqual(len(plans), 15)
        self.assertEqual(sum(len(p.keep) for p in plans.values()), 56)
        self.assertEqual(sum(p.slots for p in plans.values()), 58)
        self.assertEqual(plans["margin.portfolio_margin"],
                         helpers.Plan(1967, 4, SLOTS[1:], [(2057, 2078)]))
        self.assertEqual(plans["perps.perps_engine"],
                         helpers.Plan(9031, 4, SLOTS[:3], [(9119, 9135)]))


class HelperKernelTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeC10Helper")

    def test_generated_plan_and_bounds(self):
        raw = _seed()
        generated, names = helpers.certificates(_images(raw))
        # The single-file example checks the local proofs. The combined
        # verifier supplies verifiedWrites for the full release catalog.
        local, _ = generated.split("theorem verifiedHelpers", 1)
        lines = ["import SoraSwap.CodeC10Helper", flow.PRELUDE, "open SoraSwap",
                 flow.image(0, EXECUTOR, raw).source,
                 "def image0 : CodeC10Policy.Loaded := ⟨raw0,roots0,certified0⟩",
                 "def compiled := [image0]", local, theorem_audit(names[:-1]),
                 "example : CodeC10Helper.check image0 {capture0 with cold := []} = false := by decide +kernel",
                 "example : CodeC10Helper.check image0 {capture0 with capture := 467} = false := by decide +kernel",
                 "example : CodeC10Helper.check image0 {capture0 with slots := 3} = false := by decide +kernel",
                 "example : CodeC10Helper.check image0 {capture0 with keep := [(24,0),(23,1),(9,2)]} = false := by decide +kernel",
                 "example : CodeC10Helper.check image0 {capture0 with keep := [(24,1),(23,0),(9,2),(8,3)]} = false := by decide +kernel",
                 flow.image(1, EXECUTOR, _seed(entry=470)).source,
                 "def image1 : CodeC10Policy.Loaded := ⟨raw1,roots1,certified1⟩",
                 "example : CodeC10Helper.check image1 capture0 = false := by decide +kernel"]
        check_bundle("\n".join(lines), ROOT / "formal")

    def test_side_paths_and_clobbers(self):
        # Region 3..10 has an alternate path 12..13 leading back to 9.
        words = (0x46080003, HALT, HALT, *CAPTURE, 0x40000004, 0x60000050,
                 _copy(10, 8), RET, _copy(10, 8), 0x4607fffc)
        lines = ["import SoraSwap.CodeC10Carry", "open SoraSwap SoraSwap.CodeC10Carry",
                 f"def region : Region := ⟨3,10,4,{SLOTS},[(12,13)]⟩"]
        for pc, changed, valid in [
                (0, words[0], True), (9, 0x60010036, True),
                (2, 0x46000003, False),  # jump into the load sequence
                (2, 0x4b000007, False),  # private call into the protected tail
                (9, 0x46080002, False),  # return address lands on selection
                (9, _copy(24, 10), False), (12, _copy(8, 10), False),
                (9, 0x60000051, False),  # host outside the reviewed set
                (12, 0x60010050, False)]:
            raw = _code((*words[:pc], changed, *words[pc+1:]))
            text = f"⟨{len(words)},0x{raw[::-1].hex()}⟩"
            lines.append(f"example : scan {text} region 4 0 = {str(valid).lower()} := by decide +kernel")
        check_bundle("\n".join(lines), ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
