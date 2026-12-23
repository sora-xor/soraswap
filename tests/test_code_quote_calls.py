# SPDX-License-Identifier: Apache-2.0
"""Synthetic N3x caller prefixes, private ABI tables and result copies."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeQuoteCalls
open SoraSwap SoraSwap.CodeQuoteCalls
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
"""

NOOP = 0x201E1E00
RET = 0x48000100


def _image(name, entry, words, target):
    # The checker under test starts at the first instruction after allocation.
    # Only the quoted caller interval and the destination need a word here.
    packed = sum(word << (32 * i) for i, word in enumerate(words))
    return (f'def {name} : CodeImage.File := ⟨"sample",{4 * (target + 1)},'
            f'({packed:#x} <<< {32 * entry}) + ({RET:#x} <<< {32 * target}),0⟩')


def _example(name, order, expected, words, entry, target):
    return (_image(name, entry, words, target) + "\n"
            f"example : check {name} .{order} = {str(expected).lower()} := by decide +kernel")


def _cases(order, entry, pc, target, setup, copies, mutations):
    jump = 0x46010000 + (target - pc)
    words = setup + [NOOP] * (pc - entry - len(setup)) + [jump] + copies + [NOOP, RET]
    lines = [_example("good", order, True, words, entry, target)]
    for name, (off, replacement) in mutations.items():
        bad = list(words)
        bad[off] = replacement
        lines.append(_example(name, order, False, bad, entry, target))
    return MODEL + "\n".join(lines)


class CodeQuoteCallsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeQuoteCalls")

    def test_burn_input_and_all_six_copies(self):
        entry, pc, target = 185, 222, 2821
        setup = [
            0x30040A00,  # argument zero
            0x201B1F78,  # frame + 120
            0x311B0408,  # argument at frame + 128
            0x200A1B08, 0x200B0001,
            0x200C1B10, 0x200D0006,
        ]
        copies = [0x201B1F78, 0x201B1B10] + [
            0x30001B00 + ((9 - i) << 16) + 8 * i for i in range(6)]
        mutations = {
            "wrongArgument": (0, 0x30040A08),
            "shiftedInput": (3, 0x200A1B10),
            "overlappingOutput": (5, 0x200C1B08),
            "shortOutput": (6, 0x200D0003),
            "extraBranch": (8, 0x40000002),
            "wrongTarget": (pc - entry, 0x46010001 + (target - pc)),
            "wrongQuantity": (pc - entry + 3, 0x30091B08),
            "missingFee": (-3, NOOP),
        }
        check_bundle(_cases("burn", entry, pc, target, setup, copies, mutations), ROOT / "formal")

    def test_mint_order_offsets_and_arity(self):
        entry, pc, target = 807, 852, 2038
        setup = [
            0x201B1F78,  # frame + 120
            0x30040A00, 0x311B0428,  # usdt at frame + 160
            0x30040A08, 0x311B0430,  # usdc at frame + 168
            0x30040A10, 0x311B0438,  # kusd at frame + 176
            0x200A1B28, 0x200B0003,
            0x200C1B40, 0x200D0004,
        ]
        copies = [0x201B1F78, 0x201B1B40]
        for i in range(4):
            copies.extend((0x301D1B00 + 8 * i, 0x311F1D18 + 8 * i))
        mutations = {
            "duplicateCoin": (3, 0x30040A00),
            "overwriteCoin": (6, 0x311B0428),
            "missingInput": (8, 0x200B0002),
            "wrongOutput": (9, 0x200C1B48),
            "largeOutput": (10, 0x200D0006),
            "bypass": (11, 0x46000023),
            "wrongCall": (pc - entry, 0x46010000 + (2821 - pc)),
            "mintFromFee": (pc - entry + 3, 0x301D1B08),
            "corruptFee": (-3, 0x311F1D28),
        }
        check_bundle(_cases("mint", entry, pc, target, setup, copies, mutations), ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
