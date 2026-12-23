# SPDX-License-Identifier: Apache-2.0
"""Synthetic N3x caller fields, scalar table and public effect masks."""
from pathlib import Path
from struct import pack
import sys
import unittest

from lean_test_support import build_lean_modules
from test_code_binding import PATH, SCHEMA, _file, _frame, _pointer

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeBasketFields
open SoraSwap SoraSwap.CodeBasketFields
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
"""


def _path(name):
    return _pointer(_frame(PATH, bytes([len(name)]) + name.encode()))


def _tag(code):
    return _pointer(_frame(SCHEMA, pack("<Q", 8) + b"KSV1\x01\x00\x05" + bytes([code]), 0))


def _image(slots):
    return _file(*slots).replace('"sample"', "CodeRecipes.hub")


class CodeBasketFieldsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBasketFields")

    def test_accounts_and_fees(self):
        slots = [0] * 48
        slots[3], slots[10] = _tag(2), _tag(7)
        for key, name in [
            (9, "VaultAccount"), (11, "HubOwner"), (30, "FeeReserveUsdt"),
            (31, "FeeReserveUsdc"), (32, "FeeReserveKusd"),
            (33, "RedeemFeesAccrued"), (47, "MintFeesAccrued"),
        ]:
            slots[key] = _path(name)
        lines = [
            f"def hub : CodeImage.File := {_image(slots)}",
            "example : extra.all (fun f => decide (typed hub f)) = true := by decide +kernel",
            "example : schema 66 = some 5 ∧ schema 9 = some 10 ∧ schema 47 = some 3 ∧",
            "    schema 10 = none ∧ schema 20 = none ∧ schema 67 = none := by decide +kernel",
        ]
        # Keep every payload correctly framed, including swaps within one type.
        for key, replacement, pos in [
            (9, slots[11], 0), (10, _tag(8), 1), (31, slots[30], 3),
            (3, _tag(0), 4), (33, slots[47], 5), (47, slots[33], 6),
        ]:
            changed = list(slots)
            changed[key] = replacement
            lines.append(f"example : ¬typed {_image(changed)} extra[{pos}] := by decide +kernel")
        check_bundle(MODEL + "\n".join(lines), ROOT / "formal")

    def test_scalar_slots(self):
        slots = [0] * 45
        for i, value in [(1, 1), (7, 621750500), (12, 1277682305), (21, 151701980),
                         (35, 1414078325), (44, 2904226724)]:
            slots[i] = value
        lines = [
            "def matchesScalars (f : CodeImage.File) :=",
            "  scalars.all fun p => CodeBinding.scalar f p.1 == some p.2",
            f"example : matchesScalars {_image(slots)} = true := by decide +kernel",
        ]
        for index, replacement in [(0, 1), (1, _path("One")), (35, slots[21])]:
            changed = list(slots)
            changed[index] = replacement
            lines.append(f"example : matchesScalars {_image(changed)} = false := by decide +kernel")
        check_bundle(MODEL + "\n".join(lines), ROOT / "formal")

    def test_entrypoints_and_effects(self):
        check_bundle(MODEL + """
def roots : List CodeImage.Root := [
  ⟨"deposit_and_mint",3220,3⟩,⟨"burn_and_redeem",732,5⟩,
  ⟨"claim_fees",2320,1⟩,⟨"set_target_tolerance_bps",12296,0⟩]

example : methods.all (named roots) = true := by decide +kernel
example : named [⟨"deposit_and_mint",805,3⟩] .deposit = false := by decide +kernel
example : named [⟨"deposit_and_mint",3220,1⟩] .deposit = false := by decide +kernel
example : named [⟨"burn_and_redeem",732,3⟩] .burn = false := by decide +kernel
example : named [⟨"claim_fees",2320,17⟩] .claim = false := by decide +kernel
example : named [⟨"claim_fees",2320,9⟩] .claim = false := by decide +kernel
example : named [⟨"set_target_tolerance_bps",12296,1⟩] .tolerance = false := by decide +kernel
example : named [⟨"target_tolerance_bps",12296,0⟩] .tolerance = false := by decide +kernel
""", ROOT / "formal")
