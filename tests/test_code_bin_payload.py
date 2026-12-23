# SPDX-License-Identifier: Apache-2.0
"""Ordered quote_bin text fields at the ABI and numeric boundaries."""
import json
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeBinPayload
open SoraSwap SoraSwap.CodeBinPayload
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option Elab.async false
"""


def _quantity(ticks):
    return ("0." + str(ticks).zfill(28)).rstrip("0")


FIELDS = [
    ("reserve_base", _quantity(80)), ("reserve_quote", _quantity(400)),
    ("amount_in", _quantity(200)), ("fee_pips", "10000"), ("bin_id", "-1"),
    ("bin_step", "100000"), ("input_is_base", "1"), ("min_reserve_base", "0"),
    ("min_reserve_quote", _quantity(10)), ("bin_liquidity_cap", "0"),
]


def _fields(entries):
    return "[" + ",".join(f"({json.dumps(k)},{json.dumps(v)})" for k, v in entries) + "]"


class BinPayloadTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBinPayload")

    def test_signed_fractional_quote(self):
        raw = json.dumps(dict(FIELDS), separators=(",", ":"))
        check_bundle(MODEL + f"""
def xs : AssetPayload.Fields := {_fields(FIELDS)}
def raw : String := {json.dumps(raw)}
""" + """
def args : CodeBinEval.Arguments := ⟨80,400,200,10000,-1,100000,1,0,10,0⟩
def env : CodeBinEval.Host := ⟨id,fun _ => some none,fun _ _ => 0,fun _ _ _ _ => none⟩
theorem decoded : decode xs = some args := by decide +kernel
example : compact (some raw) = some args := by decide +kernel
example : decode (fields args) = some args :=
  roundTrip (CodeBinPayload.exact.mp decoded).1
example {f : CodeImage.File} (ok : CodeBinBundle.Checked f) : call f env xs = some 179 := by
  rw [refines ok env decoded]
  decide +kernel
example {f : CodeImage.File} (ok : CodeBinBundle.Checked f)
    (hosts : Privacy.Secrets → CodeBinEval.Host)
    (stable : ∀ i j, scales (hosts i) = scales (hosts j)) :
    ∀ i j, call f (hosts i) xs = call f (hosts j) xs := independent ok hosts stable xs
""", ROOT / "formal")

    def test_malformed_or_out_of_range(self):
        variants = [FIELDS[:-1], FIELDS + [FIELDS[0]], [FIELDS[1], FIELDS[0], *FIELDS[2:]]]
        for index, value in (
            (0, "-1"), (1, "1.00"), (2, "0." + "0" * 28 + "1"),
            (2, str(2**511)), (3, "1.5"), (4, "-0"), (4, str(-(2**511) - 1)),
            (5, str(2**511)), (6, "01"), (9, "+0"),
        ):
            changed = FIELDS.copy()
            changed[index] = (FIELDS[index][0], value)
            variants.append(changed)
        cases = [f"example : decode {_fields(v)} = none := by decide +kernel" for v in variants]
        check_bundle(MODEL + "\n".join(cases), ROOT / "formal")
