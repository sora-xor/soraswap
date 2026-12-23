# SPDX-License-Identifier: Apache-2.0
"""Canonical N3x quote literals and independently framed substitutions."""
from pathlib import Path
from struct import pack
import sys
import unittest

from lean_test_support import build_lean_modules
from test_code_binding import PATH, SCHEMA, _file, _frame, _pointer
from test_code_header import _flip

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle
from check_numeric_frame import vector

MODEL = """
import SoraSwap.CodeQuoteLiterals
open SoraSwap SoraSwap.CodeQuoteLiterals
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
"""


def _number(kind, value, scale=0):
    row = vector(kind, value, None if kind == "int" else scale)
    return bytes.fromhex(row["envelope_hex"])


def _state(index, name, schema, code):
    slots = [0] * (1 + max(index, schema))
    slots[index] = _pointer(_frame(PATH, bytes([len(name)]) + name.encode()))
    slots[schema] = _pointer(_frame(SCHEMA, pack("<Q", 8) + b"KSV1\x01\x00\x05" + bytes([code]), 0))
    return _file(*slots).replace('"sample"', "CodeRecipes.hub")


class CodeQuoteLiteralsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeQuoteLiterals")

    def test_numeric_pointers(self):
        slots = [0] * 84
        for i, kind, value in [
            (6, "int", 1), (13, "int", 28), (20, "quantity", 0), (55, "int", 0),
            (59, "int", 10000), (75, "quantity", 10**46),
            (51, "decimal", 10000), (53, "decimal", 1), (83, "decimal", 10**28),
        ]:
            slots[i] = _number(kind, value)
        lines = [
            f"def nums : CodeImage.File := {_file(*slots)}",
            "example : numbers.all (fun n => decide (numeric nums n.1 n.2)) = true := by decide +kernel",
        ]
        # Recompute the CRC and digest for type and value changes. For the CRC
        # mutation only, replace the digest to isolate the internal check.
        malformed = [
            (_number("int", 10000), ".decimal,10000,0"),
            (_number("decimal", 10**28, 1), ".decimal,10^28,0"),
            (_number("quantity", 10**46 - 1), ".quantity,10^46,0"),
            (_number("int", 27), ".integer,28,0"),
            (_pointer(_flip(slots[53][7:-32], 31), 18), ".decimal,1,0"),
            (_flip(slots[53], 2), ".decimal,1,0"),
            (_flip(slots[53], 56), ".decimal,1,0"),
        ]
        for i, (pointer, expected) in enumerate(malformed):
            lines.append(f"def bad{i} : CodeImage.File := {_file(pointer)}")
            lines.append(f"example : ¬numeric bad{i} 0 ⟨{expected}⟩ := by decide +kernel")
        check_bundle(MODEL + "\n".join(lines), ROOT / "formal")

    def test_scalar_paths_and_ksv1(self):
        lines = []
        for index, name, schema, code, kind in [
            (2, "TotalN3x", 3, 2, "quantity"),
            (4, "HubInitialized", 5, 0, "integer"),
            (22, "N3xAsset", 23, 8, "asset"),
        ]:
            field = f'⟨{index},"{name}",none,{schema},.{kind}⟩'
            for actual, tag, negate in [(name, code, ""), (name + "X", code, "¬"), (name, 7, "¬")]:
                image = _state(index, actual, schema, tag)
                lines.append(f"example : {negate}typed {image} {field} := by decide +kernel")
        check_bundle(MODEL + "\n".join(lines), ROOT / "formal")
