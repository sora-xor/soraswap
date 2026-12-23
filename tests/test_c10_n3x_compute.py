# SPDX-License-Identifier: Apache-2.0
"""Lean regression checks for the C10 N3x arithmetic and its image bindings."""
import os
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import c10_header
from check_asset_access import check_bundle, theorem_audit
from check_numeric_frame import crc64
from code_header import _fields


class N3xCompute(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
    def test_quote_programs(self):
        build_lean_modules("SoraSwap.CodeC10N3xCompute")
        raw = (Path(os.environ["SORASWAP_C10_ARTIFACTS"]) / "n3x/n3x_hub.to").read_bytes()
        _, offset, _ = c10_header.parse(raw)
        base = 56 + int.from_bytes(raw[52:56], "little")

        def image(data):
            self.assertEqual(c10_header.parse(data)[1], offset)
            return f'⟨"n3x.n3x_hub",{len(data)},0x{data[::-1].hex()},{offset}⟩'

        def replace_literal(index, replacement):
            # Copy a whole valid pointer of the same width, including its digest.
            def start(i):
                pos = base + 16 + 8 * i
                self.assertEqual(raw[pos + 7], 0)
                return base + int.from_bytes(raw[pos:pos + 7], "little")

            def item(i):
                pos = start(i)
                return raw[pos:pos + 39 + int.from_bytes(raw[pos + 3:pos + 7], "big")]

            old, new = item(index), item(replacement)
            self.assertEqual((len(old), old[:3]), (len(new), new[:3]))
            self.assertNotEqual(old, new)
            return raw[:start(index)] + new + raw[start(index) + len(old):]

        # Alter only the last result type in mint_terms from quantity to int.
        # Keep the CNTR checksum and all row sizes valid.
        metadata = raw[96:base]
        table = _fields(metadata, 14)[9]
        rows = _fields(table[8:], int.from_bytes(table[:8], "little"))
        mint, = [row for row in rows if int.from_bytes(_fields(row, 4)[0], "little") == 4 * 1964]
        self.assertEqual(metadata.count(mint), 1)
        self.assertEqual(mint[-2:], bytes([5, 2]))
        changed = metadata.replace(mint, mint[:-1] + bytes([0]))
        wrong_type = raw[:87] + crc64(changed).to_bytes(8, "little") + raw[95:96] + changed + raw[base:]

        source = f"""
import Lean
import SoraSwap.CodeC10N3xCompute
open SoraSwap SoraSwap.CodeC10N3xCompute
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
set_option Elab.async false

def original : CodeC10Image.File := {image(raw)}
def word (pc : Nat) := CodeFlow.fetch (CodeC10Image.text original) pc
def change (pc w : Nat) : CodeC10Image.File :=
  let shift := 8 * original.offset + 32 * pc
  {{original with raw := (original.raw - (word pc <<< shift)) + (w <<< shift)}}

theorem completeImage : check original = true := by decide +kernel
theorem principalRoots :
    extract original 1964 = some CodeQuoteTable.mint ∧
    extract original 2651 = some CodeQuoteTable.redemption ∧
    resolve 2038 = some (1964,2038) ∧ resolve 2821 = some (2651,2821) := by decide +kernel

-- These are still extractable programs. Their expressions must differ.
def changedProgram (file : CodeC10Image.File) (pc : Nat) (expected : CodeQuoteIR.Program) :=
  (extract file pc).any fun p => decide (p ≠ expected)

-- Flip the initialization branch. Redirect the fee call to another
-- checked helper with three inputs and one output.
theorem controlChanges :
    word 43 = 0x40480004 ∧ word 1291 = 0x4608000e ∧
    changedProgram (change 43 0x41480004) 26 CodeQuoteTable.initialized = true ∧
    changedProgram (change 1291 (0x46080000 + 2928 - 1291)) 1242 CodeQuoteTable.depositFee = true := by
  decide +kernel

-- Add the redemption fee instead of subtracting it. Load the third
-- redemption leg's fee into the local intended for the payout.
theorem amountChanges :
    word 2635 = 0x60010144 ∧ word 2847 = 0x30b7c090 ∧
    changedProgram (change 2635 0x60010143) 2580 CodeQuoteTable.leg = true ∧
    changedProgram (change 2847 0x30b7c098) 2651 CodeQuoteTable.redemption = true := by
  decide +kernel

def wrongField : CodeC10Image.File := {image(replace_literal(22, 23))}
def wrongNumber : CodeC10Image.File := {image(replace_literal(13, 6))}
def wrongType : CodeC10Image.File := {image(wrong_type)}

-- BasketUsdt now names BasketUsdc. The default scale now reads 1.
-- The changed CS1 row has the same number and order of output nodes.
theorem bindings :
    typed original CodeQuoteLiterals.fields[1] = true ∧
    typed wrongField CodeQuoteLiterals.fields[1] = false ∧
    numeric original CodeQuoteLiterals.numbers[1] = true ∧
    numeric wrongNumber CodeQuoteLiterals.numbers[1] = false ∧
    abi original (1964,2038) = true ∧ abi wrongType (1964,2038) = false := by
  decide +kernel
"""
        names = ("completeImage", "principalRoots", "controlChanges", "amountChanges", "bindings")
        check_bundle(source + theorem_audit(names), ROOT / "formal")
