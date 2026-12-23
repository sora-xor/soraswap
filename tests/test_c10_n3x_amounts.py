# SPDX-License-Identifier: Apache-2.0
"""Kernel checks for the N3x quantity slots and their C10 calling convention."""
import os
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import c10_header
from check_asset_access import check_bundle, theorem_audit


class N3xAmounts(unittest.TestCase):
    def test_amount_slots(self):
        build_lean_modules("SoraSwap.CodeC10N3xAmounts")
        source = """
import Lean
import SoraSwap.CodeC10N3xAmounts
open SoraSwap SoraSwap.CodeC10N3xAmounts

def values : CodeFacts.Word → Option Nat
  | .pair .output (.num i) => some (10+i)
  | _ => none

theorem mapped :
    localValues .burn values = [some 10,some 11,some 12,some 13,some 14,some 15] ∧
    localValues .mint values = [some 10,some 11,some 12,some 13] ∧
    supplied (.deposit 5 7 9) .mint
      (fun k => match k with
        | .reg 24 => some (.param 0) | .reg 23 => some (.param 1)
        | .reg 9 => some (.param 2) | _ => none) inputReg = some [5,7,9] ∧
    supplied (.burn 8) .mint (fun _ => some (.param 1)) inputReg = none ∧
    CodeC10Resolved.decode (job .burn) (result .burn 3) = none ∧
    CodeC10Resolved.decode (job .mint) (result .mint 1) = none := by decide +kernel
"""
        check_bundle(source + theorem_audit(("mapped",)), ROOT / "formal")

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
    def test_caller_and_helper_windows(self):
        build_lean_modules("SoraSwap.CodeC10N3xAmounts")
        raw = (Path(os.environ["SORASWAP_C10_ARTIFACTS"]) / "n3x/n3x_hub.to").read_bytes()
        _, offset, _ = c10_header.parse(raw)
        source = f"""
import Lean
import SoraSwap.CodeC10N3xAmounts
open SoraSwap SoraSwap.CodeC10N3xAmounts
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
set_option Elab.async false
def original : CodeC10Image.File := ⟨"n3x.n3x_hub",{len(raw)},0x{raw[::-1].hex()},{offset}⟩
def word (pc : Nat) := CodeFlow.fetch (CodeC10Image.text original) pc
def change (pc w : Nat) : CodeC10Image.File :=
  let shift := 8 * original.offset + 32 * pc
  {{original with raw := (original.raw - (word pc <<< shift)) + (w <<< shift)}}

theorem windows :
    checkCaller original .burn = true ∧ checkCaller original .mint = true ∧
    checkHelper original .burn = true ∧ checkHelper original .mint = true := by decide +kernel

-- Input count, output width, argument order, payout copy, last fee copy.
theorem badCaller :
    checkCaller (change 886 (word 859)) .mint = false ∧
    checkCaller (change 263 (word 256)) .burn = false ∧
    checkCaller (change 883 (word 883 + 524288)) .mint = false ∧
    checkCaller (change 267 (word 267 - 8)) .burn = false ∧
    checkCaller (change 897 (word 895)) .mint = false := by decide +kernel

-- Swapped payout and fee source, wrong width, wrong parameter, skipped store.
theorem badHelper :
    checkHelper (change 2850 (word 2850 - 524288)) .burn = false ∧
    checkHelper (change 2312 (word 859)) .mint = false ∧
    checkHelper (change 1979 (word 1979 - 8)) .mint = false ∧
    checkHelper (change 2848 0x46000003) .burn = false := by decide +kernel
"""
        check_bundle(source + theorem_audit(("windows", "badCaller", "badHelper")), ROOT / "formal")
