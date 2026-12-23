# SPDX-License-Identifier: Apache-2.0
"""Lean checks for the handoff from C10 private calls to asset operands."""
import os
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle, theorem_audit
import c10_header


class PrivateCalls(unittest.TestCase):
    def test_lookup_results(self):
        build_lean_modules("SoraSwap.CodeC10PrivateReads")
        source = """
import Lean
import SoraSwap.CodeC10PrivateReads
open SoraSwap SoraSwap.CodeC10PrivateReads
open CodeRecipes (one indexed)

def db : Snapshot Nat := ⟨fun name _ => if name == "ListingFeeAsset" then 13 else 0,
  fun name _ key => match name, key with
    | "RouteLocalAsset", 5 => some 17
    | "RedemptionMarket", 5 => some 12
    | "MarketNavAsset", 12 => some 19
    | "MarketNavAsset", 6 => some 23
    | _, _ => none⟩

def slot : CodeFacts.Bank
  | .out 0 => some (.param 0)
  | _ => none

theorem lookupChecks :
    expected .inbound db 5 = some 17 ∧ expected .outbound db 5 = some 17 ∧
    expected .inbound db 6 = some 13 ∧ expected .outbound db 6 = some 13 ∧
    expected .nav db 5 = some 19 ∧ expected .nav db 6 = some 23 ∧
    expected .nav db 7 = none := by decide +kernel

theorem slotChecks :
    splice 3880 slot (one 3880 1 0) = some (.param 0) ∧
    splice 657 slot (indexed 10 1 19 (one 657 1 0)) = some (indexed 10 1 19 (.param 0)) ∧
    splice 657 slot (one 3880 1 0) = none ∧
    splice 657 slot (one 657 2 0) = none ∧
    splice 657 slot (one 657 1 1) = none ∧
    splice 657 slot (.result 657 1 0 (.pair (.param 1) (.num 0))) = none ∧
    splice 657 (fun _ => none) (one 657 1 0) = none := by decide +kernel
"""
        check_bundle(source + theorem_audit(("lookupChecks", "slotChecks")), ROOT / "formal")

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires current C10 artifacts")
    def test_authority_frames(self):
        build_lean_modules("SoraSwap.CodeC10Authority")
        path = Path(os.environ["SORASWAP_C10_ARTIFACTS"]) / "n3x/n3x_hub.to"
        raw = path.read_bytes()
        _, start, _ = c10_header.parse(raw)
        code = raw[start:]

        def program(pc=None, word=None):
            data = bytearray(code)
            if pc is not None:
                data[4*pc:4*pc+4] = word.to_bytes(4, "little")
            return f"⟨{len(data)//4},0x{data[::-1].hex()}⟩"

        source = f"""
import Lean
import SoraSwap.CodeC10Authority
open SoraSwap SoraSwap.CodeC10Authority
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
set_option Elab.async false
def original : CodeFlow.Text := {program()}
-- Wrong stack slot, clobber of a live register, overlapping store,
-- wrong load, a call to the other helper and missing authority read.
def badSave : CodeFlow.Text := {program(66, 0x31bfc020)}
def clobber : CodeFlow.Text := {program(75, 0x20428000)}
def overlap : CodeFlow.Text := {program(1990, 0x3107c087)}
def badLoad : CodeFlow.Text := {program(2866, 0x30bfc050)}
def redirect : CodeFlow.Text := {program(264, 0x46080000 + 1964 - 264)}
def noRead : CodeFlow.Text := {program(855, 0x60000000)}
theorem originalPaths :
    checkMethod original redeem = true ∧ checkMethod original deposit = true := by
  decide +kernel
theorem rejectedPaths :
    checkFrame badSave 23 63 = false ∧ checkFrame clobber 8 63 = false ∧
    checkFrame overlap 8 1964 = false ∧ checkFrame badLoad 23 2651 = false ∧
    checkMethod redirect redeem = false ∧ checkMethod noRead deposit = false := by
  decide +kernel
"""
        check_bundle(source + theorem_audit(("originalPaths", "rejectedPaths")), ROOT / "formal")
