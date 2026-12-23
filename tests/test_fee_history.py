# SPDX-License-Identifier: Apache-2.0
"""Mutation checks for signed DLMM fee and bin-step histories."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_fee_history as proof


POOL = proof.POOL.read_text()


class FeeHistory(unittest.TestCase):
    def reject(self, old, new):
        self.assertIn(old, POOL)
        changed = POOL.replace(old, new, 1)
        self.assertNotEqual(changed, POOL)
        with self.assertRaises(ValueError):
            proof.check(changed)

    def test_current_contract_and_comments(self):
        proof.check(POOL)
        proof.check(POOL.replace("FeePips = fee_pips;",
                                 "// FeePips += 1; ignored\n        FeePips  =  fee_pips;", 1))

    def test_signed_constructor_guards_and_unconditional_writes(self):
        for old, new in (
            ("int fee_pips,\n        int bin_step,", "int bin_step,\n        int fee_pips,"),
            ("fee_pips >= 0", "fee_pips >= -1"),
            ("fee_pips < 1_000_000", "fee_pips <= 1_000_000"),
            ("bin_step > 0", "bin_step >= 0"),
            ("bin_step <= 100_000", "bin_step <= 100_001"),
            ("assert_valid_fee(fee_pips);", "if fee_pips > 0 { assert_valid_fee(fee_pips); }"),
            ("assert_valid_bin_step(bin_step);", "assert_valid_bin_step(active_bin);"),
            ("FeePips = fee_pips;", "FeePips = impact_cap_bps;"),
            ("BinStep = bin_step;", "if active_bin > 0 { BinStep = bin_step; }"),
            ("RangeGovernorMaxFeePips = fee_pips;", "RangeGovernorMaxFeePips = active_bin;"),
            ("RangeGovernorMaxFeePips = fee_pips;",
             "if active_bin == 0 { return; } RangeGovernorMaxFeePips = fee_pips;"),
            ("FeePips = fee_pips;", "let fee_pips = active_bin; FeePips = fee_pips;"),
        ):
            with self.subTest(change=new):
                self.reject(old, new)

    def test_governor_validation_and_clamp(self):
        for old, new in (
            ("int max_fee_pips,", "quantity max_fee_pips,"),
            ("assert_valid_fee(max_fee_pips);", ""),
            ("assert_valid_fee(max_fee_pips);", "assert_valid_fee(cadence_slots);"),
            ("assert_valid_fee(max_fee_pips);", "if enabled == 1 { assert_valid_fee(max_fee_pips); }"),
            ("RangeGovernorMaxFeePips = max_fee_pips;", "RangeGovernorMaxFeePips = target_active_bin;"),
            ("if FeePips > RangeGovernorMaxFeePips", "if FeePips < RangeGovernorMaxFeePips"),
            ("FeePips = RangeGovernorMaxFeePips;", "FeePips = RangeGovernorMaxFeePips + 1;"),
        ):
            with self.subTest(change=new):
                self.reject(old, new)

    def test_no_extra_slot_writers_or_aliases(self):
        for slot in ("FeePips", "RangeGovernorMaxFeePips", "BinStep"):
            for statement in (f"{slot} = -1;", f"{slot} += 1;", f"let alias = {slot};"):
                with self.subTest(statement=statement):
                    self.reject("renounce_admin_impl();", "renounce_admin_impl(); " + statement)
            with self.subTest(slot=slot):
                self.reject(f"state int {slot};", f"state decimal {slot};")
        self.reject("return (BaseAsset, QuoteAsset, VaultAccount, FeePips, BinStep, ActiveBin);",
                    "return (BaseAsset, QuoteAsset, VaultAccount, BinStep, FeePips, ActiveBin);")
        self.reject("    hajimari(", "    kaizen() { }\n    hajimari(")

    def test_every_division_receives_the_reviewed_operand(self):
        for old, new in (
            ("let fee_pips = FeePips;", "let fee_pips = FeePips + 1;"),
            ("fee_pips: fee_pips,", "fee_pips: 1_000_000,"),
            ("multiplier: fee_multiplier(fee_pips)", "multiplier: fee_multiplier(-fee_pips)"),
            ("divisor: fee_multiplier(fee_pips)", "divisor: fee_multiplier(input_scale)"),
            ("fee_adjusted_amount(amount_in: gross_used, fee_pips: fee_pips)",
             "fee_adjusted_amount(amount_in: gross_used, fee_pips: base_input)"),
            ("(scale - fee) / scale", "(scale - fee) / fee"),
            ("1_000_000.0 - fee", "1_000_000.0 + fee"),
            ("bin_id: active_bin, bin_step: bin_step", "bin_id: active_bin, bin_step: active_bin"),
            ("bin_id: id, bin_step: BinStep", "bin_id: id, bin_step: BinStep + 1"),
            ("bin_id: bin_id, bin_step: BinStep", "bin_id: bin_id, bin_step: BinStep + 1"),
            ("(scale + decimal::from_int(bin_step)) / scale", "(scale + decimal::from_int(bin_step)) / 3"),
        ):
            with self.subTest(change=new):
                self.reject(old, new)

    def test_unchecked_helper_entry_or_call(self):
        for call in ("fee_multiplier(-1)", "fee_adjusted_amount(amount_in: 1.0, fee_pips: -1)",
                     "swap_output_from_gross(1.0, -1, 1.0, 0, 0)", "bin_price(bin_id: 1, bin_step: 1)"):
            with self.subTest(call=call):
                self.reject("renounce_admin_impl();", f"renounce_admin_impl(); {call};")
        self.reject("fn fee_multiplier(int _ fee_pips) -> decimal",
                    "view fn fee_multiplier(int _ fee_pips) authorize(anyone) -> decimal")


if __name__ == "__main__":
    unittest.main()
