# SPDX-License-Identifier: Apache-2.0
"""Executable decimal classifier and drift checks for ratios and option payouts."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_exact_pips as pips


class ExactPips(unittest.TestCase):
    def test_classes_and_limits(self):
        build_lean_modules("SoraSwap.ExactPips")
        # Representatives of all reduced denominators, plus both sides of 1.
        values = [1_000_000 // (2**i * 5**j) for i in range(7) for j in range(7)]
        values += [999_999, 1_000_001, 1_100_000]
        program = """import SoraSwap.ExactPips
open SoraSwap.ExactPips.Projection
example : classify 3 = none := by decide +kernel
example : classify 128 = none := by decide +kernel
#eval """ + json.dumps(values) + """.map fun n =>
  match divide n with
  | some (q,s) => [q,s]
  | none => []
"""
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for n, pair in zip(values, json.loads(result.stdout), strict=True):
            scale = next(k for k in range(7) if n * 10**k % 1_000_000 == 0)
            self.assertEqual(pair, [n * 10**scale // 1_000_000, scale])

    def test_reject_changed_classifier_and_operands(self):
        root = subprocess.check_output(
            ["zsh", "-c", 'source scripts/common.sh; print -r -- "$SORASWAP_IROHA_ROOT"'],
            cwd=ROOT, text=True)
        original = pips.sources(Path(root.strip()))
        pips.check(*original)
        for source, before, after in [
            ("lean", "strip 5 6", "strip 3 6"),
            ("markets", "d / Nat.gcd n d", "d / 10"),
            ("vm", "decimal_exact_division_observed(vm, &lhs, &rhs)",
             "decimal_exact_division_observed(vm, &rhs, &lhs)"),
            ("numeric", "factors_two.max(factors_five)", "factors_two.min(factors_five)"),
            ("numeric", "MAX_DECIMAL_SCALE: u32 = 28", "MAX_DECIMAL_SCALE: u32 = 5"),
            ("router", "scale - decimal::from_int(fee_pips)", "scale + decimal::from_int(fee_pips)"),
            ("shout", "max (floor : Int) level", "min (floor : Int) level"),
            ("shout", "divide 10_000 bps", "divide 1_000 bps"),
            ("shout", "store (MarketRatios.Projection.amount q tick r)", "some q"),
            ("shout", "t.multiplier ≤ diff.toNat", "t.strike ≤ diff.toNat"),
            ("shout", "then some locked", "then some q"),
            ("outperformance", "q < 100_000_000", "q ≤ 100_000_000"),
            ("outperformance", "store (down (q * factor)", "store (down (q + factor)"),
            ("numeric", "self.mantissa.inner() * other.mantissa.inner()",
             "self.mantissa.inner() + other.mantissa.inner()"),
            ("numeric", "self.mantissa.inner() * multiplier.mantissa.inner()",
             "self.mantissa.inner() + multiplier.mantissa.inner()"),
            ("numeric", "RoundingMode::Floor => direction.is_negative()", "RoundingMode::Floor => true"),
            ("numeric", "self.cmp_mul_u64(1, other, 1)", "self.cmp_mul_u64(2, other, 1)"),
            ("numeric", "value.twos_byte_len() <= MAX_MANTISSA_BYTES", "true"),
            ("bigint", "Self::from_inner(&self.inner * &rhs.inner)", "Self::from_inner(&self.inner)"),
            ("vm", "vm.set_register(NUMERIC_RESULT_REGISTER, 0)", "vm.set_register(NUMERIC_RESULT_REGISTER, 1)"),
            ("vm", "let decimal = Numeric::new(value, 0)", "let decimal = Numeric::new(value, 1)"),
            ("syscalls", "SYSCALL_QUANTITY_FROM_INT: u32 = 0x01_0140", "SYSCALL_QUANTITY_FROM_INT: u32 = 0x01_0141"),
            ("vm", "checked_int_result(lhs.checked_mul(&rhs))", "lhs.checked_mul(&rhs)"),
            ("vm", "let divisor = decode_decimal_register(vm, 12)?", "let divisor = decode_decimal_register(vm, 11)?"),
            ("vm", "rounding_mode_at(vm, 14)?", "rounding_mode_at(vm, 13)?"),
            ("vm", "RoundingModeV1::Floor => RoundingMode::Floor", "RoundingModeV1::Floor => RoundingMode::Ceil"),
            ("abi", "2 => Self::Floor", "2 => Self::Ceil"),
            ("abi", "NUMERIC_RESULT_REGISTER: usize = 10", "NUMERIC_RESULT_REGISTER: usize = 11"),
            ("gas", "MAX_DECIMAL_SCALE: u8 = 28", "MAX_DECIMAL_SCALE: u8 = 27"),
            ("syscalls", "0x01_0140..=0x01_0150", "0x01_0140..=0x01_014F"),
            ("host", "return vm.execute_numeric(number)", "return Ok(0)"),
            ("context", "crate::numeric_v1::execute(number, self)", "Ok(0)"),
        ]:
            with self.subTest(source=source, change=before):
                text = getattr(original, source)
                self.assertIn(before, text)
                changed = original._replace(**{source: text.replace(before, after)})
                with self.assertRaises(ValueError):
                    pips.check(*changed)
