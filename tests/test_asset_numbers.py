# SPDX-License-Identifier: Apache-2.0
"""Source and comparison controls for V1 numeric string leaves."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_asset_numbers as numbers


class AssetNumbers(unittest.TestCase):
    def test_oracle(self):
        unit = 10**28
        edge = 2**511
        samples = numbers.cases()
        self.assertEqual(len(samples), len(set(samples)))
        for text, expected in [
            ("0", "0 0 0"), ("1", f"1 {unit} {unit}"), ("-7", f"-7 {-7*unit} -"),
            ("1.25", f"- {125*10**26} {125*10**26}"), ("-0.001", f"- {-10**25} -"),
            ("0." + "0"*27 + "1", "- 1 1"), (str(-edge), f"{-edge} {-edge * unit} -"),
            (str(edge-1), f"{edge-1} {(edge-1)*unit} {(edge-1)*unit}"),
        ]:
            with self.subTest(text=text):
                self.assertIn(text, samples)
                self.assertEqual(numbers.oracle(text), expected)
        for text in [str(edge), str(-edge-1), "0." + "0"*28 + "1", "-0", "+1", "01",
                     "1\n", "1 ", "１", "1.0", "1e3", ".1", "1.", ""]:
            with self.subTest(text=text):
                self.assertEqual(numbers.oracle(text), "- - -")

    def test_scale_and_mantissa_edges(self):
        samples = set(numbers.cases())
        edge = 2**511
        for d in range(1, 29):
            for m in (edge - 1, edge, edge + 1):
                value = str(m)[:-d] + "." + str(m)[-d:]
                units = m * 10**(28 - d)
                self.assertTrue({value, "-" + value} <= samples)
                self.assertEqual(numbers.oracle(value), f"- {units} {units}" if m < edge else "- - -")
                self.assertEqual(numbers.oracle("-" + value), f"- {-units} -" if m <= edge else "- - -")

    def test_comparison_rejects_mismatch(self):
        samples = ["0", "-0", "0." + "0"*27 + "1"]
        rows = ["0 0 0", "- - -", "- 1 1"]
        numbers.compare(samples, rows)
        for changed in [rows[:-1], rows * 2, rows[::-1], ["0 0 0"] * 3,
                        [*rows[:-1], "- 1 -"], [*rows[:-1], "- 10 10"]]:
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                numbers.compare(samples, changed)

    def test_source_drift(self):
        root = subprocess.check_output(
            ["zsh", "-c", 'source scripts/common.sh; print -r -- "$SORASWAP_IROHA_ROOT"'],
            cwd=ROOT, text=True)
        original = numbers.sources(Path(root.strip()))
        numbers.check(original)
        for key, old, new in [
            ("model", "-(2 ^ 511) ≤ m", "-(2 ^ 511) < m"),
            ("model", "ds.all Char.isDigit", "true"),
            ("model", "m.repr = s", "True"),
            ("model", "p.2 ≤ 28", "p.2 < 28"),
            ("model", "render z = s", "True"),
            ("model", "28 - p.2", "28 + p.2"),
            ("model", "if 0 ≤ z then some z.toNat", "if True then some z.toNat"),
            ("model", "∃ d, LedgerScale.AtScale d q", "True"),
            ("model", "quantity t = some q) : s = t", "quantity t = some q) : True"),
            ("scale", "m * 10 ^ 28 = x * 10 ^ scale", "True"),
            ("arguments", "value.as_str().ok_or", "value.as_u64().ok_or"),
            ("arguments", "parsed.to_string() != raw", "false"),
            ("arguments", "encode_int(&decode_int(value)?)", "encode_int(&value)"),
            ("arguments", "Quantity::try_from_numeric(decode_numeric(value)?)", "decode_numeric(value)"),
            ("arguments", "encode_leaf_atom(kind, value)", "encode_other(kind, value)"),
            ("arguments", "object.len() != schema.fields.len()", "false"),
            ("arguments", "object.get(&field.name)", "object.get(&other)"),
            ("tlv", "IntValueV1::prepare_frame(value)", "other(value)"),
            ("bigint", "MAX_BITS: usize = 4_096", "MAX_BITS: usize = 256"),
            ("bigint", "Some(magnitude_bits - 1)", "Some(magnitude_bits)"),
            ("numeric", "MAX_MANTISSA_BITS: usize = 512", "MAX_MANTISSA_BITS: usize = 513"),
            ("numeric", "MAX_DECIMAL_SCALE: u32 = 28", "MAX_DECIMAL_SCALE: u32 = 27"),
            ("numeric", "prepared_numeric::parse_ordinary(source)", "alternative(source)"),
            ("numeric", "if value.mantissa.is_negative()", "if false"),
            ("numeric", "digits.len() - scale", "digits.len()"),
            ("scan", "digit_count - removed", "digit_count"),
            ("scan", "scale > MAX_DECIMAL_SCALE", "scale >= MAX_DECIMAL_SCALE"),
            ("scan", "high < 0x80", "high <= 0x80"),
            ("frame", "mantissa_len > MAX_MANTISSA_BYTES", "mantissa_len >= MAX_MANTISSA_BYTES"),
            ("frame", "validated_int_mantissa_len(value)?", "32"),
            ("frame", "Self(value.canonicalize_decimal()?)", "Self(value)"),
        ]:
            with self.subTest(source=key, change=old):
                self.assertIn(old, original[key])
                with self.assertRaises(ValueError):
                    numbers.check({**original, key: original[key].replace(old, new)})


if __name__ == "__main__":
    unittest.main()
