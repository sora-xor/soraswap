"""Source-drift controls for the two DLMM bin price implementations."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_bin_price as proof


class BinPriceProjection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pool = proof.POOL.read_text()
        cls.router = proof.ROUTER.read_text()
        cls.model = proof.MODEL.read_text()

    def change(self, source, marker, old, new):
        head, sep, tail = source.partition(marker)
        self.assertTrue(sep)
        self.assertIn(old, tail)
        return head + sep + tail.replace(old, new, 1)

    def test_both_projections_match_the_current_model(self):
        pool = proof.extract(self.pool, "DlmmPool")
        self.assertEqual(set(pool), {
            "scale", "cap", "factor", "mul", "inverse", "selected", "loop", "valid", "price",
        })
        self.assertEqual(pool, proof.extract(self.router, "DlmmRouter"))
        proof.check(self.pool, self.router, self.model)
        proof.check(self.pool.replace("range(18)", "range( /* iterations */ 18 )"),
                    self.router.replace("20_000", "20000"), self.model)

    def test_each_contract_binds_guards_and_absolute_value(self):
        for name, source in (("DlmmPool", self.pool), ("DlmmRouter", self.router)):
            guard = "fn assert_valid_bin"
            changes = [
                (guard, "bin_step > 0", "bin_step >= 0"),
                (guard, "bin_step <= 100_000", "bin_step <= 100_001"),
                (guard, "bin_id >= -200_000", "bin_id >= -200_001"),
                (guard, "bin_id <= 200_000", "bin_id < 200_000"),
                ("fn abs_int(", "value < 0", "value > 0"),
                ("fn abs_int(", "return 0 - value;", "return value;"),
                ("fn bin_price(", "int bin_id, int bin_step", "int bin_step, int bin_id"),
                ("fn bin_price(", "var n = abs_int(bin_id);", "var n = abs_int(bin_step);"),
            ]
            if name == "DlmmPool":
                changes.extend([
                    ("fn bin_price(", "assert_valid_bin_id(bin_id);", ""),
                    ("fn bin_price(", "assert_valid_bin_step(bin_step);", "assert_valid_bin_step(bin_id);"),
                    ("fn bin_price(", "invariant(power <= 20_000)", "invariant(power <= 30_000)"),
                ])
            else:
                changes.append(("fn bin_price(", "bin_id: bin_id, bin_step: bin_step",
                                "bin_id: bin_step, bin_step: bin_id"))
            for marker, old, new in changes:
                with self.subTest(contract=name, mutation=old):
                    changed = self.change(source, marker, old, new)
                    inputs = (changed, self.router) if name == "DlmmPool" else (self.pool, changed)
                    with self.assertRaises(ValueError):
                        proof.check(*inputs, self.model)
            with self.assertRaises(ValueError):
                proof.extract(source.replace("fn abs_int(", "fn abs_int() {} fn abs_int("), name)

    def test_price_loop_and_each_floor_are_checked_independently(self):
        changes = (
            ("fn bin_price(", "scale + decimal::from_int", "scale - decimal::from_int"),
            ("fn bin_price(", "var decimal power = 1;", "var decimal power = 0;"),
            ("fn bin_price(", "if n == 0 { break; }", "if n == 1 { break; }"),
            ("fn bin_price(", "if n % 2 == 1", "if n % 2 == 0"),
            ("power = power.mul_div_round(", "multiplier: factor", "multiplier: power"),
            ("power = power.mul_div_round(", "divisor: 1.0", "divisor: 2.0"),
            ("power = power.mul_div_round(", "scale: 28", "scale: 27"),
            ("power = power.mul_div_round(", "Rounding::floor", "Rounding::ceil"),
            ("fn bin_price(", "power <= 20_000,", "power < 20_000,"),
            ("fn bin_price(", "n = n / 2;", "n = n / 3;"),
            ("n = n / 2;", "if n > 0", "if n >= 0"),
            ("factor = factor.mul_div_round(", "multiplier: factor", "multiplier: power"),
            ("factor = factor.mul_div_round(", "Rounding::floor", "Rounding::ceil"),
            ("fn bin_price(", "factor <= 20_000", "factor <= 20_001"),
            ("fn bin_price(", "if bin_id < 0", "if bin_id > 0"),
            ("return one.div_round(", "divisor: power", "divisor: factor"),
            ("return one.div_round(", "Rounding::floor", "Rounding::ceil"),
            ("fn bin_price(", "return power;", "return factor;"),
            ("fn bin_price(", "var n =", "return factor; var n ="),
        )
        for name, source in (("DlmmPool", self.pool), ("DlmmRouter", self.router)):
            for marker, old, new in changes:
                with self.subTest(contract=name, after=marker, mutation=old):
                    changed = self.change(source, marker, old, new)
                    with self.assertRaises(ValueError):
                        proof.extract(changed, name)

    def test_equal_contracts_can_still_disagree_with_lean(self):
        # Identical changes in the contracts evade a mere pool/router diff.
        for old, new, definition in (
            ("1_000_000", "100_000", "factor"),
            ("range(18)", "range(17)", "price"),
            ("20_000", "20_001", "cap"),
            ("scale: 28", "scale: 27", "scale"),
            ("bin_id <= 200_000", "bin_id <= 199_999", "valid"),
        ):
            with self.subTest(mutation=old):
                pool, router = (s.replace(old, new) for s in (self.pool, self.router))
                self.assertEqual(proof.extract(pool, "DlmmPool"), proof.extract(router, "DlmmRouter"))
                with self.assertRaisesRegex(ValueError, f"Lean definition {definition}"):
                    proof.check(pool, router, self.model)

    def test_rejects_drift_in_lean_declarations(self):
        for old, new in (
            ("x * y / scale", "x * y / scale + 1"),
            ("scale * scale / x", "scale / x"),
            ("then mul p f else p", "then mul p p else p"),
            ("if cap < g then none", "if cap ≤ g then none"),
            ("else loop fuel (n / 2) g q", "else loop fuel (n / 2) f q"),
            ("if id < 0 then inverse", "if id > 0 then inverse"),
            ("def cap : Nat := 20_000 * scale",
             "/- def cap : Nat := 20_000 * scale -/\ndef cap : Nat := 30_000 * scale"),
        ):
            with self.subTest(mutation=old):
                self.assertIn(old, self.model)
                with self.assertRaises(ValueError):
                    proof.check(self.pool, self.router, self.model.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
