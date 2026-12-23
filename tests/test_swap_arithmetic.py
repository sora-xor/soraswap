"""DLMM source drift and independent mixed-precision execution examples."""
from fractions import Fraction
import json
import math
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_swap_arithmetic as proof

UNIT = 10**28


def examples():
    # Prices and balances count 10^-28 units. Each list is a visited prefix.
    for base in (True, False):
        for base_scale, quote_scale in ((2, 5), (None, 18), (0, None)):
            c = (base, base_scale, quote_scale, UNIT, UNIT // 4, 0, 3141)
            bins = [(UNIT * 7 // 3, 2 * UNIT, 2 * UNIT), (UNIT, 100 * UNIT, 100 * UNIT)]
            yield c, bins, 5 * UNIT, 3 * UNIT + 1, True
            yield c, bins[:1], 5 * UNIT, 1, False
            yield c, bins[:1], 5 * UNIT, 1, True
            yield c, [(UNIT, UNIT, UNIT // 4)], 5 * UNIT, 0, False
            yield (*c[:5], 3 * UNIT, 0), bins[:1], 5 * UNIT, 0, False
        # Equality is a cap hit. At 50% fees, 3 input units quote one
        # output unit but only 2 are needed. A strict comparison overcharges.
        yield (base, None, None, 0, 0, 0, 500000), [(UNIT, 1, 1)], 3, 1, False
        yield (base, None, None, 0, 0, 0, 999999), [(UNIT, 1, 1)], 999999, 0, False
        yield (base, 8, 8, 0, 0, 0, 0), [(UNIT, UNIT, UNIT)], UNIT + 1, 0, False


def reference(config, bins, amount, min_out, full):
    base, base_scale, quote_scale, min_base, min_quote, cap, fee = config
    ticks = [10**(28 - (28 if s is None else s)) for s in (base_scale, quote_scale)]
    ti, to = ticks if base else reversed(ticks)
    keep = Fraction(1_000_000 - fee, 1_000_000)
    remaining, output, deposits, fees = amount, 0, 0, 0
    for price, rb, rq in bins:
        ri, ro, floor = (rb, rq, min_quote) if base else (rq, rb, min_base)
        ratio = Fraction(price, UNIT) if base else Fraction(UNIT, price)
        available = max(0, ro - floor) // to * to
        if not available:
            continue
        gross = min(remaining, max(0, cap - ri) // ti * ti) if cap else remaining
        paid = math.floor(gross * keep) * ratio // to * to
        if paid >= available:
            net = math.ceil(available / ratio)
            gross = min(gross, math.ceil(net / keep / ti) * ti)
            paid = available
        if paid and gross:
            net = math.floor(gross * keep)
            remaining -= gross
            output += paid
            deposits += net
            fees += gross - net
    used = amount - remaining
    accepted = amount % ti == 0 and used > 0 and (not full or not remaining) and output >= min_out
    return [remaining, output, deposits, fees, used if accepted else 0, output if accepted else 0]


def lean_case(config, bins, amount, min_out, full):
    base, base_scale, quote_scale, min_base, min_quote, cap, fee = config

    def scale(value):
        return "none" if value is None else f"some {value}"

    cfg = (f"⟨{json.dumps(base)}, {scale(base_scale)}, {scale(quote_scale)}, {min_base}, "
           f"{min_quote}, {cap}, {fee}, by decide⟩")
    rows = ", ".join(f"⟨{p}, by decide, {b}, {q}⟩" for p, b, q in bins)
    return f"answer {cfg} [{rows}] {amount} {min_out} {json.dumps(full)}"


class SwapArithmetic(unittest.TestCase):
    def test_lean_matches_exact_fraction_arithmetic(self):
        cases = list(examples())
        program = """
import SoraSwap.SwapArithmetic
open SoraSwap.SwapArithmetic SoraSwap.SwapArithmetic.Projection
def answer (c : Config) (bs : List Snapshot) (amount minOut : Nat) (full : Bool) : List Nat :=
  let p := plan c bs amount
  let result := (run c bs amount minOut full).getD (0, 0)
  [p.remaining, p.output, p.reserves, p.fees, result.1, result.2]
#eval [""" + ",\n".join(lean_case(*case) for case in cases) + "]\n"
        checked = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                 cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertEqual(json.loads(checked.stdout), [reference(*case) for case in cases])

    def test_price_direction_precision_guards_and_debits(self):
        source, model = proof.POOL.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for name, old, new in (
            ("asset_scale", "unwrap_or(28)", "unwrap_or(8)"),
            ("price_impact_bps", "0 - delta", "delta"),
            ("price_impact_bps", "divisor: start_price", "divisor: current_price"),
            ("price_impact_bps", "scale: 12", "scale: 8"),
            ("price_impact_bps", "Rounding::ceil", "Rounding::floor"),
            ("price_impact_bps", "10_000, mode: Rounding::ceil", "10_000, mode: Rounding::floor"),
            ("swap_plan", ") > ImpactCapBps", ") >= ImpactCapBps"),
            ("swap_plan", "bins_visited >= MaxBinsPerSwap", "bins_visited > MaxBinsPerSwap"),
            ("swap_plan", "output < available", "output <= available"),
            ("fee_multiplier", "scale - fee", "scale + fee"),
            ("fee_adjusted_amount", "scale: 28", "scale: 18"),
            ("fee_adjusted_amount", "Rounding::floor", "Rounding::ceil"),
            ("fees_base", "BinFeePotBase.get", "BinFeePotQuote.get"),
            ("fees_quote", "BinFeePotQuote.get", "BinFeePotBase.get"),
            ("bin_share_supply_value", "get(bin_id)", "get(ActiveBin)"),
            ("credit_bin_fee", "BaseAsset == old(BaseAsset)", "BaseAsset == old(QuoteAsset)"),
            ("swap_direction", "implies(require_full_fill == 1", "implies(require_full_fill != 1"),
            ("swap_exact_in", "coin != ((input_asset == old(BaseAsset)", "coin != ((input_asset != old(BaseAsset)"),
            ("swap_exact_in", " + amount_in >=", " + amount_in >"),
            ("swap_exact_in_base", "coin == BaseAsset ? amount_in", "coin == QuoteAsset ? amount_in"),
            ("swap_exact_in_quote", "coin == BaseAsset ? result", "coin == BaseAsset ? amount_in"),
            ("credit_bin_fee", "quantity _ fee, int _ base_input", "int _ base_input, quantity _ fee"),
            ("credit_bin_fee", "if fee == zero_quantity()", "if fee > zero_quantity()"),
            ("credit_bin_fee", "divisor: bin_share_supply_value(id)", "divisor: fee"),
            ("credit_bin_fee", "Rounding::floor", "Rounding::ceil"),
            ("credit_bin_fee", "scale: 28", "scale: 18"),
            ("credit_bin_fee", "base_input == 1", "base_input == 0"),
            ("credit_bin_fee", "fees_base(id)", "fees_quote(id)"),
            ("credit_bin_fee", "BinFeePotQuote[id]", "BinFeePotBase[id]"),
            ("credit_bin_fee", "old.0 + fee", "old.0 - fee"),
            ("credit_bin_fee", "old.1 + growth", "growth"),
            ("available_output", "reserve - minimum", "reserve + minimum"),
            ("swap_output_from_gross", "base_input == 1", "base_input == 0"),
            ("swap_output_from_gross", "multiplier: price", "multiplier: 1.0"),
            ("swap_output_from_gross", "price, scale: output_scale", "price, scale: 28"),
            ("swap_net_for_available", "Rounding::ceil", "Rounding::floor"),
            ("swap_net_for_available", "multiplier: price", "multiplier: available"),
            ("swap_plan", "quantity _ amount_in, quantity _ min_out", "quantity _ min_out, quantity _ amount_in"),
            ("swap_plan", "quantity), 64>)", "quantity), 63>)"),
            ("swap_plan", "64> fills = []", "65> fills = []"),
            ("swap_plan", "range(64)", "range(65)"),
            ("swap_plan", "asset_scale(input_asset)", "asset_scale(output_asset)"),
            ("swap_plan", "MinReserveQuote : MinReserveBase", "MinReserveBase : MinReserveQuote"),
            ("swap_plan", "reserve_base : reserve_quote", "reserve_quote : reserve_base"),
            ("swap_plan", "BinLiquidityCap, reserve_in, input_scale", "BinLiquidityCap, reserve_out, input_scale"),
            ("swap_plan", "if output >= available", "if output > available"),
            ("swap_plan", "scale: input_scale, mode: Rounding::ceil", "scale: input_scale, mode: Rounding::floor"),
            ("swap_plan", "if available > zero_quantity()", "if available >= zero_quantity()"),
            ("swap_plan", "gross_used > zero_quantity() && output", "gross_used > zero_quantity() || output"),
            ("swap_plan", "fills.try_push((current_bin,", "fills.try_push((ActiveBin,"),
            ("swap_plan", "next_in : next_out, base_input == 1 ? next_out : next_in",
             "next_out : next_in, base_input == 1 ? next_in : next_out"),
            ("swap_plan", "net_used)).expect(DlmmPoolError::BinIndexCorrupt)", "net_used))"),
            ("swap_plan", "gross_used - net_used", "gross_used + net_used"),
            ("swap_plan", "reserve_in + net_used", "reserve_in + gross_used"),
            ("swap_plan", "reserve_out - output", "reserve_out - available"),
            ("swap_plan", "amount_remaining - gross_used", "amount_remaining - net_used"),
            ("swap_plan", "amount_out + output", "amount_out - output"),
            ("swap_plan", "return (amount_used, amount_out, fills)", "return (amount_out, amount_used, fills)"),
            ("checked_swap_debit", "require(amount_out >= min_out", "require(amount_out > min_out"),
            ("checked_swap_debit", "amount_used == amount_in", "amount_used <= amount_in"),
            ("swap_direction", "AccountId trader, AccountId recipient", "AccountId recipient, AccountId trader"),
            ("swap_direction", "for fill in plan.2", "for fill in plan.2.reverse()"),
            ("swap_direction", "let id = fill.0", "let id = ActiveBin"),
            ("swap_direction", "BinReserveBase[id] = fill.1", "BinReserveBase[id] = fill.2"),
            ("swap_direction", "last_traded = id", "last_traded = ActiveBin"),
            ("swap_direction", "ActiveBin = last_traded", "ActiveBin = ActiveBin"),
            ("swap_direction", "let amount_used = plan.0", "let amount_used = plan.1"),
            ("swap_direction", "return amount_out", "return amount_used"),
            ("swap_direction", "amount: amount_used", "amount: amount_in"),
            ("swap_direction", "credit_bin_fee(id, fill.3, base_input)", "credit_bin_fee(id, fill.2, 1)"),
            ("swap_direction", "BinReserveQuote[id] = fill.2", "BinReserveQuote[id] = fill.1"),
            ("swap_exact_in_base", "base_input: 1", "base_input: 0"),
            ("swap_exact_in_quote", "require_full_fill: 1", "require_full_fill: 0"),
            ("quote_exact_in", "quantity amount_in, int input_is_base, quantity min_out",
             "quantity min_out, int input_is_base, quantity amount_in"),
            ("quote_exact_in", "authorize(anyone)", "authorize(AssetOps)"),
            ("quote_exact_in", "require_full_fill ? 1 : 0", "require_full_fill ? 0 : 1"),
            ("quote_exact_in", "input_is_base).1", "input_is_base).0"),
        ):
            with self.subTest(function=name, fragment=old):
                start, sep, tail = source.partition("fn " + name + "(")
                self.assertTrue(sep)
                self.assertIn(old, tail.partition("fn ")[0])
                with self.assertRaises(ValueError):
                    proof.check(start + sep + tail.replace(old, new, 1), model)

    def test_swap_limit_and_quote_visibility(self):
        source, model = proof.POOL.read_text(), proof.MODEL.read_text()
        for old, new in (
            ("int max_bins_per_swap,", "quantity max_bins_per_swap,"),
            ("max_bins_per_swap > 0", "max_bins_per_swap >= 0"),
            ("max_bins_per_swap <= 64", "max_bins_per_swap <= 65"),
            ("MaxBinsPerSwap = max_bins_per_swap;", "MaxBinsPerSwap = 64;"),
            ("MaxBinsPerSwap = max_bins_per_swap;", "if false { MaxBinsPerSwap = max_bins_per_swap; }"),
            ("MaxBinsPerSwap = max_bins_per_swap;", "return; MaxBinsPerSwap = max_bins_per_swap;"),
            ("MaxBinsPerSwap = max_bins_per_swap;", "max_bins_per_swap += 1; MaxBinsPerSwap = max_bins_per_swap;"),
            ("PoolInitialized = 1;", "PoolInitialized = 1; MaxBinsPerSwap += 1;"),
            ("view fn quote_exact_in(", "kotoage fn quote_exact_in("),
            ("view fn execution_account()", "kotoage fn execution_account()"),
            ("return context::seiyaku_subject();", "return context::authority();"),
            ("int input_is_base, quantity min_out, bool require_full_fill,",
             "int input_is_base, quantity min_out, int require_full_fill,"),
        ):
            with self.subTest(change=new):
                self.assertEqual(source.count(old), 1)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new), model)

    def test_lean_fill_shape_branch_and_order(self):
        source, model = proof.POOL.read_text(), proof.MODEL.read_text()
        execution = proof.EXECUTION_MODEL.read_text()
        for old, new in (
            ("limit ≤ 64", "limit ≤ 65"),
            ("  base : Nat\n  quoteReserve : Nat", "  quoteReserve : Nat\n  base : Nat"),
            ("then nextIn else nextOut", "then nextOut else nextIn"),
            ("gross - net⟩", "net⟩"),
            ("if 0 < used ∧ 0 < paid then", "if 0 < used ∨ 0 < paid then"),
            ("record p k used paid :: writes p ks (amount - used)",
             "writes p ks (amount - used) ++ [record p k used paid]"),
            ("writes p (keys p amount) amount", "writes p (keys p amount).reverse amount"),
        ):
            with self.subTest(lean=old):
                self.assertIn(old, execution)
                with self.assertRaises(ValueError):
                    proof.check(source, model, execution_model=execution.replace(old, new, 1))

    def test_lean_projection_tracks_literals_and_guard_changes(self):
        source, model = proof.POOL.read_text(), proof.MODEL.read_text()
        changed = source.replace("if output >= available", "if output > available")
        self.assertIn("if out > payable", proof.extract(changed))
        for old, new in (("net * b.price", "net * unit"), ("s.getD 28", "s.getD 0"),
                         ("Pricing.up (available", "Pricing.down (available"),
                         ("gross - net", "gross + net")):
            with self.subTest(lean=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new, 1))

    def test_fee_projection_tracks_growth_and_side_changes(self):
        source, fees = proof.POOL.read_text(), proof.FEE_MODEL.read_text()
        changed = source.replace("old.1 + growth", "old.1 - growth")
        self.assertIn("b.growth - growth", proof.projections(changed)[1])
        with self.assertRaises(ValueError):
            proof.check(changed, proof.MODEL.read_text(), fees)
        for old, new in (("fee * 10^28", "fee * 10^18"), ("b.pot + fee", "b.pot - fee"),
                         ("replay direction k ws (if w.key = k", "replay direction k ws (if w.key ≠ k"),
                         ("credit base w.fee", "credit quote w.fee"), ("else credit quote", "else quote")):
            with self.subTest(lean=old):
                self.assertIn(old, fees)
                with self.assertRaises(ValueError):
                    proof.check(source, proof.MODEL.read_text(), fees.replace(old, new, 1))

    def test_lean_fee_replay_and_unassigned_remainders(self):
        cases, expected = [], []
        for base in (True, False):
            for shares, fee in ((1, 0), (3, 1), (3 * UNIT, 2), (3 * UNIT, 3), (17, 2 * UNIT)):
                cases.append(f"answer {json.dumps(base)} {shares} {fee}")
                growth, remainder = divmod(fee * UNIT, shares)
                expected.append([9, 7 + (fee if base else 0), 10 + (growth if base else 0),
                                 12, 11 + (0 if base else fee), 15 + (0 if base else growth),
                                 fee * UNIT - remainder, remainder])
        program = """
import SoraSwap.SwapFees
open SoraSwap SoraSwap.SwapFees
def answer (base : Bool) (shares fee : Nat) : List Nat :=
  let old : Sides := fun side =>
    if side then ⟨1, 7, 10, shares, [⟨shares, 10, 0⟩]⟩
    else ⟨2, 11, 15, shares, [⟨shares, 15, 0⟩]⟩
  let new := replay base 2 [⟨1, 21, 22, 23⟩, ⟨2, 9, 12, fee⟩, ⟨3, 31, 32, 33⟩] old
  [(new true).reserve, (new true).pot, (new true).growth,
   (new false).reserve, (new false).pot, (new false).growth,
   BinFees.owed (new base).growth (new base).positions, remainder (old base) fee]
#eval [""" + ",\n".join(cases) + "]\n"
        checked = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                 cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertEqual(json.loads(checked.stdout), expected)


if __name__ == "__main__":
    unittest.main()
