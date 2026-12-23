"""Compare the DLMM liquidity projection with exact rational entitlements."""
from fractions import Fraction
import json
import math
from pathlib import Path
import subprocess
import sys
from typing import NamedTuple
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_liquidity as proof
from lean_test_support import build_lean_modules

U = 10**28


class Request(NamedTuple):
    base: int
    quote: int
    tb: int
    tq: int
    price: int
    pips: int = 5300
    cap: int = 0
    minimum: int = 0
    bin: int = -2
    active: int = -2


class Side(NamedTuple):
    reserve: int
    pot: int = 12 * U
    growth: int = U // 8
    total: int = 90 * U
    shares: int = 31 * U
    debt: int = U // 13
    credit: int = U // 9


class Case(NamedTuple):
    r: Request
    b: Side
    q: Side
    burn: int = 7 * U
    launch: bool = False
    reserved: bool = False
    caller: int = 1
    initial: int = -2


def enroll(r, b, q):
    """Use unscaled price and rational fractions until an actual rounding point."""
    if (r.base and r.bin < r.active) or (r.quote and r.bin > r.active) or r.base % r.tb or r.quote % r.tq:
        return None
    price = Fraction(r.price, U)
    before = b.reserve * price + q.reserve
    contributed = r.base * price + r.quote
    fb = fq = 0
    if not b.total:
        minted = math.floor(contributed)
    else:
        if not before:
            return None
        per_share = before / b.total
        gross = math.floor(contributed / per_share)
        weight = Fraction(gross, b.total + gross)
        cb = math.floor((b.reserve + r.base) * weight / r.tb) * r.tb
        cq = math.floor((q.reserve + r.quote) * weight / r.tq) * r.tq
        cost = Fraction(r.pips, 10**6 - r.pips)
        if cb > r.base:
            fq = min(r.quote, math.ceil(max(r.quote - cq, 0) * cost / r.tq) * r.tq)
        elif cq > r.quote:
            fb = min(r.base, math.ceil(max(r.base - cb, 0) * cost / r.tb) * r.tb)
        minted = math.floor((contributed - price * fb - fq) / per_share)
    if minted < max(1, r.minimum) or 0 < r.cap < max(b.reserve + r.base - fb, q.reserve + r.quote - fq):
        return None
    return minted, fb, fq


def reference(case):
    r, b, q, burn, launch, reserved, caller, initial = case
    route = (caller == 1 and reserved and r.bin == initial and r.base and r.quote and not r.minimum
             if launch else not reserved)

    def wire(x, y, src=0, dst=1):
        return [v for asset, amount in ((3, x), (7, y)) if amount for v in (asset, src, dst, amount)]

    def credit(side, growth):
        return side.credit + math.floor(Fraction(side.shares, U) * (growth - side.debt))

    def add(side, amount, fee):
        growth = side.growth + (math.floor(Fraction(fee, side.total) * U) if fee else 0)
        return [side.reserve + amount - fee, side.pot + fee, growth, side.total + minted,
                side.shares + minted, growth, credit(side, growth)]

    deposit = []
    terms = enroll(r, b, q)
    if route and terms:
        minted, fb, fq = terms
        deposit = [minted, fb, fq] + add(b, r.base, fb) + add(q, r.quote, fq) + wire(r.base, r.quote, 1, 0)

    def exit_side(side, tick):
        paid = math.floor(Fraction(burn, side.total) * side.reserve / tick) * tick
        dust = side.reserve - paid if burn == side.total else 0
        return [paid, side.reserve - paid - dust, side.pot + dust, side.growth, side.total - burn,
                side.shares - burn, side.growth, credit(side, side.growth) + dust]

    removal = []
    if 0 < burn <= min(b.total, b.shares):
        base, quote = exit_side(b, r.tb), exit_side(q, r.tq)
        if base[0] or quote[0]:
            removal = base + quote + wire(base[0], quote[0])

    def collect(side, tick):
        available = credit(side, side.growth)
        paid = available - available % tick
        return [paid, side.reserve, side.pot - paid, side.growth, side.total,
                side.shares, side.growth, available - paid]

    base, quote = collect(b, r.tb), collect(q, r.tq)
    payout = (base + quote + wire(base[0], quote[0]) if base[0] or quote[0]
              else [0, *b, 0, *q])
    return [deposit, removal, payout]


def examples():
    for tb, tq, price in ((U, U // 100, 5 * U // 4), (U // 100, U, 7 * U // 8),
                          (1, U // 1000, U + 17), (U // 10**6, 1, U - 31)):
        r = Request(21 * U, 17 * U, tb, tq, price)
        b, q = Side(97 * U + 13), Side(78 * U + 37, growth=U // 10)
        c = Case(r, b, q)
        for request in (r, r._replace(base=0, bin=-3), r._replace(quote=0, bin=-1),
                        r._replace(base=0, bin=-1), r._replace(quote=0, bin=-3),
                        r._replace(pips=0), r._replace(pips=999999, quote=0),
                        r._replace(base=1, quote=1), r._replace(base=0, quote=0)):
            yield c._replace(r=request)
        # Put minimum and cap exactly at, and one unit across, their boundaries.
        one = r._replace(quote=0)
        minted, fee, _ = enroll(one, b, q)
        cap = b.reserve + one.base - fee
        yield c._replace(r=one._replace(minimum=minted, cap=cap))
        yield c._replace(r=one._replace(minimum=minted + 1))
        yield c._replace(r=one._replace(cap=cap - 1))
        yield c._replace(r=r._replace(base=0, quote=41 * U, cap=100 * U))
        empty = Side(0, 0, 0, 0, 0, 0, 0)
        yield Case(r, empty, empty)
        yield Case(r, Side(0), Side(0))
        yield Case(r, b._replace(shares=b.total), q._replace(shares=q.total), burn=b.total)
        yield c._replace(burn=b.shares + 1)
        yield c._replace(burn=0)
        yield c._replace(burn=1)
        yield c._replace(burn=b.shares)
        yield c._replace(b=b._replace(shares=0), q=q._replace(shares=0))
    launch = c._replace(launch=True, reserved=True)
    yield launch
    yield launch._replace(initial=7)
    yield launch._replace(caller=2)
    yield launch._replace(reserved=False)
    yield launch._replace(r=r._replace(minimum=1))
    yield launch._replace(r=r._replace(quote=0))
    yield launch._replace(r=r._replace(base=0))
    yield c._replace(reserved=True)
    # A two-sided zero payout leaves the original checkpoint intact. Once
    # either asset pays, each side must store its updated checkpoint.
    fractional = Side(5 * U, growth=U // 100, debt=0)
    for paid in (0, 1, 2):
        other = fractional._replace(credit=U + 3)
        yield Case(r._replace(tb=U, tq=U), other if paid == 1 else fractional,
                   other if paid == 2 else fractional)


def term(case):
    def side(s):
        return "(makeSide " + " ".join(map(str, s)) + ")"

    flags = " ".join(json.dumps(v) for v in case[3:-1])
    req = "⟨" + ", ".join(map(str, case.r)) + "⟩"
    return f"answer {req} {side(case.b)} {side(case.q)} {flags} ({case.initial})"


PROGRAM = """
import SoraSwap.Liquidity
open SoraSwap SoraSwap.Liquidity SoraSwap.Liquidity.Projection

def makeSide (r p g t n d c : Nat) : Side :=
  ⟨r,p,g,t,[⟨t - n, g, 0⟩],⟨n,d,c⟩,[]⟩
def fields (s : Side) :=
  [s.reserve, s.pot, s.growth, s.total, s.current.shares, s.current.debt, s.current.credit]
def wire (src dst : Fin 3) (x y : Nat) :=
  (pair src dst 3 7 x y).flatMap fun op =>
    match op.action with
    | .transfer a b amount => [op.asset, a.val, b.val, amount]
    | _ => [999]
def exitFields (v : (Side × Nat) × (Side × Nat)) :=
  let ((b,x),(q,y)) := v
  [x] ++ fields b ++ [y] ++ fields q ++ wire 0 1 x y
def answer (r : Request) (b q : Side) (burn : Nat) (launch reserved : Bool)
    (caller : Fin 3) (initial : Int) : List (List Nat) :=
  let addition := if route launch reserved caller 1 initial r then
    match accept r b.reserve q.reserve b.total with
    | none => []
    | some t =>
      [t.minted, t.fb, t.fq] ++ fields (deposit b r.base t.fb t.minted) ++
        fields (deposit q r.quote t.fq t.minted) ++ wire 1 0 r.base r.quote
    else []
  let removal := (withdraw b q burn r.baseTick r.quoteTick).map exitFields
  [addition, removal.getD [], exitFields (collectPair b q r.baseTick r.quoteTick)]
"""


class Liquidity(unittest.TestCase):
    def test_lean_against_exact_entitlements(self):
        build_lean_modules("SoraSwap.Liquidity")
        cases = list(examples())
        program = PROGRAM + "#eval [" + ",\n".join(map(term, cases)) + "]\n"
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                             cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        for case, output in zip(cases, json.loads(run.stdout), strict=True):
            with self.subTest(case=case):
                self.assertEqual(output, reference(case))

    def test_contract_projection_drift(self):
        source, lean = proof.POOL.read_text(), proof.MODEL.read_text()
        proof.check(source, lean)
        for name, old, new in (
            ("ensure_bin_indexed", "prove(BinPrice.contains(bin_id))", "prove(BinPrice.contains(0))"),
            ("add_position_liquidity", "coin == BaseAsset ? base_amount", "coin == BaseAsset ? quote_amount"),
            ("seed_bin", "coin == QuoteAsset ? quote_amount", "coin == BaseAsset ? quote_amount"),
            ("seed_launchpad_liquidity", "coin == QuoteAsset ? min_out", "coin == QuoteAsset ? amount_in"),
            ("remove_position_liquidity", "who != VaultAccount", "who == VaultAccount"),
            ("collect_position_fees", "result + result : result", "result : result"),
            ("hajimari", "LaunchpadExecutorAccount = launchpad_executor", "LaunchpadExecutorAccount = vault_account"),
            ("hajimari", "assert_valid_fee(fee_pips)", "assert_valid_fee(0)"),
            ("asset_scale", "unwrap_or(28)", "unwrap_or(18)"),
            ("floor_asset_amount", "Rounding::floor", "Rounding::ceil"),
            ("launchpad_position_id", '"launchpad_executor"', '"executor"'),
            ("move_asset_if_needed", "source != destination", "source == destination"),
            ("move_asset_if_needed", "amount > zero_quantity()", "amount >= zero_quantity()"),
            ("transfer_pair", "asset: BaseAsset", "asset: QuoteAsset"),
            ("transfer_pair", "amount: quote", "amount: base"),
            ("transfer_pair", "destination: destination", "destination: source"),
            ("proportional_amount", "_ part, quantity _ total", "_ total, quantity _ part"),
            ("proportional_amount", "Rounding::floor", "Rounding::ceil"),
            ("weighted_value", "quote * quote_weight", "quote * base_weight"),
            ("composition_fee", "retained >= amount", "retained > amount"),
            ("composition_fee", "1_000_000.0 - fee", "1_000_000.0"),
            ("composition_fee", "Rounding::ceil", "Rounding::floor"),
            ("composition_fee", "left: amount", "left: retained"),
            ("deposit_terms", "bin_id >= ActiveBin", "bin_id > ActiveBin"),
            ("deposit_terms", "bin_id <= ActiveBin", "bin_id >= ActiveBin"),
            ("deposit_terms", "asset_scale(QuoteAsset)", "asset_scale(BaseAsset)"),
            ("deposit_terms", "== base\n", "!= base\n"),
            ("deposit_terms", "price * unit", "price"),
            ("deposit_terms", "value > zero_quantity()", "value >= zero_quantity()"),
            ("deposit_terms", "contribution, value, 28", "contribution, value, 12"),
            ("deposit_terms", "rb + base", "rb - base"),
            ("deposit_terms", "cb > base", "cb >= base"),
            ("deposit_terms", "composition_fee(quote, cq", "composition_fee(quote, cb"),
            ("deposit_terms", "base - fb", "base - fq"),
            ("deposit_terms", "quote - fq) <= BinLiquidityCap", "quote - fq) < BinLiquidityCap"),
            ("deposit_terms", "return (minted, fb, fq)", "return (minted, fq, fb)"),
            ("credit_bin_fee", "divisor: bin_share_supply_value(id)", "divisor: fee"),
            ("credit_bin_fee", "base_input == 1", "base_input == 0"),
            ("settled", "gb - p.debt_base", "gb - p.debt_quote"),
            ("payable_credit", "scale: asset_scale(BaseAsset)", "scale: asset_scale(QuoteAsset)"),
            ("seed_bin", "position_id !=", "position_id =="),
            ("seed_bin", "provider: context::authority()", "provider: PoolOwner"),
            ("seed_launchpad_liquidity", "== LaunchpadExecutorAccount", "!= LaunchpadExecutorAccount"),
            ("seed_launchpad_liquidity", "min_out > zero_quantity()", "min_out >= zero_quantity()"),
            ("seed_launchpad_liquidity", "bin_id: InitializationBin", "bin_id: ActiveBin"),
            ("seed_launchpad_liquidity", "quote_amount: min_out", "quote_amount: amount_in"),
            ("add_position_liquidity", "authorize(AssetOps)", "authorize(anyone)"),
            ("add_position_liquidity", "min_shares_out: min_shares_out", "min_shares_out: zero_quantity()"),
            ("add_position_liquidity_impl", "terms.1, 1", "terms.1, 0"),
            ("add_position_liquidity_impl", "minted >= min_shares_out", "minted > min_shares_out"),
            ("add_position_liquidity_impl", "p.owner == provider", "p.owner == PoolOwner"),
            ("add_position_liquidity_impl", "p.bin == bin_id", "p.bin == ActiveBin"),
            ("add_position_liquidity_impl", "p = settled(p);", "p.shares = minted; p = settled(p);"),
            ("add_position_liquidity_impl", "transfer_pair(provider, VaultAccount", "transfer_pair(VaultAccount, provider"),
            ("add_position_liquidity_impl", "quote_amount - terms.2", "quote_amount - terms.1"),
            ("remove_position_liquidity", "recipient == p.owner", "recipient != p.owner"),
            ("remove_position_liquidity", "shares <= owned_shares", "shares < owned_shares"),
            ("remove_position_liquidity", "shares <= supply", "shares >= supply"),
            ("remove_position_liquidity", "asset_scale(QuoteAsset)", "asset_scale(BaseAsset)"),
            ("remove_position_liquidity", "|| quote_out", "&& quote_out"),
            ("remove_position_liquidity", "shares == supply", "shares == owned_shares"),
            ("remove_position_liquidity", "reserve_quote - quote_out", "reserve_quote - base_out"),
            ("remove_position_liquidity", "pot_base.0 + dust_base", "pot_base.0 - dust_base"),
            ("remove_position_liquidity", "p.credit_base + dust_base", "p.credit_base + dust_quote"),
            ("remove_position_liquidity", "recipient, base_out, quote_out", "recipient, quote_out, base_out"),
            ("collect_position_fees", "recipient == p.owner", "recipient == PoolOwner"),
            ("collect_position_fees", "&& payout_quote", "|| payout_quote"),
            ("collect_position_fees", "p.credit_base - payout_base", "p.credit_base - payout_quote"),
            ("collect_position_fees", "pot_quote.0 - payout_quote", "pot_quote.0 + payout_quote"),
            ("collect_position_fees", "VaultAccount, recipient", "recipient, VaultAccount"),
        ):
            with self.subTest(helper=name, fragment=old):
                header = ("fn " if name != "hajimari" else "") + name + "("
                start, sep, tail = source.partition(header)
                self.assertIn(old, tail.partition("fn ")[0])
                with self.assertRaises(ValueError):
                    proof.check(start + sep + tail.replace(old, new, 1), lean)

    def test_projection_tracks_operators_and_imported_formulas(self):
        source, lean, fees = proof.POOL.read_text(), proof.MODEL.read_text(), proof.FEES.read_text()
        self.assertIn("if cb ≥ r.base", proof.extract(source.replace("if cb > base", "if cb >= base")))
        for old, new in (
            ("shares * contribution", "rb * contribution"),
            ("r.baseTick = r.base", "r.quoteTick = r.base"),
            ("fee * scale / b.total", "fee * scale / (b.total + minted)"),
            ("replace growth b.current", "replace b.growth b.current"),
            ("shares = b.total", "shares < b.total"),
            ("leg src dst quote y", "leg src dst quote x"),
            ("caller = executor", "caller ≠ executor"),
            ("shares ≤ b.current.shares", "shares < b.current.shares"),
            ("((b,0),(q,0))", "(x,y)"),
        ):
            with self.subTest(lean=old):
                self.assertIn(old, lean)
                with self.assertRaises(ValueError):
                    proof.check(source, lean.replace(old, new))
        for old, new in (("base * price", "base * scale"), ("1000000 - pips", "1000000"),
                         ("growth - p.debt", "growth"), ("s.credit - payout", "s.credit + payout")):
            with self.subTest(fees=old):
                self.assertIn(old, fees)
                with self.assertRaises(ValueError):
                    proof.check(source, lean, fees.replace(old, new))


if __name__ == "__main__":
    unittest.main()
