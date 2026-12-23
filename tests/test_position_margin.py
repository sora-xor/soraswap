"""Synthetic exact checks for perps margin, realized PnL and collateral transfers."""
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
import check_position_margin as proof
from lean_test_support import build_lean_modules


class Case(NamedTuple):
    size: int
    mark: int = 10000
    index: int = 0
    owed: int = 0
    amount: int = 200
    change: int = 0
    delta: int = 0
    leverage: int = 125000
    bps: int = 500


# 1000 locked by this position, 20 by others, 30 in this market's
# funding pot, 45 in other pots, 20 freely available.
CASH, RESERVED, POTS, MARKET = 1115, 1020, 75, 30
UNIT = 10**28


def reference(c):
    def notional(size):
        return math.ceil(Fraction(abs(size) * c.mark, 10000))

    def initial(size):
        return math.ceil(Fraction(notional(size) * 10000, c.leverage))

    def settled(extra):
        due = c.owed + (-c.index * c.size) // 10000
        before = 1000 + extra
        applied = 0 if due < -before else min(due, 50)
        return before + applied, due - applied, max(0, MARKET - applied)

    q = c.amount
    fund = [CASH + q, RESERVED, POTS, MARKET]
    take = [CASH - q, RESERVED, POTS, MARKET] if 0 < q <= 20 - c.owed else []
    opening = [CASH + q, RESERVED + q, POTS, MARKET, c.size, c.mark, c.index, q, 0] if q >= initial(c.size) else []
    margin, pending, pot = settled(q)
    top = [CASH + q, 20 + margin, 45 + pot, pot, margin, pending]

    size = c.size + c.change
    increase = abs(size) - abs(c.size)
    entry = 10000
    if increase > 0:
        exact = Fraction(abs(c.size) * entry + increase * c.mark, abs(size))
        entry = math.ceil(exact) if size > 0 else math.floor(exact)
    realized = (c.size - size) * (c.mark - 10000) // 10000 if increase < 0 else 0
    margin, pending, pot = settled(0)

    def adjustment(new_size, price, profit, delta):
        if new_size * c.size <= 0 or pending < 0 or margin + profit < 0:
            return []
        locked = margin + min(0, profit) + delta
        if locked <= 0 or ((abs(new_size) > abs(c.size) or delta < 0) and locked < initial(new_size)):
            return []
        equity = locked + pending + new_size * (c.mark - price) // 10000
        if equity < math.ceil(Fraction(notional(new_size) * c.bps, 10000)):
            return []
        free = CASH - (20 + margin + 45 + pot)
        paid = min(max(profit, 0), free)
        cash = CASH + delta - paid
        incoming, outgoing = max(0, delta), max(0, -delta)
        result = [cash, 20 + locked, 45 + pot, pot, locked, paid, incoming, outgoing]
        for src, dst, amount in ((0, 1, paid), (1, 0, incoming), (0, 1, outgoing)):
            if amount:
                result.extend([7, src, dst, amount * UNIT])
        return result + [cash * UNIT, (100000 + CASH - cash) * UNIT]

    return [fund, take, opening, top, [entry, realized],
            adjustment(size, entry, realized, c.delta), adjustment(c.size, 10000, 0, -q)]


def examples():
    for sign in (1, -1):
        c = Case(sign * 10000)
        for amount in (1, 19, 20, 21, 199, 200, 201, 799, 800, 801, 1001):
            yield c._replace(amount=amount)
        yield c._replace(amount=17, owed=3)
        yield c._replace(amount=18, owed=3)
        # A deposit may cover a funding debt even when the old margin cannot.
        for due in (-1201, -1200, -1001, -1000, -999, -50, 30, 50, 51, 350):
            yield c._replace(index=-sign * due)
        for mark in (9997, 10000, 10001):
            yield c._replace(mark=mark, change=sign * 2501, delta=2)
            yield c._replace(mark=mark, change=sign * 2501)
        for move in (-2500, -53, -1, 1, 31, 100):
            for margin in (-45, 0, 15):
                yield c._replace(mark=10000 + sign * move, change=-sign * 5000, delta=margin)
        yield c._replace(change=-c.size)
        yield c._replace(change=-2 * c.size)
        yield c._replace(mark=10000 - sign * 501, delta=1)
        yield c._replace(mark=10000 - sign * 501, delta=-1)
        yield c._replace(mark=10000 + sign * 100, change=-5000 * sign, index=-sign * 45)
        yield c._replace(size=sign * 3333, mark=10003, amount=267, index=1, change=-sign)
        yield c._replace(size=sign * 3333, mark=10003, amount=266, index=-1, change=sign)


PROGRAM = """
import SoraSwap.PositionMargin
open SoraSwap SoraSwap.PositionMargin SoraSwap.PositionMargin.Projection

def poolFields (s : Reserves.Pool) : List Int := [s.cash, s.reserved, s.earmarked, s.selected]
def amounts (before : Reserves.Pool) (a : Adjustment) : List Int :=
  let ops : List (Ledger.Op 2) := payments 7 0 1 a
  let stream : List Nat := ops.flatMap fun (op : Ledger.Op 2) =>
    match op.action with
    | .transfer src dst amount => [op.asset, src.val, dst.val, amount]
    | _ => [999]
  let l : Ledger.State 2 := ⟨fun _ => .closed, fun _ => (before.cash + 100000) * 10^28,
    fun _ i => (if i = 0 then before.cash else 100000) * 10^28⟩
  let last := (Ledger.run (fun _ _ => true) l ops).getD l
  poolFields a.pool ++ ([a.margin, a.profit, a.deposit, a.withdrawal] ++ stream ++
    [last.balance 7 0, last.balance 7 1]).map Int.ofNat

def evaluate (size : Int) (mark : Nat) (index : Int) (owed q : Nat) (ds delta : Int)
    (leverage bps : Nat) : List (List Int) :=
  let s : Reserves.Pool := ⟨1115,1020,75,30⟩
  let p : PerpsFunding.Position := ⟨size,10000,0,1000,owed⟩
  let opening : List Int := match start s size q mark leverage index with
    | some (t,f) => poolFields t ++ [f.size,f.entry,f.settledIndex,f.margin,f.owed]
    | none => []
  let add := topUp s p index q
  let changed := modify s p index mark leverage bps ds delta
  let withdrawn := remove s p index mark leverage bps q
  [poolFields (fund s q), ((take s owed q).map poolFields).getD [], opening,
   poolFields add.pool ++ [(add.margin : Int), add.pending],
   [(entryPrice p (size + ds) mark : Int), realized p (size + ds) mark],
   (changed.map (amounts s)).getD [], (withdrawn.map (amounts s)).getD []]
"""


def program(cases):
    return PROGRAM + "#eval [" + ",\n".join(
        "evaluate " + " ".join(f"({v})" for v in case) for case in cases
    ) + "]\n"


class PositionMargin(unittest.TestCase):
    def test_six_paths_and_signed_rounding(self):
        build_lean_modules("SoraSwap.PositionMargin")
        cases = list(examples())
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                             cwd=ROOT / "formal", input=program(cases), text=True, capture_output=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        for case, observed in zip(cases, json.loads(run.stdout), strict=True):
            with self.subTest(case=case):
                self.assertEqual(observed, reference(case))

    def test_guard_accounting_and_transfer_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        changes = [
            ("assert_owner", "PerpsOwner ==", "PerpsOwner !="),
            ("assert_risk_on", "PerpsAutomationSafeMode ==", "PerpsAutomationSafeMode !="),
            ("assert_position_owner", "assert_position_open", "assert_position_manageable"),
            ("assert_position_open", "== 1", "== 3"),
            ("collect_collateral", "payer != PerpsCustodyAccount", "payer == PerpsCustodyAccount"),
            ("collect_collateral", "to: PerpsCustodyAccount", "to: payer"),
            ("collect_collateral", "PerpsCollateralPoolBalance +", "PerpsCollateralPoolBalance -"),
            ("required_initial_margin", "+ leverage_bps - 1", "+ leverage_bps"),
            ("owner_withdrawable_surplus", "general - PerpsFundingOwedTotal", "general"),
            ("owner_withdrawable_surplus", "min_int(a: general,", "max_int(a: general,"),
            ("fund_collateral_pool", "payer: context::authority()", "payer: PerpsOwner"),
            ("withdraw_collateral_surplus", "PerpsWithdrawalOnly == 1", "PerpsWithdrawalOnly == 0"),
            ("withdraw_collateral_surplus", "amount <= owner", "amount < owner"),
            ("withdraw_collateral_surplus", "settled == amount", "settled <= amount"),
            ("open_position", "require(size != 0", "require(size == 0"),
            ("open_position", "effective_leverage >= 0", "effective_leverage > 0"),
            ("open_position", ">= required_initial_margin", "> required_initial_margin"),
            ("open_position", "margin);\n        reserve_margin(amount: margin", "margin);\n        reserve_margin(amount: 0"),
            ("open_position", "PerpsPositionOwner[position_id] = context::authority()", "PerpsPositionOwner[position_id] = PerpsOwner"),
            ("open_position", "PerpsMarketFundingIndex", "PerpsPositionFundingIndex"),
            ("add_margin", "assert_position_owner_manageable", "assert_position_manageable"),
            ("add_margin", "settle_position_funding(position_id: position_id);", ""),
            ("add_margin", "+ amount;", "- amount;"),
            ("remove_margin", "settle_position_funding(position_id: position_id) == 1", "settle_position_funding(position_id: position_id) == 0"),
            ("remove_margin", "next_margin >= 0", "next_margin > 0"),
            ("remove_margin", "PerpsMarketMaxLeverageBps", "PerpsMarketMaintenanceMarginBps"),
            ("remove_margin", "next_equity >= maintenance", "next_equity > maintenance"),
            ("remove_margin", "release_margin_reserve(amount: amount)", "release_margin_reserve(amount: next_margin)"),
            ("modify_position", "current_size * next_size > 0", "current_size * next_size >= 0"),
            ("modify_position", "abs_int(next_size) - abs_int", "abs_int(next_size) + abs_int"),
            ("modify_position", "current_size - next_size", "next_size - current_size"),
            ("modify_position", "margin + realized_pnl >= 0", "margin + realized_pnl + margin_delta >= 0"),
            ("modify_position", "size_change > 0 || margin_delta < 0", "size_change > 0 && margin_delta < 0"),
            ("modify_position", "entry_price_bps * next_size < weighted_entry", "entry_price_bps * next_size <= weighted_entry"),
            ("modify_position", "entry_price_bps + 1", "entry_price_bps - 1"),
            ("modify_position", "size_change * mark_price_bps", "size_change * index_price_bps"),
            ("apply_margin_change", "b: general_surplus()", "b: collateral_surplus()"),
            ("apply_margin_change", "payer: context::authority()", "payer: PerpsOwner"),
            ("apply_margin_change", "recipient: context::authority()", "recipient: PerpsCustodyAccount"),
            ("apply_margin_change", "settled == released_margin", "settled <= released_margin"),
            ("modify_position", "margin_delta: margin_delta,\n        );", "margin_delta: 0,\n        );"),
            ("remove_margin", "next_margin >= required", "next_margin > required"),
            ("modify_position", "PerpsPositionMargin[position_id] = next_margin", "PerpsPositionMargin[position_id] = margin"),
            ("settle_position_funding", "funding < 0", "funding <= 0"),
            ("position_notional", "10_000 - 1", "10_000 - 2"),
        ]
        for name in ("fund_collateral_pool", "withdraw_collateral_surplus", "open_position",
                     "add_margin", "remove_margin", "modify_position"):
            changes.append((name, "authorize(AssetOps)", "authorize(anyone)"))
        for name, old, new in changes:
            with self.subTest(function=name, fragment=old):
                start, marker, tail = source.partition("fn " + name + "(")
                self.assertIn(old, tail.partition("fn ")[0])
                with self.assertRaises(ValueError):
                    proof.check(start + marker + tail.replace(old, new, 1), model)

    def test_lean_changes(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        changed = source.replace("entry_price_bps + 1;", "entry_price_bps - 1;")
        self.assertIn("price - 1 else price", proof.project(changed))
        for old, new in (
            ("surplus s - owed", "surplus s"),
            ("s.reserved + q", "s.reserved - q"),
            ("margin ≥ initial size", "margin > initial size"),
            ("p.margin + q", "p.margin"),
            ("p.size - size", "size - p.size"),
            ("size > 0 ∧ price", "size < 0 ∧ price"),
            ("min profit.toNat", "max profit.toNat"),
            ("x.pending + gain", "x.pending - gain"),
            ("x.margin - q ≥", "x.margin - q >"),
            ("send asset owner vault a.deposit", "send asset vault owner a.deposit"),
        ):
            with self.subTest(lean=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new))


if __name__ == "__main__":
    unittest.main()
