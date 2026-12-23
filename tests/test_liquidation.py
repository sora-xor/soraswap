"""Cross-check perps scan transitions, signed equity and ordered collateral payments."""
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
import check_liquidation as proof
from lean_test_support import build_lean_modules


class Case(NamedTuple):
    pool: tuple = (170, 128, 37, 23)
    position: tuple = (10000, 10000, 0, 100, 0)
    mark: int = 10000
    index: int = 0
    bps: int = 500
    status: int = 3
    queued: int = 7
    now: int = 8
    native: bool = False
    fee: int = 300
    keeper: int = 1   # Vault is 0 and position owner is 2.
    idle: bool = False


def reference(c):
    cash, reserved, pots, market = c.pool
    size, entry, start, margin, owed = c.position
    notional = math.ceil(Fraction(abs(size) * c.mark, 10000))
    required = math.ceil(Fraction(notional * c.bps, 10000))
    funding = owed + size * (start - c.index) // 10000
    equity = margin + funding + size * (c.mark - entry) // 10000
    if c.status == 1 and equity < required:
        return [required, 1, 3, c.now]
    if c.status == 3 and equity >= required:
        return [required, 2, 1, 0]
    if c.status != 3 or c.now <= c.queued:
        return [required, 0, c.status, c.queued]

    # Separate collateral protected for other positions/markets. Compute
    # the total payment first and split it, giving the manual keeper priority.
    others = reserved - margin
    other_pots = pots - market
    applied = min(funding, cash - reserved - other_pots) if funding >= -margin else 0
    locked = margin + applied
    pot = max(0, market - applied)
    keeper = 0 if c.native else min(locked, locked * c.fee // 10000)
    total = min(max(equity, keeper), cash - others - other_pots - pot)
    owner = total - keeper
    owed = max(0, min(funding - applied, equity - total))
    pot += max(0, min(applied - funding, locked - total))
    released = min(pot, owed) if c.idle else pot
    result = [required, 3, 4, 0, keeper, owner, owed,
              cash - total, others, other_pots + pot, pot, other_pots + released, released]
    unit = 10**28
    balances = [(cash - total) * unit, 0, 0]
    for recipient, amount in ((c.keeper, keeper), (2, owner)):
        if amount:
            result.extend([9, 0, recipient, amount * unit])
            balances[recipient] += amount * unit
    return result + balances


def examples():
    for native in (False, True):
        c = Case(native=native)
        for size, mark, index, owed in (
            (10000, 10000, 0, 0), (10000, 9800, 0, 0), (-10000, 10200, 0, 0),
            (10000, 9999, 100, 0), (10000, 10000, 101, 0), (10000, 10120, 180, 0),
            (-10000, 9990, 61, 8), (10000, 10100, -250, 5), (-9999, 10001, -11, 3),
            (3333, 10001, 1, 0), (3333, 9999, -1, 0),
        ):
            for keeper, idle in ((1, False), (2, False), (1, True)):
                yield c._replace(position=(size, 10000, 0, 100, owed), mark=mark, index=index,
                                 keeper=keeper, idle=idle)
        for status in (0, 1, 2, 3, 4):
            for mark in (9999, 10000, 10001):
                yield c._replace(position=(2000, 10000, 0, 100, 0), status=status, mark=mark)
        yield c._replace(now=6)
        yield c._replace(now=7)
        yield c._replace(fee=0)
        yield c._replace(pool=(165, 128, 37, 0), index=-150)
        yield c._replace(pool=(900, 128, 37, 12), index=-150)
        # The two ceilings differ from rounding the composite expression once.
        yield c._replace(position=(1, 10001, 0, 1, 0), mark=10001, bps=6200)


def call(c):
    pool, position, mark, index, *flags = c
    record = lambda row: "⟨" + ", ".join(map(str, row)) + "⟩"
    return f"evaluate {record(pool)} {record(position)} {mark} ({index}) " + " ".join(map(json.dumps, flags))


PROGRAM = """
import SoraSwap.Liquidation
open SoraSwap SoraSwap.Liquidation.Projection SoraSwap.PerpsFunding.Projection
def evaluate (s : Reserves.Pool) (p : PerpsFunding.Position) (mark : Nat) (index : Int)
    (bps status queued now : Nat) (native : Bool) (fee : Nat) (keeper : Fin 3) (idle : Bool) :=
  let required := maintenance p.size mark bps
  let net := (p.margin : Int) + pnl p mark + pending p index
  let (code, state, slot) := scan status queued now net required
  let head := [required, code, state, slot]
  match process s p mark index bps status queued now native fee with
  | none => head
  | some t =>
    let final := release t.pool idle t.owed
    let ops : List (Ledger.Op 3) := payments 9 0 keeper 2 t
    let stream := ops.flatMap fun (op : Ledger.Op 3) =>
      match op.action with
      | .transfer src dst amount => [op.asset, src.val, dst.val, amount]
      | _ => [999]
    let start : Ledger.State 3 := ⟨fun _ => .closed, fun _ => s.cash * 10^28,
      fun _ i => if i = 0 then s.cash * 10^28 else 0⟩
    let last := (Ledger.run (fun _ _ => true) start ops).getD start
    head ++ [t.keeper, t.residual, t.owed, t.pool.cash, t.pool.reserved,
      t.pool.earmarked, t.pool.selected, final.earmarked, final.selected] ++ stream ++
      [last.balance 9 0, last.balance 9 1, last.balance 9 2]
"""


class Liquidation(unittest.TestCase):
    def test_manual_and_native_settlement(self):
        build_lean_modules("SoraSwap.Liquidation")
        cases = list(examples())
        program = PROGRAM + "#eval [" + ",\n".join(map(call, cases)) + "]\n"
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                             cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        for case, observed in zip(cases, json.loads(run.stdout), strict=True):
            with self.subTest(case=case):
                self.assertEqual(observed, reference(case))

    def test_scan_and_payment_drift(self):
        source, lean = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, lean)
        changes = [
            ("abs_int", "return 0 - value", "return value"),
            ("position_notional", "+ 10_000 - 1", "+ 10_000"),
            ("required_maintenance_margin", "/ 10_000", "/ 100_000"),
            ("assert_automation_runner", "PerpsAutomationExecutor ==", "PerpsAutomationExecutor !="),
            ("run_liquidation_pass", "AssetOps", "anyone"),
            ("run_liquidation_pass", "require(max_positions <= 4", "require(max_positions <= 40"),
            ("run_liquidation_pass", "process_liquidation_candidate(", "process_liquidation_candidate_native("),
            ("native_lifecycle_tick", "AssetOps", "anyone"),
            ("native_lifecycle_tick", "PerpsAutomationSafeMode !=", "PerpsAutomationSafeMode =="),
            ("native_lifecycle_tick", "process_liquidation_candidate_native(", "process_liquidation_candidate("),
            ("queue_position", "= current_slot", "= 0"),
            ("recover_position", "= 1;", "= 3;"),
            ("liquidate_position", "recipient: context::authority()", "recipient: PerpsOwner"),
            ("liquidate_position", "margin * PerpsMarket", "equity * PerpsMarket"),
            ("liquidate_position", "reward_request, b: margin", "reward_request, b: equity"),
            ("liquidate_position", "payout_budget - settled_keeper_reward", "payout_budget"),
            ("liquidate_position_native", "PerpsPositionLastKeeperReward[position_id] = 0",
             "PerpsPositionLastKeeperReward[position_id] = margin"),
            ("finish_liquidation", "unpaid_payout: unpaid", "unpaid_payout: 0"),
            ("finish_liquidation", "release_margin_reserve(amount: margin)", "release_margin_reserve(amount: 0)"),
            ("finish_liquidation", "kept_margin: margin -", "kept_margin: margin +"),
            ("finish_liquidation", "release_idle_funding_balance(market_id: market_id);", ""),
            ("finish_liquidation", "PerpsPositionStatus[position_id] = 4", "PerpsPositionStatus[position_id] = 1"),
            ("finish_liquidation", "PerpsPositionQueuedSlot[position_id] = 0", "PerpsPositionQueuedSlot[position_id] = 1"),
            ("liquidate_position", "paid: settled_keeper_reward + settled_owner_residual", "paid: settled_owner_residual"),
            ("liquidate_position_native", "paid: settled_owner_residual", "paid: owner_residual_request"),
            ("settle_collateral", "PerpsCollateralPoolBalance - settled", "PerpsCollateralPoolBalance + settled"),
            ("settle_position_funding", "margin + funding < 0", "margin + funding <= 0"),
        ]
        for suffix in ("", "_native"):
            changes += [("process_liquidation_candidate" + suffix, old, new) for old, new in (
                ("status != 1 &&", "status != 1 ||"),
                ("PerpsMarketMaintenanceMarginBps", "PerpsMarketLiquidationFeeBps"),
                ("equity < maintenance", "equity <= maintenance"),
                ("equity >= maintenance", "equity > maintenance"),
                ("current_slot > PerpsPositionQueuedSlot", "current_slot >= PerpsPositionQueuedSlot"),
                ("return 3;", "return 0;"),
            )]
            changes += [("liquidate_position" + suffix, old, new) for old, new in (
                ("settle_position_funding(position_id: position_id);", ""),
                ("recipient: PerpsPositionOwner", "recipient: PerpsOwner"),
                ("            margin: margin,", "            margin: 0,"),
                ("owner_residual_request - settled_owner_residual", "owner_residual_request"),
            )]
        for name, old, new in changes:
            with self.subTest(function=name, fragment=old):
                start, marker, tail = source.partition("fn " + name + "(")
                self.assertIn(old, tail.partition("fn ")[0])
                with self.assertRaises(ValueError):
                    proof.check(start + marker + tail.replace(old, new, 1), lean)

    def test_projected_terms(self):
        source, lean = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        delayed = source.replace("current_slot > PerpsPositionQueuedSlot", "current_slot >= PerpsPositionQueuedSlot")
        self.assertIn("if now ≥ queued", proof.project(delayed))
        for old, new in (
            ("notional * bps", "notional + bps"),
            ("net ≥ (required", "net > (required"),
            ("now > queued", "now ≥ queued"),
            ("if native then 0", "if native then request"),
            ("budget - keeper", "budget"),
            ("x.margin - keeper - residual", "x.margin - residual"),
            ("desired - residual", "desired"),
            ("(settle s p.margin", "(settle s 0"),
            ("vault keeper t.keeper", "vault owner t.keeper"),
        ):
            with self.subTest(lean=old):
                self.assertIn(old, lean)
                with self.assertRaises(ValueError):
                    proof.check(source, lean.replace(old, new))


if __name__ == "__main__":
    unittest.main()
