"""Cross-check signed funding, margin release and claims in whole collateral units."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_perps_funding as proof
from lean_test_support import build_lean_modules


def reference(pool, position, mark, index, idle):
    cash, reserved, pots, market = pool
    size, entry, start, margin, owed = position
    free = cash - reserved - pots
    other_pots = pots - market
    other_margin = reserved - margin
    delta = (start - index) * size // 10000 + owed
    profit = (mark - entry) * size // 10000
    target = max(0, margin + profit + delta)

    # Funding can increase this position's spendable collateral only by
    # this market's balance and the unreserved general pool.
    applied = 0 if delta < -margin else min(delta, market + free)
    locked = margin + applied
    pending = delta - applied
    budget = locked + free - max(0, applied - market)
    paid = min(target, budget)
    remaining = min(max(0, pending), target - paid)
    pot = max(0, market - applied) + min(max(0, -pending), max(0, locked - paid))
    if idle:
        pot = min(pot, remaining)
    result = [delta, profit, locked, pending, paid, remaining,
              cash - paid, other_margin, other_pots + pot, pot]

    # Separately exercise a closed claim on the original pool, including
    # partial, zero and exhausted draws where a retry must fail.
    claimed = min(owed, free + market)
    if claimed:
        kept = max(0, market - claimed)
        result += [claimed, owed - claimed, cash - claimed, reserved, other_pots + kept, kept]
    return result


def examples():
    for pool in [(13, 10, 3, 0), (13, 10, 3, 2), (50, 10, 3, 2)]:
        for size, mark, index, owed in [
            (1, 9999, 1, 0), (-1, 9999, 1, 0), (-1, 10001, -1, 1),
            (10000, 10010, 8, 0), (10000, 10003, 9, 0),
            (-10000, 10012, 8, 4), (10000, 9995, -11, 3),
            (-10000, 9999, 29, 12), (10000, 10000, 4, 4),
            (10000, 10100, 20, 1), (3333, 10013, -5, 2),
        ]:
            for idle in (False, True):
                yield pool, (size, 10000, 0, 8, owed), mark, index, idle


def lean_call(pool, position, mark, index, idle):
    def record(row):
        return "⟨" + ", ".join(map(str, row)) + "⟩"
    return f"run {record(pool)} {record(position)} {mark} ({index}) {json.dumps(idle)}"


class PerpsFunding(unittest.TestCase):
    def test_settlement_and_claim(self):
        build_lean_modules("SoraSwap.PerpsFunding")
        cases = list(examples())
        program = """
import SoraSwap.PerpsFunding
open SoraSwap SoraSwap.PerpsFunding SoraSwap.PerpsFunding.Projection
def run (s : Reserves.Pool) (p : Position) (mark index : Int) (idle : Bool) : List Int :=
  let f := pending p index
  let profit := pnl p mark
  let x := settle s p.margin f
  let t := close x profit
  let r := release t.pool idle t.owed
  let payout : List Int := [f, profit, x.margin, x.pending, t.paid, t.owed,
                            r.cash, r.reserved, r.earmarked, r.selected]
  match claim s p.owed with
  | none => payout
  | some c => payout ++ [(c.paid : Int), c.owed, c.pool.cash, c.pool.reserved,
                         c.pool.earmarked, c.pool.selected]
#eval [""" + ",\n".join(lean_call(*case) for case in cases) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for case, observed in zip(cases, json.loads(result.stdout), strict=True):
            with self.subTest(case=case):
                self.assertEqual(observed, reference(*case))

    def test_contract_changes(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        changes = [
            ("trader_gain", "10_000 - 1", "10_000 - 2"),
            ("pending_funding", "PerpsPositionMarketId", "PerpsPositionFundingOwed"),
            ("pending_funding_for", "settled_index -", "settled_index +"),
            ("position_equity", "PerpsPositionEntryPrice", "PerpsPositionMarkPrice"),
            ("position_equity_for", "+ pending_funding_for", "- pending_funding_for"),
            ("settle_and_value", "settle_position_funding(position_id: position_id);", ""),
            ("unrealized_pnl", "mark_price_bps -", "mark_price_bps +"),
            ("settle_position_funding", "funding < 0", "funding <= 0"),
            ("settle_position_funding", "funding - settled", "funding + settled"),
            ("settle_position_funding", "margin + settled", "margin - settled"),
            ("draw_funding_receipt", "general_surplus()", "collateral_surplus()"),
            ("set_funding_owed", "- previous", "+ previous"),
            ("credit_unsettled_funding", "min_int", "max_int"),
            ("keep_unpaid_funding_owed", "min_int", "max_int"),
            ("release_idle_funding_balance", "min_int", "max_int"),
            ("settle_collateral", "PerpsCollateralPoolBalance -", "PerpsCollateralPoolBalance +"),
            ("move_asset_if_needed", "destination: to", "destination: from"),
            ("assert_position_owner_manageable", "== context", "!= context"),
            ("close_position", "AssetOps", "anyone"),
            ("close_position", "recipient: context::authority()", "recipient: PerpsOwner"),
            ("close_position", "min_int", "max_int"),
            ("close_position", "equity >= maintenance", "equity > maintenance"),
            ("close_position", "PerpsPositionStatus[position_id] = 2", "PerpsPositionStatus[position_id] = 4"),
            ("close_position", "margin - settled_payout,", "margin + settled_payout,"),
            ("close_position", "release_margin_reserve(amount: margin)", "release_margin_reserve(amount: payout)"),
            ("close_position", "PerpsPositionMargin[position_id] = 0", "PerpsPositionMargin[position_id] = margin"),
            ("close_position", "remove_active_position(market_id: market_id, position_id: position_id);", ""),
            ("close_position", "payout - settled_payout", "payout + settled_payout"),
            ("claim_funding_owed", "AssetOps", "anyone"),
            ("claim_funding_owed", "status == 4", "status == 1"),
            ("claim_funding_owed", "recipient: PerpsPositionOwner", "recipient: AnotherOwner"),
            ("claim_funding_owed", "paid > 0", "paid >= 0"),
            ("claim_funding_owed", "owed - paid", "owed + paid"),
        ]
        for name, old, new in changes:
            with self.subTest(name=name, old=old):
                start, marker, tail = source.partition("fn " + name + "(")
                body, end, rest = tail.partition("fn ")
                self.assertIn(old, body)
                with self.assertRaises(ValueError):
                    proof.check(start + marker + body.replace(old, new, 1) + end + rest, model)

    def test_native_proofs_are_bound_to_the_executable_projection(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        step = "PerpsReservedMargin = next_reserved;"
        claim = "prove(PerpsReservedMargin == old(PerpsReservedMargin) + amount);"
        # Moving a proof across a write leaves both the claim tokens and
        # the executable body unchanged when considered independently.
        for before, after in (
            (step + "\n        " + claim, claim + "\n        " + step),
            ("prove(settled <= amount);", ""),
            ("ensures(result * 10_000 <= scaled)", "ensures(result * 10_000 < scaled)"),
            ("result != 3 || current_slot > old(", "result != 3 || current_slot >= old("),
            ("ensures(result == old(PerpsNextPositionId))", "ensures(result >= 0)"),
            ("ensures(old(PerpsWithdrawalOnly) == 1)", "ensures(true)"),
            ("ensures(PerpsPositionActiveSlot.get(position_id).unwrap_or(0) == -1)",
             "ensures(PerpsPositionActiveSlot.get(position_id).unwrap_or(0) <= 0)"),
        ):
            with self.subTest(clause=before):
                self.assertIn(before, source)
                with self.assertRaisesRegex(ValueError, "PerpsEngine proof text or placement changed"):
                    proof.check(source.replace(before, after, 1), model)

    def test_comment_cannot_mask_changed_ledger_conversion(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        for line in ("if q > 0 then [⟨asset, .transfer vault owner (q * 10^28)⟩] else []",
                     "def replaceOwed (aggregate prior next : Nat) := aggregate - prior + next"):
            changed = model.replace(line, "/- " + line + " -/\n  " + line.replace("10^28", "10^8")
                                    .replace("- prior", "+ prior"), 1)
            with self.subTest(line=line), self.assertRaises(ValueError):
                proof.check(source, changed)
        with self.assertRaises(ValueError):
            proof.check(source, model.replace("] else []", "] else [] ++ []", 1))

    def test_model_changes(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        for old, new in [
            ("scaled.tdiv 10000", "scaled.tdiv 1000"),
            ("p.settledIndex - index", "index - p.settledIndex"),
            ("min x.pending.toNat", "max x.pending.toNat"),
            ("x.pool.cash - paid", "x.pool.cash + paid"),
            ("owed - paid", "owed + paid"),
            ("aggregate - prior", "aggregate + prior"),
            ("vault owner (q * 10^28)", "owner vault (q * 10^27)"),
        ]:
            with self.subTest(old=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new, 1))
