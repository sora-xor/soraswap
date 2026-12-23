"""Check settlement against independent fraction arithmetic and reject expression drift."""
from fractions import Fraction
import json
import math
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_auction_settlement as proof
from lean_test_support import build_lean_modules


def tick_size(scale):
    return Fraction(1, 10**(28 if scale is None else scale))


def examples():
    for bid in (True, False):
        for b, q, tick in ((2, 5, 3123456), (5, 2, 760003), (None, None, 250000),
                           (0, None, 1000000), (3, 0, 1900001), (0, 0, 1000000)):
            # Build an oversubscribed side with a previously settled order.
            # Only the last prefix order contributes capacity.
            ratio = Fraction(tick, 10**6) * tick_size(b) / tick_size(q)
            lot = math.ceil(1 / ratio)
            amount = lambda lots: math.ceil(lots * lot * ratio) if bid else lots * lot
            miss = tick - 1 if bid else tick + 1
            prefix = [(not bid, 9, tick, 1), (bid, amount(4), tick, 2), (bid, amount(8), miss, 1),
                      (bid, amount(3), tick, 3)]
            bids, asks = (25 * lot, 9 * lot) if bid else (9 * lot, 25 * lot)
            epoch = (2, tick, 9 * lot, bids, asks, b, q)
            slot = (bid, amount(11), tick, 1)
            yield epoch, slot, prefix, 1, 0
            yield epoch, (bid, amount(11), miss, 1), prefix, 1, 0
            yield (2, 0, 0, 0, 0, b, q), slot, [], 1, 0
            yield (2, tick, 0, bids, asks, b, q), slot, [], 1, 0
            # Deny the second transfer. An admitted first payout must roll back.
            yield epoch, slot, prefix, 1, 2 if bid else 1
        yield epoch, slot, prefix, 2, 0
        yield (1, *epoch[1:]), slot, prefix, 1, 0
        yield epoch, (*slot[:3], 3), prefix, 1, 0
        yield epoch, (*slot[:3], 2), prefix, 1, 0
        yield (2, tick, 9 * lot, 0, 0, b, q), slot, [], 1, 0


def reference(epoch, slot, prefix, caller, denied):
    closed, tick, matched, bids, asks, b, q = epoch
    bid, amount, limit, status = slot
    bu, qu = tick_size(b), tick_size(q)
    price = Fraction(tick, 10**6)
    crosses = lambda buy, at: at >= tick if buy else at <= tick
    failure = [0, status, 0, 0]
    if closed != 2 or caller != 1 or status != 1:
        return failure
    sold = paid = 0
    if price and matched and crosses(bid, limit):
        # Use physical units throughout the calculation. Prefix pro-ration
        # floors in base ticks before rounding down to whole payable lots.
        lot = math.ceil(qu / price / bu) * bu
        whole = lambda base: (base // lot) * lot
        capacity = lambda size: whole(size * qu / price if bid else size * bu)
        prior = sum(capacity(size) for buy, size, at, code in prefix
                    if code != 2 and buy == bid and crosses(buy, at))
        total = bids if bid else asks
        if not total:
            return failure
        proportion = Fraction(matched, total)
        before = whole(prior * proportion)
        after = whole((prior + capacity(amount)) * proportion)
        sold = (after - before) // bu
        paid = (after * price // qu) - (before * price // qu)
    br, qr = (0, amount - paid) if bid else (amount - sold, 0)
    if min(br, qr) < 0:
        return failure
    base = int((sold if bid else br) * bu * 10**28)
    quote = int((qr if bid else paid) * qu * 10**28)
    if (denied == 1 and base) or (denied == 2 and quote):
        return failure
    return [1, 3, base, quote, sold, 0 if bid else paid, br, qr, base if bid else quote, base, quote]


def lean_case(epoch, slot, prefix, caller, denied):
    def record(values):
        return "⟨" + ", ".join(json.dumps(v) for v in values) + "⟩"

    def scale(s):
        return "none" if s is None else f"some {s}"

    e = record(epoch[:5])[:-1] + ", " + ", ".join(map(scale, epoch[5:])) + "⟩"
    rows = ", ".join(map(record, prefix))
    return f"evaluate {e} {record(slot)} [{rows}] {caller} {denied}"


class AuctionSettlement(unittest.TestCase):
    def test_scales_prefix_order_refunds_replay_and_rollback(self):
        build_lean_modules("SoraSwap.AuctionSettlement")
        cases = list(examples())
        program = """
import SoraSwap.AuctionSettlement
open SoraSwap SoraSwap.AuctionSettlement SoraSwap.AuctionSettlement.Projection
def evaluate (e : Epoch) (o : Slot) (pre : List Slot) (caller : Fin 3) (deny : Nat) : List Nat :=
  let start : Ledger.State 3 :=
    ⟨fun _ => .closed, fun _ => 10^90, fun _ i => if i = 0 then 10^90 else 0⟩
  let auth : Ledger.Admit 3 := fun _ op => op.asset != deny
  let (final, t) := commit auth start e o pre caller 1 0 1 2
  let common := [final.status, t.balance 1 1, t.balance 2 1]
  match settle auth start e o pre caller 1 0 1 2 with
  | none => 0 :: common
  | some (r, _) => [1] ++ common ++ [r.baseOut, r.quoteOut, r.baseRefund, r.quoteRefund,
        returned e o r, 10^90 - t.balance 1 0, 10^90 - t.balance 2 0]
#eval [""" + ",\n".join(lean_case(*case) for case in cases) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for case, observed in zip(cases, json.loads(result.stdout), strict=True):
            with self.subTest(case=case):
                self.assertEqual(observed, reference(*case))

    def test_source_changes_invalidate_correspondence(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for fn, old, new in (
            ("assert_order_exists", "OrderOwner.contains", "OrderSide.contains"),
            ("order_amount_value", "OrderAmount.get", "OrderQuoteOut.get"),
            ("epoch_status_for", "EpochStatusById.get", "EpochClearingTickById.get"),
            ("epoch_clearing_tick_for", "!EpochClearingTickById.contains", "EpochClearingTickById.contains"),
            ("tick_price", "1_000_000", "10_000"),
            ("asset_scale", "unwrap_or(28)", "unwrap_or(9)"),
            ("asset_unit", "0001;", "0002;"),
            ("lot_for_tick", "int _ base_scale, int _ quote_scale", "int _ quote_scale, int _ base_scale"),
            ("lot_for_tick", "size <= asset_unit", "size < asset_unit"),
            ("lot_for_tick", "Rounding::ceil", "Rounding::floor"),
            ("whole_lots", "scale: 0", "scale: 1"),
            ("crossing_side", "limit >= tick", "limit > tick"),
            ("crossing_side", "limit <= tick", "limit < tick"),
            ("crossing_side", "return 2;", "return 1;"),
            ("base_capacity_for_bid", "Rounding::floor", "Rounding::ceil"),
            ("quote_for_base", "Rounding::floor", "Rounding::ceil"),
            ("capacity_before_order", "range(64)", "range(63)"),
            ("capacity_before_order", "!= 2", "== 1"),
            ("capacity_before_order", "== side", "!= side"),
            ("capacity_before_order", "first + offset", "first + offset + 1"),
            ("filled_prefix", "quantity _ matched, quantity _ total", "quantity _ total, quantity _ matched"),
            ("filled_prefix", "value: matched", "value: total"),
            ("move_asset_if_needed", "amount > zero_quantity()", "amount >= zero_quantity()"),
            ("move_asset_if_needed", "source != destination", "source == destination"),
            ("move_asset_if_needed", "destination: destination,", "destination: source,"),
            ("settle_order", "authorize(AssetOps)", "authorize(anyone)"),
            ("settle_order", "epoch_status_for(order_epoch) == 2", "epoch_status_for(order_epoch) == 1"),
            ("settle_order", "== context::authority()", "!= context::authority()"),
            ("settle_order", "unwrap_or(0) == 1", "unwrap_or(0) == 3"),
            ("settle_order", "quote_refund = amount;", "quote_refund = zero_quantity();"),
            ("settle_order", "asset_scale(AuctionQuoteAsset)", "asset_scale(AuctionBaseAsset)"),
            ("settle_order", "? bid_base_at_clearing", "? ask_base_at_clearing"),
            ("settle_order", "prior + capacity", "prior - capacity"),
            ("settle_order", "after - before", "after + before"),
            ("settle_order", "base_amount: before", "base_amount: after"),
            ("settle_order", "amount >= quote", "amount > quote"),
            ("settle_order", "amount - base_out", "amount + base_out"),
            ("settle_order", "OrderStatus[order_id] = 3", "OrderStatus[order_id] = 1"),
            ("settle_order", "OrderQuoteOut[order_id] = quote_out", "OrderQuoteOut[order_id] = base_out"),
            ("settle_order", "source: AuctionContractId", "source: AuctionOwner"),
            ("settle_order", "destination: context::authority()", "destination: AuctionOwner"),
            ("settle_order", "asset: AuctionBaseAsset", "asset: AuctionQuoteAsset"),
            ("settle_order", "amount: quote_refund", "amount: base_refund"),
            ("settle_order", "amount: quote_out", "amount: base_out"),
            ("settle_order", "amount: base_refund", "amount: base_out"),
            ("settle_order", "return quote_out", "return base_out"),
        ):
            with self.subTest(function=fn, change=old):
                left, sep, right = source.partition(f"fn {fn}(")
                self.assertTrue(sep)
                self.assertIn(old, right.partition("fn ")[0])
                with self.assertRaises(ValueError):
                    proof.check(left + sep + right.replace(old, new, 1), model)

    def test_model_changes_invalidate_correspondence(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        for old, new in (
            ("o.amount - f.2", "o.amount + f.2"),
            ("o.status ≠ 2", "o.status = 1"),
            ("r.baseOut * unit e.baseScale", "r.baseOut * unit e.quoteScale"),
            ("owner = caller", "owner ≠ caller"),
            ("o.limit ≤ e.tick", "o.limit < e.tick"),
        ):
            with self.subTest(change=old), self.assertRaises(ValueError):
                proof.check(source, model.replace(old, new))


if __name__ == "__main__":
    unittest.main()
