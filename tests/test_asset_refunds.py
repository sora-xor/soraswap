"""Source-drift controls for the two exceptional transfer paths."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_asset_refunds as proof


class RefundProjection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.hooks = proof.HOOK.read_text()
        cls.options = proof.OPTIONS.read_text()
        cls.model = proof.MODEL.read_text()

    def mutations(self, is_hook, changes):
        for name, old, new in changes:
            with self.subTest(function=name, fragment=old):
                sources = [self.hooks, self.options]
                index = 0 if is_hook else 1
                start, sep, rest = sources[index].partition("fn " + name + "(")
                self.assertTrue(sep)
                self.assertIn(old, rest.partition("fn ")[0])
                sources[index] = start + sep + rest.replace(old, new, 1)
                with self.assertRaises(ValueError):
                    proof.check(*sources, self.model)

    def test_current_contracts_and_changed_lean_definitions(self):
        proof.check(self.hooks, self.options, self.model)
        proof.check(self.hooks.replace("amount: refund,", "amount: /* only unrouted */ refund,"),
                    self.options, self.model)
        for old, new in (
            ("vault, owner,", "owner, vault,"),
            ("status := .stale", "status := .live"),
            ("s.skips > limit", "s.skips ≥ limit"),
            ("factoryOwner = caller", "factoryOwner ≠ caller"),
            ("vault, w, asset", "vault, caller, asset"),
            ("writer := none", "writer := s.writer"),
            ("s.pool.earmarked -", "s.pool.earmarked +"),
        ):
            with self.subTest(lean=old):
                self.assertIn(old, self.model)
                with self.assertRaises(ValueError):
                    proof.check(self.hooks, self.options, self.model.replace(old, new))

    def test_stale_refund_requires_a_live_order_past_the_limit(self):
        self.mutations(True, (
            ("configure_twamm_limits", "max_consecutive_skips > 0", "max_consecutive_skips >= 0"),
            ("schedule_twamm", "TwammOrderOwner[order_id] = context::authority()",
             "TwammOrderOwner[order_id] = HookManagerOwner"),
            ("remove_stale_twamm", "authorize(anyone)", "authorize(Admin)"),
            ("remove_stale_twamm", "> TwammMaxConsecutiveSkips", ">= TwammMaxConsecutiveSkips"),
            ("remove_stale_twamm", "status: 5", "status: 1"),
            ("assert_order_exists", "require(TwammOrderOwner", "require(!TwammOrderOwner"),
            ("close_twamm_order", "unwrap_or(0) == 1", "unwrap_or(0) == 3"),
            ("close_twamm_order", "TwammOrderRemainingIn[order_id] = zero_quantity()",
             "TwammOrderRemainingIn[order_id] = refund"),
            ("close_twamm_order", "TwammOrderStatus[order_id] = status", "TwammOrderStatus[order_id] = 1"),
            ("close_twamm_order", "source: HookManagerCustodyAccount", "source: HookManagerOwner"),
            ("close_twamm_order", "destination: TwammOrderOwner.get(order_id)",
             "destination: TwammOrderOwner.get(other)"),
            ("close_twamm_order", "amount: refund,", "amount: refund + 1,"),
            ("input_asset", "input_is_base == 1", "input_is_base == 0"),
            ("move_asset_if_needed", "source != destination", "source == destination"),
            ("release_slot", "let slot =", "record_twamm_skip(order_id: order_id); let slot ="),
        ))

    def test_shared_custody_requires_matching_routes_and_claims(self):
        self.mutations(True, (
            ("schedule_twamm", "TwammOrderExecutedOut[order_id] = zero_quantity()", "TwammOrderExecutedOut[order_id] = total_in"),
            ("output_asset", "return HookManagerQuoteAsset", "return HookManagerBaseAsset"),
            ("assert_order_owner", "== context::authority()", "!= context::authority()"),
            ("cancel_twamm", "assert_order_owner(", "assert_order_exists("),
            ("twamm_slice_amount", "return min_quantity", "return max_quantity"),
            ("twamm_min_slice_out", "scale: 28", "scale: 12"),
            ("twamm_min_slice_out", "amount_in >= remaining", "amount_in > remaining"),
            ("settle_twamm_slice", "route_exact_in_base", "route_exact_in_quote"),
            ("settle_twamm_slice", "amount_out >= min_out", "amount_out >= zero_quantity()"),
            ("record_twamm_fill", "- amount_in;", "+ amount_in;"),
            ("record_twamm_fill", "+ amount_out;", "+ amount_in;"),
            ("claim_twamm", "let amount = executed - claimed", "let amount = executed"),
            ("claim_twamm", "TwammOrderClaimedOut[order_id] = executed", "TwammOrderClaimedOut[order_id] = claimed"),
            ("claim_twamm", "destination: context::authority()", "destination: HookManagerOwner"),
        ))

    def test_sync_refunds_only_the_writer_without_touching_reserves(self):
        self.mutations(False, (
            ("assert_owner", "OptFactoryOwner == context", "OptFactoryOwner != context"),
            ("sync_series", "authorize(Admin)", "authorize(anyone)"),
            ("sync_series", "assert_owner();", ""),
            ("sync_series", "if !OptFactorySeriesKind", "if OptFactorySeriesKind"),
            ("sync_series", "== zero_quantity()", ">= zero_quantity()"),
            ("sync_series", "refund_writer(series_id: series_id);",
             "if false { refund_writer(series_id: series_id); }"),
            ("fund_series_collateral", "OptFactorySeriesWriter[series_id] = writer",
             "OptFactorySeriesWriter[series_id] = OptFactoryAccount"),
            ("series_free_collateral", "get(series_id)", "get(0)"),
            ("refund_writer", "if free > zero_quantity()", "if free >= zero_quantity()"),
            ("refund_writer", "amount: free);", "amount: free - 1);"),
            ("refund_writer", "amount: free,", "amount: free + 1,"),
            ("refund_writer", ".get(series_id)", ".get(0)"),
            ("refund_writer", "OptFactorySeriesWriter.remove(series_id)", "OptFactorySeriesWriter.remove(0)"),
            ("debit_writer", "free - amount", "free + amount"),
            ("debit_writer", "OptFactoryWriterFreeCollateral - amount",
             "OptFactoryWriterFreeCollateral + amount"),
            ("move_settlement_asset", "destination: destination,", "destination: context::authority(),"),
            ("update_utilisation", "let activate =", "refund_writer(series_id: series_id); let activate ="),
        ))


if __name__ == "__main__":
    unittest.main()
