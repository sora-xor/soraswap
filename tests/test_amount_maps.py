# SPDX-License-Identifier: Apache-2.0
"""Source variation checks for operation-indexed quantity selectors."""
from collections import Counter
from dataclasses import replace
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import amount_maps as maps
import check_asset_access as access


class AmountMaps(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.snapshot = access.Snapshot.read(ROOT)
        cls.nodes = access.graph(cls.snapshot)
        cls.projection = maps.Projection(cls.snapshot, cls.nodes)

    def edit(self, file, old, new):
        path = ROOT / "contracts" / file
        source = self.snapshot.sources[path].decode()
        self.assertIn(old, source)
        changed = source.replace(old, new, 1).encode()
        return replace(self.snapshot, sources={**self.snapshot.sources, path: changed})

    def reject(self, file, old, new, error):
        with self.subTest(file=file, new=new):
            change = self.edit(file, old, new)
            with self.assertRaisesRegex(ValueError, error):
                maps.check(change, access.graph(change))

    def test_coverage(self):
        self.assertEqual(maps.check(self.snapshot, self.nodes), 28)
        p = self.projection
        sites = [r for root in p.params for r in p.walk(root)]
        self.assertEqual(len(sites), 36)
        self.assertEqual({r.writer for r in sites}, set(maps.LOCALS))
        self.assertEqual(Counter(r.operation.split()[0] for r in sites),
                         {".required": 2, ".zero": 27, ".difference": 3, ".slice": 4})
        self.assertEqual(Counter(r.key.split()[0] for r in sites),
                         {".signed": 31, ".observed": 5})
        self.assertEqual(Counter(r.key for r in sites if r.key.startswith(".observed")),
                         {'.observed "trigger.escrow_id"': 1, '.observed "scan.twamm_slot"': 4})

    def test_imported_writers(self):
        p = self.projection
        for name in ("seed_liquidity", "finalize_sale_activation"):
            rows = list(p.walk("launchpad.sale_factory." + name))
            self.assertEqual(Counter(r.expression for r in rows),
                             {"base_amount": 2, "quote_amount": 2, "proceeds": 1})
            self.assertEqual({r.writer for r in rows}, {"launchpad.sale_factory.activate_seed"})
            self.assertEqual({r.key for r in rows}, {'.signed "sale"'})
        self.assertEqual(list(p.walk("launchpad.liquidity_executor.seed_liquidity")), [])
        # Nested pool debits are calculated from a swap plan in another frame.
        tick = list(p.walk("dlmm_hooks.hook_manager.native_twamm_tick"))
        self.assertEqual([r.expression for r in tick], ["amount_in"] * 4)

    def test_identity_and_type(self):
        file = "operators/registry.ko"
        read = "let amount = OperatorUnbonding.get(key: service).unwrap_or(default: 0);"
        # A change to the local source alone can leave every write argument and edge intact.
        changed = self.edit(file, read, read.replace("OperatorUnbonding", "OperatorFeesAccrued"))
        self.assertEqual(access.graph(changed), self.nodes)
        self.assertEqual(maps.ab.bindings(changed, self.nodes), self.projection.bindings)
        with self.assertRaisesRegex(ValueError, "stale AmountMaps"):
            maps.check(changed, self.nodes)
        declaration = "state StateMap<Name, quantity> OperatorUnbonding;"
        self.reject(file, declaration, declaration.replace("quantity", "int"), "invalid quantity map")
        self.reject(file, read, read.replace("default: 0", "default: 1"), "unexpected amount default")
        self.reject(file, read, read + " amount = 1;", "reassigned writer operand")
        self.reject(file, read, "if true { " + read + " }", "outside binding scope")
        self.reject(file, read, read + " if true { var amount = 0; }", "shadowed writer operand")

    def test_accessors_and_defaults(self):
        file = "batch_amm/epoch_auction.ko"
        self.reject(file, "fn order_amount_value(Name order_id)", "fn order_amount_value(Name other)",
                    "unreviewed map helper")
        self.reject(file, "return OrderAmount.get(order_id).unwrap_or(zero_quantity());",
                    "return OrderAmount.get(order_id).unwrap_or(1);", "unreviewed map helper")
        self.reject(file, "let quantity zero = 0;", "let quantity zero = 1;", "unreviewed map helper")
        old = "let shares = RedemptionShares.get(key: redemption_id).expect(RwaError::IncompleteMarketConfiguration);"
        self.reject("rwa/market.ko", old,
                    "let shares = RedemptionShares.get(key: redemption_id).unwrap_or(default: 0);",
                    "unexpected quantity map coverage")

    def test_difference(self):
        file = "dlmm_hooks/hook_manager.ko"
        old = "let amount = executed - claimed;"
        self.reject(file, old, "let amount = claimed - executed;", "unexpected claim difference")
        self.reject(file, "require(executed > claimed,", "require(executed >= claimed,",
                    "unexpected claim difference")
        self.reject(file, "let claimed = TwammOrderClaimedOut", "let claimed = TwammOrderExecutedOut",
                    "stale AmountMaps")
        self.reject("launchpad/sale_factory.ko",
                    "let proceeds = Raised.get(sale).unwrap_or(zero_quantity()) - base_amount;",
                    "let proceeds = Raised.get(sale).unwrap_or(zero_quantity()) - quote_amount;",
                    "unexpected proceeds difference")

    def test_scan(self):
        file = "dlmm_hooks/hook_manager.ko"
        self.reject(file, "let slot = (first - 1 + offset) % 64 + 1;",
                    "let slot = (first - 1 + offset) % 32 + 1;", "unexpected slice selector")
        self.reject(file, "if left <= right {", "if left >= right {", "unreviewed map helper")
        self.reject(file, "right: TwammOrderSliceIn.get(order_id).unwrap_or(zero_quantity()),",
                    "right: TwammOrderRemainingIn.get(order_id).unwrap_or(zero_quantity()),",
                    "unreviewed map helper")
        old = "let amount_in = twamm_slice_amount(order_id: order_id);"
        self.reject(file, old, old + " amount_in = zero_quantity();", "reassigned writer operand")


if __name__ == "__main__":
    unittest.main()
