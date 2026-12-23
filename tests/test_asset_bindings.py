# SPDX-License-Identifier: Apache-2.0
"""In-memory operand changes and positive coverage of the current writer table."""
from collections import Counter
from dataclasses import replace
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import asset_bindings as bindings
import check_asset_access as access


class AssetBindings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.snapshot = access.Snapshot.read(ROOT)
        cls.nodes = access.graph(cls.snapshot)
        cls.table = bindings.bindings(cls.snapshot, cls.nodes)

    def edited(self, file, old, new):
        path = ROOT / "contracts" / file
        source = self.snapshot.sources[path].decode()
        self.assertEqual(source.count(old), 1)
        sources = {**self.snapshot.sources, path: source.replace(old, new).encode()}
        return replace(self.snapshot, sources=sources)

    def test_inventory(self):
        self.assertEqual(bindings.check(self.snapshot, self.nodes), 127)
        self.assertEqual(sum(len(f.params) for f in self.table.values()), 330)
        self.assertEqual(sum(len(f.calls) for f in self.table.values()), 121)
        self.assertEqual(sum(len(f.writes) for f in self.table.values()), 42)
        self.assertEqual(sum(self.nodes[k].kind == "kotoage" for k in self.table), 87)
        self.assertEqual(sum(f.private for f in self.table.values()), 40)
        self.assertEqual(sum(len(f.aliases) for f in self.table.values()), 12)
        for name, f in self.table.items():
            self.assertEqual([op for op, _ in f.writes], self.nodes[name].direct)
            self.assertEqual([t for t, _ in f.calls], [t for t in self.nodes[name].calls if t in self.table])
            for target, args in f.calls:
                self.assertEqual([k for k, _ in args], self.table[target].params)
        self.assertEqual(bindings.render(dict(reversed(self.table.items()))), bindings.OUTPUT.read_text())

    def test_scoped_authority(self):
        router = "dlmm.dlmm_router.route_swap_impl"
        self.assertTrue(self.table[router].private)
        self.assertEqual(self.table[router].aliases, ["trader"])
        # The same spelling in a pool helper names a parameter.
        pool = self.table["dlmm.dlmm_pool.swap_direction"]
        self.assertIn("trader", pool.params)
        self.assertNotIn("trader", pool.aliases)
        self.assertFalse(self.table["dlmm.dlmm_pool.swap_exact_in_base"].private)
        self.assertFalse(self.table["dlmm.dlmm_router.route_exact_in_base"].private)
        self.assertTrue(self.table["options.factory.buy_position"].private)
        self.assertTrue(self.table["perps.perps_engine.liquidate_position"].private)
        for name, record in self.table.items():
            for child, _ in record.calls:
                if name.rsplit(".", 1)[0] != child.rsplit(".", 1)[0]:
                    self.assertFalse(self.table[child].private)

    def test_authority_drift(self):
        file = "dlmm/dlmm_router.ko"
        declaration = "let trader = context::authority();"
        changed = self.edited(file, declaration, "let trader = RouterContractAccount;")
        self.assertEqual(access.graph(changed), self.nodes)
        with self.assertRaisesRegex(ValueError, "stale"):
            bindings.check(changed, self.nodes)
        for replacement in (declaration + " trader = RouterContractAccount;",
                            declaration + " let trader = RouterContractAccount;",
                            "var trader = context::authority();"):
            with self.subTest(replacement=replacement), self.assertRaisesRegex(
                    ValueError, "reassigned|shadowed|immutable"):
                bindings.check(self.edited(file, declaration, replacement), self.nodes)
        declaration = "fn move_asset(AccountId source, AccountId destination, quantity amount) {"
        with self.assertRaisesRegex(ValueError, "shadowed writer operand source"):
            bindings.check(self.edited("cover/policy_manager.ko", declaration,
                                       declaration + " let source = destination;"), self.nodes)

    def test_scalar_names_and_scope(self):
        name = "cover.policy_manager.move_asset"
        self.assertEqual(self.table[name].states["CoverAccount"], "account")
        self.assertEqual(self.table[name].states["CoverSettlementAsset"], "asset")
        file = "cover/policy_manager.ko"
        decl = "state AccountId CoverAccount;"
        head = "fn move_asset(AccountId source, AccountId destination, quantity amount) {"
        for old, new, error in [
            (decl, decl + " " + decl, "ambiguous"),
            (decl, "state AssetDefinitionId CoverAccount;", "stale"),
            (decl, decl + " state AccountId source;", "parameter shadows"),
            (head, head + " let CoverAccount = destination;", "shadowed"),
            (head, head + " CoverAccount = source;", "reassigned"),
        ]:
            with self.subTest(new=new), self.assertRaisesRegex(ValueError, error):
                bindings.check(self.edited(file, old, new), self.nodes)

    def test_alias_scope_rejections(self):
        alias = "let user = context::authority();"
        def extract(body):
            return bindings._aliases("sample.call", ["payer"], bindings.permission_tokens(body))

        self.assertEqual(extract(alias + " send(user, payer);"), ["user"])
        self.assertEqual(extract("/* let user = context::authority(); */ send(payer);"), [])
        for body in (
            "let payer = context::authority();", "send(user); " + alias,
            "if ready { " + alias + " }", "if let user = context::authority();",
            alias + " if ready { let user = payer; }", alias + " let user = context::authority();",
            alias + " var user = payer;", alias + " for user in range(3) {}",
            alias + " if let Option::some(user) = get() {}", alias + " (user) = payer;",
            alias + " match row { Option::some(user) => true, Option::none => false }",
            alias + " (user, other) = row;", alias + " user += amount;", alias + " user.x = payer;",
            "let (payer, other) = row;", "if ready { payer = account; }", "payer[id] = other;",
            "match row { (payer, other) => true }", "if let Option::some(payer) = get() {}",
        ):
            with self.subTest(body=body), self.assertRaises(ValueError):
                extract(body)

    def test_parameterless_positional_and_imported_calls(self):
        self.assertEqual(self.table["perps.perps_engine.native_lifecycle_tick"].params, [])
        pair = "dlmm.dlmm_pool.transfer_pair"
        self.assertEqual(self.table[pair].params, ["source", "destination", "base", "quote"])
        self.assertEqual(self.table["dlmm.dlmm_pool.remove_position_liquidity"].calls, [(pair, [
            ("source", "VaultAccount"), ("destination", "recipient"),
            ("base", "base_out"), ("quote", "quote_out")])])
        self.assertEqual(self.table["bridge.sccp_bridge.register_bridge_asset"].calls, [
            ("bridge.sccp_bridge.charge_listing_fee", [("registrant", "registrant")])])
        linked = self.table["dlmm_hooks.hook_manager.settle_twamm_slice"]
        self.assertEqual(linked.calls, [
            ("dlmm.dlmm_router.route_exact_in_" + side, [("amount_in", "amount_in"), ("min_out", "min_out")])
            for side in ("base", "quote")])

    def test_literals_and_nested_calls(self):
        sale = self.table["launchpad.sale_factory.create_token_sale"]
        self.assertEqual(sale.writes[0], ("register", [
            ("asset_definition", "sale_asset"), ("name", '"SALE"'), ("spec", "NumericSpec::fractional(28)"),
            ("mintable", "Mintable::Once"), ("owning_domain", "owning_domain")]))
        self.assertEqual(sale.writes[1][0], "mint")
        self.assertEqual(sale.calls[0][1][-1], ("amount", "initial_supply-claim_inventory-seed_inventory"))
        self.assertIn(r'("name", "\"SALE\"")', bindings.OUTPUT.read_text())
        pay = self.table["perps.perps_engine.liquidate_position"].calls
        self.assertIn(("perps.perps_engine.settle_collateral", [
            ("recipient", "PerpsPositionOwner.get(key:position_id).unwrap_or(default:PerpsOwner)"),
            ("amount", "min_int(a:owner_residual_request,b:payout_budget-settled_keeper_reward)")]), pay)
        self.assertEqual(self.table["perps.perps_engine.move_asset_if_needed"].writes[0][1][-1],
                         ("amount", "checked_quantity(amount)"))

    def test_repeated_helper_operands(self):
        root = "batch_amm.epoch_auction.settle_order"
        original = self.table[root].calls
        self.assertEqual(Counter(t for t, _ in original), {"batch_amm.epoch_auction.move_asset_if_needed": 4})
        self.assertEqual([dict(a)["amount"] for _, a in original],
                         ["base_out", "quote_refund", "quote_out", "base_refund"])
        changed = self.edited("batch_amm/epoch_auction.ko", "amount: quote_refund,", "amount: quote_out,")
        # Both the target sequence and the principal path language are unchanged.
        self.assertEqual(access.graph(changed), self.nodes)
        modified = bindings.bindings(changed, self.nodes)[root].calls
        self.assertEqual(modified, [original[0], original[2], *original[2:]])
        with self.assertRaisesRegex(ValueError, "stale"):
            bindings.check(changed, self.nodes)

    def test_named_order_and_layout(self):
        old = "source: source, destination: destination, asset: BaseAsset, amount: base"
        changed = self.edited("dlmm/dlmm_pool.ko", old,
                              "amount: base, source: source, /* reviewed */ asset: BaseAsset, destination: destination,")
        self.assertEqual(bindings.check(changed, self.nodes), 127)

    def test_bad_calls_or_headers(self):
        pool = "dlmm/dlmm_pool.ko"
        named = "asset: BaseAsset, amount: base"
        for old, new, reason in (
            (named, "asset: BaseAsset", "argument count"),
            (named, "asset: BaseAsset, quantity: base", "unknown or missing"),
            (named, "asset: BaseAsset, asset: base", "duplicate argument"),
            (named, "BaseAsset, amount: base", "mixed positional"),
            (named, "asset: BaseAsset, amount:", "missing or unsupported"),
            (named, "asset: BaseAsset, amount: base quote", "unsupported argument syntax"),
            (named, "asset: BaseAsset, amount: base + quote", "unsupported argument syntax"),
            ("_ destination, quantity _ base, quantity _ quote",
             "_ destination, quantity _ base, quantity _ base", "duplicate parameter"),
            ("_ destination, quantity _ base, quantity _ quote",
             "_ destination, Unknown _ base, quantity _ quote", "parameter type"),
            ("transfer_pair(VaultAccount, recipient, base_out, quote_out)",
             "transfer_pair(VaultAccount, recipient, quote_out)", "argument count"),
        ):
            with self.subTest(new=new), self.assertRaisesRegex(ValueError, reason):
                bindings.check(self.edited(pool, old, new), self.nodes)

    def test_source_drift(self):
        for file, old, new, reason in (
            ("launchpad/sale_factory.ko", 'name: "SALE"', 'name: "SALE "', "direct operands"),
            ("launchpad/sale_factory.ko", "amount: initial_supply - claim_inventory - seed_inventory,",
             "amount: initial_supply - claim_inventory,", "stale"),
            ("dlmm/dlmm_pool.ko", "transfer_pair(VaultAccount, recipient, base_out, quote_out)",
             "transfer_pair(VaultAccount, recipient, quote_out, base_out)", "stale"),
            ("dlmm/dlmm_pool.ko", "_ destination, quantity _ base, quantity _ quote",
             "_ destination, quantity _ quote, quantity _ base", "stale"),
            ("perps/perps_engine.ko", "b: payout_budget - settled_keeper_reward",
             "b: payout_budget - payout_budget", "stale"),
        ):
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, reason):
                bindings.check(self.edited(file, old, new), self.nodes)

    def test_missing_or_stale_table(self):
        with patch.object(bindings, "OUTPUT") as path:
            path.is_file.return_value = False
            with self.assertRaisesRegex(ValueError, "missing"):
                bindings.check(self.snapshot, self.nodes)
            path.is_file.return_value = True
            path.read_bytes.return_value = bindings.render(self.table).replace("quote_refund", "other").encode()
            with self.assertRaisesRegex(ValueError, "stale"):
                bindings.check(self.snapshot, self.nodes)


if __name__ == "__main__":
    unittest.main()
