# SPDX-License-Identifier: Apache-2.0
"""In-memory drift controls for the DLMM request and settlement projections."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_swap_intent as proof


class SwapIntent(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.src = proof.sources()

    def test_reviewed(self):
        proof.check(self.src)

    def reject(self, key, old, new, after=""):
        text = self.src[key]
        start = text.index(after)
        self.assertIn(old, text[start:])
        changed = text[:start] + text[start:].replace(old, new, 1)
        self.assertNotEqual(changed, text)
        with self.assertRaises(ValueError):
            proof.check({**self.src, key: changed})

    def test_all_six_signatures_and_selectors(self):
        for contract, _, name, _ in proof.SELECTORS:
            root = f"dlmm.dlmm_{contract}.{name}"
            with self.subTest(root=root):
                self.reject(contract, "quantity amount_in", "decimal amount_in", f"kotoage fn {name}(")
                self.reject("signatures", '"min_out"', '"amount_in"', f'"{root}"')
                self.reject("model", f'"{root}"', f'"{root}_other"')
        self.reject("pool", "authorize(AssetOps)", "authorize(Admin)", "kotoage fn swap_exact_in(")
        self.reject("router", "fn route_swap(", "fn other(")

    def test_state_bindings(self):
        for contract, old, new in (
            ("pool", "base_asset != quote_asset", "base_asset == quote_asset"),
            ("pool", "VaultAccount = vault_account;", "if true { VaultAccount = vault_account; }"),
            ("pool", "BaseAsset = base_asset;", "BaseAsset = quote_asset;"),
            ("pool", "AdminRenounced = 0;", "AdminRenounced = 0; vault_account = launchpad_executor;"),
            ("router", "PoolContract = pool_contract;", "PoolContract = other;"),
            ("router", "RouterContractAccount = context::seiyaku_subject()", "RouterContractAccount = guardian"),
            ("router", "SwapHistoryHead = 0;", "SwapHistoryHead = 0; PoolContract += pool_contract;"),
        ):
            with self.subTest(contract=contract, old=old):
                self.reject(contract, old, new, "hajimari(")

    def test_pool_direction_fill_and_vault_moves(self):
        for method, old, new in (
            ("swap_exact_in", "require_full_fill: 0", "require_full_fill: 1"),
            ("swap_exact_in_base", "require_full_fill: 1", "require_full_fill: 0"),
            ("swap_exact_in_quote", "base_input: 0", "base_input: 1"),
            ("swap_exact_in_base", "recipient: context::authority()", "recipient: PoolOwner"),
            ("swap_exact_in_impl", "input_asset == QuoteAsset", "input_asset == BaseAsset"),
            ("swap_exact_in_impl", "min_out: min_out", "min_out: amount_in"),
            ("swap_direction", "let amount_used = plan.0", "let amount_used = amount_in"),
            ("swap_direction", "destination: VaultAccount,", "destination: recipient,"),
            ("swap_direction", "asset: output_asset,", "asset: input_asset,"),
            ("swap_direction", "amount: amount_used,", "amount: amount_in,"),
            ("checked_swap_debit", "amount_used == amount_in", "amount_used <= amount_in"),
            ("move_asset_if_needed", "source != destination", "source == destination"),
        ):
            with self.subTest(method=method, old=old):
                self.reject("pool", old, new, f"fn {method}(")

    def test_call_order(self):
        for key, method, first, second, end in (
            ("pool", "swap_direction", "move_asset_if_needed(", "move_asset_if_needed(", "return amount_out;"),
            ("router", "route_swap_impl", "let amount_out =", "ledger::asset::transfer(", "record_swap_history("),
        ):
            with self.subTest(method=method):
                src = self.src[key]
                a = src.index(first, src.index(f"fn {method}("))
                b = src.index(second, a + len(first))
                c = src.index(end, b + len(second))
                self.reject(key, src[a:c], src[b:c] + src[a:b])

    def test_coordinated_tick_and_contract_change(self):
        # A matching tick calculation still has to select Venue.input.
        pool = self.src["pool"].replace("let input_asset = base_input == 1 ? BaseAsset : QuoteAsset;",
                                        "let input_asset = base_input == 1 ? QuoteAsset : BaseAsset;")
        arithmetic = self.src["arithmetic"].replace("if c.baseInput then c.baseScale else c.quoteScale",
                                                    "if c.baseInput then c.quoteScale else c.baseScale")
        proof.arithmetic.check(pool, arithmetic, self.src["fees"], self.src["execution"])
        with self.assertRaisesRegex(ValueError, "input_asset"):
            proof.check({**self.src, "pool": pool, "arithmetic": arithmetic})

    def test_router_nested_call(self):
        self.reject("router", "dlmm_pool.to", "dlmm_router.to")
        for method, old, new in (
            ("route_swap", "input_is_base: input_is_base", "input_is_base: 1"),
            ("route_exact_in_base", "input_is_base: 1", "input_is_base: 0"),
            ("route_exact_in_quote", "input_is_base: 0", "input_is_base: 1"),
            ("route_swap_impl", "context::authority()", "RouterOwner"),
            ("route_swap_impl", "address: PoolContract", "address: other"),
            ("route_swap_impl", "swap_exact_in_base(", "swap_exact_in_quote("),
            ("route_swap_impl", "swap_exact_in_quote(", "swap_exact_in("),
            ("route_swap_impl", "amount_in: amount_in,", "amount_in: min_out,"),
            ("route_swap_impl", "amount: amount_out,", "amount: min_out,"),
        ):
            with self.subTest(method=method, old=old):
                start = "let trader =" if old == "context::authority()" else f"fn {method}("
                self.reject("router", old, new, start)

    def test_lean_rules(self):
        for key, old, new in (
            ("model", ".pool => false", ".pool => true"),
            ("model", 'd.base then "1" else "0"', 'd.base then "0" else "1"'),
            ("model", "d.router ≠ i", "d.router = i"),
            ("model", "amount minimum r.full", "amount minimum false"),
            ("model", "q.trader q.used q.paid", "q.trader q.amount q.paid"),
            ("model", "decide (instructions d r q = ops)", "true"),
            ("model", "q.minimum ≤ q.paid", "q.minimum ≤ q.amount"),
            ("model", "Settlement (venue a.ticket) r q s z", "True"),
            ("execution", "run p.cfg ((keys p amount).map p.read) amount minOut full",
             "run p.cfg ((keys p amount).map p.read) amount 0 full"),
            ("indexed", "transfer vault recipient outputUnits", "transfer vault trader outputUnits"),
            ("flows", "transfer router user paid", "transfer router vault paid"),
        ):
            with self.subTest(key=key, old=old):
                self.reject(key, old, new)


if __name__ == "__main__":
    unittest.main()
