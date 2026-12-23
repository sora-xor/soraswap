# SPDX-License-Identifier: Apache-2.0
"""In-memory changes to n3x writer declarations, arguments and settlement."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_n3x_intent as proof


class N3xIntent(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.src = proof.sources()

    def test_reviewed(self):
        proof.check(self.src)

    def reject(self, key, old, new, anchor=""):
        source = self.src[key]
        start = source.index(anchor)
        self.assertIn(old, source[start:])
        changed = source[:start] + source[start:].replace(old, new, 1)
        with self.assertRaises(ValueError):
            proof.check({**self.src, key: changed})

    def test_routes(self):
        for method, field in (
            ("deposit_and_mint", "usdt_in"),
            ("burn_and_redeem", "n3x_amount"),
            ("claim_fees", "recipient"),
        ):
            root = f"n3x.n3x_hub.{method}"
            with self.subTest(root=root):
                self.reject("hub", field, "other", f"kotoage fn {method}(")
                self.reject("signatures", f'"{field}"', '"other"', f'"{root}"')
                self.reject("model", f'"{root}"', f'"{root}_other"')
                self.reject("model", f'"{field}"', '"other"', "def read ")
        self.reject("model", '⟨"recipient",.account⟩', '⟨"recipient",.asset⟩')
        self.reject("model", "return .deposit x y z", "return .deposit y x z")
        self.reject("model", "ρ.account recipient", 'ρ.account "other"')

    def test_pricing_and_execution(self):
        for key, old, new in (
            ("hub", "amount: usdt_in,", "amount: usdc_in,"),
            ("hub", "amount: n3x_amount);", "amount: redeemed);"),
            ("hub", "destination: recipient,", "destination: HubOwner,"),
            ("hub", "assert_not_vault(recipient);", ""),
            ("execution", "quoteMint c ctx s x y z =", "quoteMint c ctx s z y x ="),
            ("execution", "0 < sum (amounts c s q)", "0 ≤ sum (amounts c s q)"),
            ("execution", "claimPlan c.hub s recipient", "claimPlan c.hub s ctx.actor"),
            ("execution", "if who = recipient then", "if who = ctx.actor then"),
            ("model", "routes.find?", "[Route.claim].find?"),
            ("model", "ρ.account (users t.key).account", "some d.ctx.actor"),
            ("model", "prepare d.cfg d.ctx d.state i", "prepare d.cfg d.ctx emptyBook i"),
            ("model", "decide (p.ops = ops)", "true"),
            ("model", "reserves p.book = 0", "True"),
            ("model", "z.supply coin +", "s.supply coin +"),
            ("model", "p.ops = ops ∧", "True ∧"),
            ("model", "(⟨d.state,[],none⟩,s)", "(p,s)"),
        ):
            with self.subTest(key=key, old=old):
                self.reject(key, old, new)


if __name__ == "__main__":
    unittest.main()
