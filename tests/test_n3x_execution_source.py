# SPDX-License-Identifier: Apache-2.0
"""In-memory drift controls for the N3xHub source and its Lean equations."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_n3x_clauses as public
import check_n3x_execution as proof
from proof_clauses import tokens


class N3xExecutionSource(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = proof.CONTRACT.read_text()
        cls.model = proof.MODEL.read_text()
        cls.shared = proof.dependencies()

    def test_reviewed_pair_and_comments(self):
        proof.check(self.source, self.model, self.shared)
        source = self.source.replace("if kusd_in > 0", "// retained final leg\n        if kusd_in  >  0")
        model = self.model.replace("def burnPlan", "/-- Reviewed payout. -/\ndef burnPlan")
        proof.check(source, model, self.shared)

    def check_changes(self, changes):
        for stage, old, new in changes:
            with self.subTest(stage=stage, change=old):
                self.assertIn(old, self.source)
                with self.assertRaisesRegex(ValueError, stage):
                    proof.check_source(self.source.replace(old, new, 1), self.shared["N3x"])

    def test_initialization_and_controls(self):
        self.check_changes([
            ("declaration", "permission AssetOps", "permission Admin"),
            ("storage", "quantity FeeReserveUsdc", "int FeeReserveUsdc"),
            ("basket cap", "MAX_BASKET_TOTAL = 10_", "MAX_BASKET_TOTAL = 11_"),
            ("configuration", "fee_bps < 10_000", "fee_bps <= 10_000"),
            ("configuration", "kusd_bps == 10_000", "kusd_bps <= 10_000"),
            ("configuration", "tolerance_bps <= 10_000", "tolerance_bps < 10_000"),
            ("authority", "HubInitialized == 1", "HubInitialized >= 0"),
            ("authority", "HubOwner == context", "HubOwner != context"),
            ("authority", "account != VaultAccount", "account == VaultAccount"),
            ("init_owner", "return context::authority()", "return VaultAccount"),
            ("hajimari", "validate_fee_bps(redeem_fee_bps);", ""),
            ("hajimari", "HubOwner = init_owner()", "HubOwner = vault_account"),
            ("hajimari", "KusdAsset = kusd_asset", "KusdAsset = usdc_asset"),
            ("hajimari", "TargetToleranceBps = 0", "TargetToleranceBps = 1"),
            ("hajimari", "MintFeesAccrued = 0", "MintFeesAccrued = 1"),
            ("hajimari", "TargetUsdcBps = target_usdc_bps", "TargetUsdcBps = target_usdt_bps"),
            ("set_target_tolerance_bps", "assert_owner();", ""),
            ("set_target_tolerance_bps", "TargetToleranceBps = tolerance_bps", "TargetToleranceBps = 0"),
            ("claim_fees", "fn claim_fees(AccountId recipient) authorize(AssetOps)",
             "fn claim_fees(AccountId recipient) authorize(anyone)"),
            ("claim_fees", "assert_owner();\n        assert_not_vault(recipient);", "assert_not_vault(recipient);"),
            ("claim_fees", "assert_not_vault(recipient);", "assert_not_vault(HubOwner);"),
            ("claim_fees", "total_claimed > 0", "total_claimed >= 0"),
        ])

    def test_terms_and_quotes(self):
        self.check_changes([
            ("scale and fee", "numeric_scale.unwrap_or(28)", "numeric_scale.unwrap_or(18)"),
            ("scale and fee", "Rounding::floor", "Rounding::ceil"),
            ("scale and fee", "divisor: 10_000", "divisor: 1_000"),
            ("scale and fee", "floor_at_scale(amount, scale) == amount", "amount >= 0"),
            ("scale and fee", "fee_amount(amount, MintFeeBps", "fee_amount(amount, RedeemFeeBps"),
            ("deposit_on_target", "gap_after <= TargetToleranceBps", "gap_after < TargetToleranceBps"),
            ("deposit_on_target", "fn target_gap", "fn extra() { TotalN3x = 1; } fn target_gap"),
            ("mint_terms", "usdc_in >= 0", "usdc_in >= -1"),
            ("mint_terms", "deposit_fee(kusd_in, KusdAsset)", "deposit_fee(kusd_in, UsdtAsset)"),
            ("mint_terms", "usdt_in - usdt_fee", "usdt_in + usdt_fee"),
            ("mint_terms", "usdc_in <= MAX_BASKET_TOTAL", "usdc_in < MAX_BASKET_TOTAL"),
            ("mint_terms", "net_kusd <= MAX_BASKET_TOTAL", "net_kusd >= MAX_BASKET_TOTAL"),
            ("mint_terms", "deposit_on_target(net_usdt, net_usdc, net_kusd)", "true"),
            ("mint_terms", "floor_at_scale(net, asset_scale(N3xAsset))", "net"),
            ("redemption_leg", "from_quantity(value: burned)", "from_quantity(value: basket)"),
            ("redemption_leg", "from_quantity(value: supply)", "from_quantity(value: burned)"),
            ("redemption_leg", "fee_amount(gross, fee_bps", "fee_amount(basket, fee_bps"),
            ("redemption_leg", "gross - fee, fee", "gross, fee"),
            ("redemption_terms", "n3x_amount > 0", "n3x_amount >= 0"),
            ("redemption_terms", "n3x_amount <= total", "n3x_amount < total"),
            ("redemption_terms", "asset_scale(N3xAsset)) == n3x_amount", "28) == n3x_amount"),
            ("redemption_terms", "asset_scale(UsdcAsset), RedeemFeeBps", "asset_scale(UsdcAsset), MintFeeBps"),
            ("redemption_terms", "usdt.1, usdc.1, kusd.1", "usdc.1, usdt.1, kusd.1"),
            ("quote_mint", "return terms.0;", "return terms.1;"),
            ("quote_redeem", "terms.0 + terms.1 + terms.2", "terms.0 + terms.2"),
            ("quote_redemption_assets", "return (terms.0, terms.1, terms.2)", "return (terms.1, terms.0, terms.2)"),
        ])

    def test_payments_and_post_state(self):
        self.check_changes([
            ("deposit_and_mint", "assert_not_vault(user);", ""),
            ("deposit_and_mint", "minted > 0", "minted >= 0"),
            ("deposit_and_mint", "if usdc_in > 0", "if usdc_in >= 0"),
            ("deposit_and_mint", "source: user,", "source: VaultAccount,"),
            ("deposit_and_mint", "amount: kusd_in,", "amount: net_kusd,"),
            ("deposit_and_mint", "mint(account: user", "mint(account: HubOwner"),
            ("deposit_and_mint", "BasketUsdc + net_usdc", "BasketUsdc + usdc_in"),
            ("deposit_and_mint", "FeeReserveKusd + kusd_fee", "FeeReserveKusd + usdc_fee"),
            ("deposit_and_mint", "TotalN3x + minted", "TotalN3x + minted + 1"),
            ("burn_and_redeem", "redeemed > 0", "redeemed >= 0"),
            ("burn_and_redeem", "burn(account: user", "burn(account: VaultAccount"),
            ("burn_and_redeem", "if usdt_out > 0", "if usdt_out == 0"),
            ("burn_and_redeem", "destination: user,", "destination: HubOwner,"),
            ("burn_and_redeem", "amount: usdc_out,", "amount: kusd_out,"),
            ("burn_and_redeem", "BasketUsdt - (usdt_out + usdt_fee)", "BasketUsdt - usdt_out"),
            ("burn_and_redeem", "RedeemFeesAccrued + usdt_fee", "RedeemFeesAccrued - usdt_fee"),
            ("burn_and_redeem", "TotalN3x - n3x_amount", "TotalN3x + n3x_amount"),
            ("claim_fees", "let kusd_amount = FeeReserveKusd;", "let kusd_amount = FeeReserveUsdc;"),
            ("claim_fees", "FeeReserveKusd = 0;\n        if usdt_amount", "if usdt_amount"),
            ("claim_fees", "destination: recipient,", "destination: HubOwner,"),
            ("claim_fees", "return total_claimed;", "return usdc_amount;"),
            ("after N3xHub", "return total_claimed;", "return total_claimed; } } seiyaku Extra { fn x() {"),
        ])
        for name, first, second, stop in [
            ("deposit_and_mint", "if usdt_in > 0", "if usdc_in > 0", "if kusd_in > 0"),
            ("burn_and_redeem", "ledger::asset::burn(", "if usdt_out > 0", "if usdc_out > 0"),
            ("claim_fees", "if usdt_amount > 0", "if usdc_amount > 0", "if kusd_amount > 0"),
        ]:
            # All original calls and arguments remain, only the order differs.
            with self.subTest(order=name):
                i, j, k = map(self.source.index, (first, second, stop))
                reordered = self.source[:i] + self.source[j:k] + self.source[i:j] + self.source[k:]
                with self.assertRaisesRegex(ValueError, name):
                    proof.check_source(reordered, self.shared["N3x"])

    def test_equations_and_supporting_definitions(self):
        for module, old, new in [
            ("N3xExecution", "0 ≤ r ∧ r < 10000", "0 ≤ r ∧ r ≤ 10000"),
            ("N3xExecution", "ctx.readable h.token", "true"),
            ("N3xExecution", "s.tolerance * weight after", "s.tolerance * weight s.basket"),
            ("N3xExecution", "u.b ∣ y", "u.a ∣ y"),
            ("N3xExecution", "0 < sum (amounts c s q)", "0 ≤ sum (amounts c s q)"),
            ("N3xExecution", "mintFees := s.mintFees + charges", "mintFees := charges"),
            ("N3xExecution", "ctx.actor = c.owner", "true"),
            ("N3xExecution", "p.1 p.2.1 p.2.2", "p.1 p.2.2 p.2.1"),
            ("N3xExecution", "Ledger.run ctx.auth l p.ops", "Ledger.run ctx.auth l p.ops.reverse"),
            ("N3xExecution", "end Projection", "end Projection\nnamespace Projection"),
            ("N3x", "down (q * rate) 10000 t", "down (q * rate) 1000 t"),
            ("N3x", "l.basket - amount", "l.basket - (amount - charge)"),
            ("N3x", "s.total - burn", "s.total + burn"),
            ("N3x", "gap_after ≤", "gap_after <"),
            ("N3xLedger", "if q > 0 then", "if q ≥ 0 then"),
            ("N3xLedger", "move h.b fromAccount toAccount y", "move h.c fromAccount toAccount y"),
            ("N3xLedger", "N3x.gross leg amount supply tick", "N3x.gross leg amount supply 1"),
            ("Pricing", "x / (tick * d) * tick", "x / d"),
            ("Ledger", "auth s o && allowed", "auth s o || allowed"),
            ("Ledger", "debit i o.action + credit", "credit i o.action + credit"),
            ("Ledger", "run auth u tail", "run auth s tail"),
        ]:
            with self.subTest(module=module, change=old):
                texts = {**self.shared, "N3xExecution": self.model}
                self.assertIn(old, texts[module])
                texts[module] = texts[module].replace(old, new, 1)
                with self.assertRaisesRegex(ValueError, module):
                    proof.check(self.source, texts.pop("N3xExecution"), texts)


class N3xPublicSource(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = public.HUB.read_text()
        cls.model = public.MODEL.read_text()
        cls.basket = proof.dependencies()["N3x"]

    def test_every_public_clause_is_required(self):
        public.check(self.source, self.model)
        posts = [c for c in public.annotations(self.source).values() if c.kind == "ensures"]
        self.assertEqual([c.owner for c in posts],
                         ["deposit_and_mint"] * 19 + ["burn_and_redeem"] * 12 + ["claim_fees"] * 11)
        # Keep each expression intact but remove it from the public contract.
        sites = [m for m in tokens(self.source) if m[0] == "ensures"]
        for clause, site in zip(posts, sites, strict=True):
            with self.subTest(owner=clause.owner, number=clause.number):
                altered = self.source[:site.start()] + "prove" + self.source[site.end():]
                with self.assertRaises(ValueError):
                    public.translate(altered)

    def test_owners_order_and_preconditions(self):
        one, two = "ensures(n3x_amount > 0)", "ensures(result > 0)"
        public.check(self.source.replace(one, f"/* {two} */ {one} // requires(false)"), self.model)
        for old, new in [
            (one, f"{one} {one}"),
            (one, f"requires(n3x_amount > 0) {one}"),
            (one, "ensures()"),
            ("kotoage fn deposit_and_mint", "kotoage fn extra"),
            (one + "\n        " + two, two + "\n        " + one),
            ("kotoage fn claim_fees", "kotoage fn burn_and_redeem"),
        ]:
            with self.subTest(change=new):
                self.assertIn(old, self.source)
                with self.assertRaises(ValueError):
                    public.check(self.source.replace(old, new, 1), self.model)

    def test_old_scopes_and_precedence(self):
        # Entry ledger reads take entry keys too. Bound names, the actor
        # and inputs survive old(), and subsequent expressions use t again.
        for body, expected in [
            ("old(ledger::asset::balance(account: VaultAccount, asset_definition: N3xAsset))"
             " == ledger::asset::balance(account: VaultAccount, asset_definition: N3xAsset)",
             "(s.balance s.token s.vault = t.balance t.token t.vault)"),
            ("forall(AccountId who, AssetDefinitionId coin: implies(who != context::authority(),"
             " old(ledger::asset::balance(account: who, asset_definition: coin)) == 0))",
             "(∀ (who : Fin n) (coin : Asset), ((who ≠ actor) → (s.balance coin who = 0)))"),
            ("old(BasketUsdc + FeeReserveUsdc) - (BasketUsdc + FeeReserveUsdc) + usdc_in",
             "(((s.basket.usdc + s.fees.usdc) - (t.basket.usdc + t.fees.usdc)) + x.usdc)"),
            ("old(TotalN3x - n3x_amount) == TotalN3x || result > 0 && UsdtAsset == N3xAsset",
             "(((s.total - burned) = t.total) ∨ ((result > 0) ∧ (t.usdt = t.token)))"),
            ("context::authority() == VaultAccount && UsdtAsset == UsdcAsset ? usdc_in : 0",
             "(if ((actor = t.vault) ∧ (t.usdt = t.usdc)) then x.usdc else 0)"),
        ]:
            with self.subTest(body=body):
                self.assertEqual(public.Formula(tuple(m[0] for m in tokens(body))).read(), expected)

    def test_source_edits_change_exact_lean_terms(self):
        # Ignore line wrapping only for the local comparison. The guard
        # must still reject each edit against the unmodified Lean file.
        original = " ".join(self.model.split())
        for old, new, before, after in [
            ("old(ledger::asset::total_supply(asset_definition: N3xAsset))",
             "ledger::asset::total_supply(asset_definition: N3xAsset)",
             "(s.supply s.token + result)", "(t.supply t.token + result)"),
            ("old(MintFeesAccrued) + FeeReserveUsdt", "MintFeesAccrued + FeeReserveUsdt",
             "s.mintFees + t.fees.usdt", "t.mintFees + t.fees.usdt"),
            ("ensures(usdt_in >= 0", "ensures(usdt_in > 0", "x.usdt ≥ 0", "x.usdt > 0"),
            ("FeeReserveUsdc >= old(FeeReserveUsdc)", "FeeReserveUsdc >= FeeReserveUsdc",
             "t.fees.usdc ≥ s.fees.usdc", "t.fees.usdc ≥ t.fees.usdc"),
            ("implies(UsdtAsset != N3xAsset,", "implies(UsdtAsset == N3xAsset,",
             "(t.usdt ≠ t.token) →", "(t.usdt = t.token) →"),
            ("UsdtAsset == UsdcAsset ? usdc_in", "UsdtAsset == KusdAsset ? usdc_in",
             "(t.usdt = t.usdc)) then x.usdc", "(t.usdt = t.kusd)) then x.usdc"),
            ("N3xAsset == UsdcAsset ? usdc_in", "N3xAsset == UsdcAsset ? usdt_in",
             "(t.token = t.usdc) then x.usdc", "(t.token = t.usdc) then x.usdt"),
            ("coin != KusdAsset && coin != N3xAsset", "coin != KusdAsset && coin != UsdcAsset",
             "(coin ≠ t.token)) →", "(coin ≠ t.usdc)) →"),
            ("who == context::authority() && coin == N3xAsset &&", "who == VaultAccount && coin == N3xAsset &&",
             "(who = actor) ∧ (coin = t.token)", "(who = t.vault) ∧ (coin = t.token)"),
            ("coin == N3xAsset ? n3x_amount", "coin == N3xAsset ? result",
             "(coin = t.token) then burned", "(coin = t.token) then result"),
            ("old(FeeReserveUsdt) >= 0", "FeeReserveUsdt >= 0", "s.fees.usdt ≥ 0", "t.fees.usdt ≥ 0"),
            ("who == recipient && coin == UsdcAsset ? old(FeeReserveUsdc)",
             "who == recipient && coin == UsdcAsset ? FeeReserveUsdc",
             "(coin = t.usdc)) then s.fees.usdc else 0)) -",
             "(coin = t.usdc)) then t.fees.usdc else 0)) -"),
        ]:
            with self.subTest(change=old):
                self.assertIn(old, self.source)
                self.assertIn(before, original)
                altered = self.source.replace(old, new, 1)
                self.assertEqual(" ".join(public.translate(altered).split()), original.replace(before, after, 1))
                with self.assertRaisesRegex(ValueError, "N3xClauses"):
                    public.check(altered, self.model)
                # Regenerating the model from the edited clauses cannot
                # bypass the independent whole-contract review.
                with self.assertRaisesRegex(ValueError, "N3xHub"):
                    proof.check_source(altered, self.basket)

    def test_unsupported_fragments_and_unbound_names(self):
        for body in [
            "who == VaultAccount", "forall(AccountId who: coin == N3xAsset)",
            "forall(AccountId who: who == HubOwner) || who == VaultAccount",
            "forall(AssetDefinitionId who: who == UsdtAsset)",
            "ledger::asset::balance(account: VaultAccount, asset_definition: UsdtAsset, dataspace: 0) == 0",
            "ledger::asset::total_supply(account: UsdtAsset) == 0",
            "context::caller() == HubOwner", "result > 0 & result > 0", "result > 0 | result > 0",
            "result > 0 ignored", "result >= old()", "result == TotalN3x * 0", "result > 1",
        ]:
            with self.subTest(body=body):
                altered = self.source.replace("ensures(result > 0)", f"ensures({body})", 1)
                with self.assertRaises(ValueError):
                    public.translate(altered)

    def test_generated_view_and_clause_drift(self):
        for old, new in [
            ("balance : Asset → Fin n → Int", "balance : Asset → Fin n → Nat"),
            ("s.balance s.token s.vault", "s.balance t.token t.vault"),
            ("∀ (who : Fin n) (coin : Asset)", "∃ (who : Fin n) (coin : Asset)"),
            ("s.supply coin -", "s.supply coin +"),
            ("t.redeemFees = s.redeemFees", "t.redeemFees = t.redeemFees"),
            ("owner : (actor = t.owner)", "owner : (recipient = t.owner)"),
        ]:
            with self.subTest(change=old):
                self.assertIn(old, self.model)
                with self.assertRaisesRegex(ValueError, "N3xClauses"):
                    public.check(self.source, self.model.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
