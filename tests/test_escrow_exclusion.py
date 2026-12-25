# SPDX-License-Identifier: Apache-2.0
"""In-memory controls for the ordinary numeric SCCP escrow exclusion pins."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_escrow_exclusion as exclusion


class EscrowExclusion(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = subprocess.check_output(
            ["zsh", "-c", 'source scripts/common.sh; print -r -- "$SORASWAP_IROHA_ROOT"'],
            cwd=ROOT, text=True)
        cls.original = exclusion.sources(Path(root.strip()))
        exclusion.check(cls.original)

    def test_changes_outside_fragments(self):
        exclusion.check({key: text + "\n// unrelated\n" for key, text in self.original.items()})

    def test_missing_or_duplicate_definition(self):
        escrow = self.original["escrow"]
        for changed in (escrow.replace("pub fn is_escrow(", "pub fn renamed("), escrow + "\n" + escrow):
            with self.assertRaises(ValueError):
                exclusion.check({**self.original, "escrow": changed})

    def test_source_changes(self):
        for group, key, before, after in [
            ("registry", "store", "routes => sccp_routes:", "routes => other:"),
            ("registry", "store", "world.$field().iter()", "world.$field().iter().skip(1)"),
            ("registry", "store", "world.$field().is_empty()", "true"),
            ("registry", "escrow", "!store::routes::is_empty(world)", "false"),
            ("registry", "escrow", "route.escrow == *account", "route.enabled && route.escrow == *account"),
            ("registry", "asset", "escrow::is_escrow(state_transaction.world(), account)", "escrow::other(account)"),
            ("registry", "asset", "if is_sccp_escrow_account(state_transaction, source_id.account())", "if false"),
            ("registry", "asset", "if is_sccp_escrow_account(state_transaction, destination_id.account())",
             "if false"),
            ("host", "host", "Transfer::asset_quantity(asset_id, amount, to)",
             "Transfer::asset_quantity(asset_id, amount, from)"),
            ("host", "host", "Ok(self.queue_instruction(instr)?)", "Ok(0)"),
            ("host", "host", "Mint::asset_quantity(amount, asset_id)", "Mint::asset_quantity(amount, other)"),
            ("host", "host", "Burn::asset_quantity(amount, asset_id)", "Burn::asset_quantity(amount, other)"),
            ("scope", "id", "Self::new(definition, account)", "Self::new(definition, other)"),
            ("scope", "state", "id.account().clone()", "other.clone()"),
            ("scope", "asset", "resolve_asset_id_for_scope_hint(destination_id, destination_dataspace)",
             "resolve_asset_id_for_scope_hint(source_id, destination_dataspace)"),
            ("transfer", "asset", 'transaction_user(authority, "asset transfer")', "other(authority)"),
            ("transfer", "asset", "source_policy: NumericAssetTransferSourcePolicy::User,",
             "source_policy: NumericAssetTransferSourcePolicy::SccpEscrowLock,"),
            ("transfer", "asset", "source_policy: authorization.source_policy,", "source_policy: other,"),
            ("transfer", "asset", "let plan = PreparedNumericTransferPlan::prepare(", "let plan = other("),
            ("transfer", "asset",
             "let (source_id, destination_id) = ensure_numeric_asset_transfer_policies_with_scope(",
             "let (source_id, destination_id) = other("),
            ("transfer", "asset", "\n        ensure_resolved_numeric_asset_transfer_policies(",
             "\n        other("),
            ("transfer", "asset", "let persisted = !store.controls.is_empty();", "let persisted = false;"),
            ("transfer", "asset", "(PreparedTransferControl::Required(before), update)", "(other, update)"),
            ("controls", "asset", "if store.controls.is_empty() {", "if false {"),
            ("controls", "asset", "if record.blacklisted {", "if false {"),
            ("controls", "asset", "if spent_after > cap_amount {", "if false {"),
            ("controls", "control", ".find(|entry| &entry.asset_definition_id == asset_definition_id)", ".next()"),
            ("policy", "asset", "Self::StakingSlash\n                    | Self::ModerationChallengeRefund",
             "Self::User | Self::ModerationChallengeRefund"),
            ("policy", "asset", "if source_policy.uses_protocol_custody_precheck() {", "if true {"),
            ("policy", "asset", "NumericAssetTransferSourcePolicy::NativeAmxSettlement => {}",
             "NumericAssetTransferSourcePolicy::NativeAmxSettlement => return Ok(()),"),
            ("policy", "asset", "if source_policy != NumericAssetTransferSourcePolicy::SccpEscrowRelease {",
             "if false {"),
            ("policy", "asset", "if source_policy != NumericAssetTransferSourcePolicy::SccpEscrowLock {",
             "if false {"),
            ("policy", "asset", "ensure_not_sccp_escrow_source(state_transaction, source_id)?;", ""),
            ("policy", "asset", "ensure_not_sccp_escrow_destination(state_transaction, destination_id)?;", ""),
            ("supply", "asset", "ensure_not_sccp_escrow_destination(state_transaction, &resolved_asset_id)?;", ""),
            ("supply", "asset", "ensure_not_sccp_escrow_source(state_transaction, &resolved_asset_id)?;", ""),
            ("model", "Routing", "return (src,dst)", "return (src,src)"),
            ("model", "NumericGuards", "sccpRoutes : List AccountId", "sccpRoutes : List Nat"),
            ("model", "NumericTransfer", "AssetKey.mk to src.definition", "AssetKey.mk a src.definition"),
            ("model", "NumericPrepare", "checkMovement w src dst q", "checkMovement w src src q"),
            ("model", "NumericPrepare", "check (!c.sccpRoutes.contains s.account)", "pure ()"),
            ("model", "NumericPrepare", "check (!c.sccpRoutes.contains t.account)", "pure ()"),
            ("model", "NumericMint", "check (!w.fam.custody.sccpRoutes.contains s.account)", "pure ()"),
            ("model", "NumericBurn", "check (!w.fam.custody.sccpRoutes.contains s.account)", "pure ()"),
            ("route asset", "route", "SccpNetworkV1::TonTestnetKusd => Some(sccp_taira_kusd_asset_definition_id())",
             "SccpNetworkV1::TonTestnetKusd => Some(sccp_taira_xor_asset_definition_id())"),
            ("route asset", "route", "SccpNetworkV1::TonTestnet => Some(sccp_taira_xor_asset_definition_id())",
             "SccpNetworkV1::TonTestnet => Some(sccp_taira_kusd_asset_definition_id())"),
            ("route asset", "route", '"6TEAJqbb8oEPmLncoNiMRbLEK6tw"', '"4wunkFvKZdcBcHKFCQ9QHfAMy3p4"'),
            ("route asset", "route", "parse_address_literal(SCCP_TAIRA_XOR_ASSET_DEFINITION_ID_V1)",
             "parse_address_literal(SCCP_TAIRA_KUSD_ASSET_DEFINITION_ID_V1)"),
            ("route asset", "escrow", "sccp_route_asset_definition_id(network).ok_or_else", "other(network).ok_or_else"),
            ("route asset", "escrow", "AssetId::of(route_asset(network)?, route.escrow.clone())",
             "AssetId::of(other, route.escrow.clone())"),
            ("route asset", "escrow", "AssetId::of(escrow.definition().clone(), to.clone())",
             "AssetId::of(other, to.clone())"),
            ("route asset", "escrow", "AssetId::of(escrow.definition().clone(), from.clone())",
             "AssetId::of(other, from.clone())"),
            ("route asset", "SccpState", "asset : (network : Nat) → AssetDefId", "asset : AssetDefId"),
            ("route asset", "SccpState", "⟨t.escrow, e.asset n, .global⟩", "⟨t.escrow, e.asset 0, .global⟩"),
            ("route asset", "SccpSettle", "⟨c.1, e.asset n, .global⟩", "⟨c.1, e.asset 0, .global⟩"),
            ("route asset", "SccpSettleSpec", "⟨c.1, e.asset n, .global⟩", "⟨c.1, e.asset 0, .global⟩"),
        ]:
            with self.subTest(source=key, change=before):
                changed = self.original[key].replace(before, after)
                self.assertTrue(changed != self.original[key], "mutation did not change its source")
                with self.assertRaisesRegex(ValueError, f"changes in {group}$"):
                    exclusion.check({**self.original, key: changed})
