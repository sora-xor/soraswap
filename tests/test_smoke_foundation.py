"""Build the public foundation report offline from its actual defaults and jq expression."""

import json
from decimal import Decimal
import os
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
SOURCE = (ROOT / "scripts/smoke_public_mutating.sh").read_text()


def section(start, end):
    offset = SOURCE.index(start)
    return SOURCE[offset:SOURCE.index(end, offset)]


# Only evaluate the runner's initializers, scope branches and in-memory report.
# No deployment records, network reads, signing functions or report writes.
DEFAULTS = (
    section("referral_expected_member_share=0", "soraswap_validate_automation_smoke")
    + section('perps_lifecycle_pause_tx_hash=""', 'report_json_tmp_dir=""')
    + section("launchpad_token_creation_json='null'", 'if [[ "$smoke_scope" != "foundation" ]]')
    + section('launchpad_expected_activation_value=', 'dlmm_expected="$(dlmm_smoke_forecast')
)
EXPECTATIONS = section('if [[ "$smoke_scope" == "foundation" ]]',
                       'if ! jq -e \\\n  --argjson expected_fee_pips')
REPORT = section("# Preserve application-level view failures", '\nrm -rf "$report_json_tmp_dir"')

# Supply results only for operations outside the skipped modules. Lifecycle
# snapshots are read-only and are still collected by the public runner.
FIXTURE = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
smoke_scope=foundation config=fixture public_env=fixture timestamp=fixture run_suffix=fixture
SORASWAP_AUTHORITY=signer pool_runtime_position_id=pool xor_id=xor usdt_id=usdt
soraswap_display_path() { print -r -- fixture }
torii_base_from_config() { print -r -- fixture }
contracts_snapshot_json_path=/dev/null deploy_snapshot_json_path=/dev/null
console_smoke_json_path=/dev/null readonly_report_path=/dev/null
chain_fingerprint_json=null nested_call_probe_json=null snapshot_check_json=null
SMOKE_REQUIRED_BALANCES_JSON='[]' SMOKE_BALANCE_DEFICIENCIES_JSON='[]'
before_n3x=0 after_mint_n3x=1 after_burn_n3x=0
n3x_roundtrip_json='{"payouts":["1","0","0"]}'
vault_redemption_json='{"claim_slot":"19"}'
expected_swap_out=42 expected_active_bin=1 expected_active_liquidity=2
expected_active_share_supply=2 expected_pool_reserve_base=1 expected_pool_reserve_quote=1
n3x_expected_mint_fee=0 n3x_expected_redeem_fees=0 rwa_release_enabled_json=false
trigger_registration_evidence_json='{}' conditional_escrow_completion_json=null
epoch_auction_native_close_evidence_json=null conditional_escrow_state_result=null decoded_state_ints='{}'
intent_replay_rejection='' vault_share_asset_rejection='' vault_share_mint_rejection=''
operator_unbonded_rejection='' margin_unhealthy_withdraw_rejection='' dlmm_disabled_hook_rejection=''
for name in n3x_config mint burn dlmm_route_liquidity_topup dlmm_swap dlmm_collect_position_fees \
  dlmm_remove_position intent_open intent_fill vault_deposit vault_request_redeem vault_claim_redeem \
  operator_register operator_bond operator_heartbeat operator_accrue_fees operator_claim_fees \
  margin_register_market margin_deposit_collateral margin_approve_exposure margin_lock_exposure \
  margin_liquidate_account dlmm_disable_hook dlmm_configure_hook dlmm_place_limit_order dlmm_schedule_twamm \
  dlmm_record_execution conditional_escrow_open conditional_escrow_execute; do
  typeset "${name}_tx_hash=fixture"
done
for name in n3x_quote redeem_quote router_bin_quote n3x_assert n3x_mirror router_assert \
  router_contract_binding router_execution router_mirror pool_mirror intent_state vault_state \
  vault_state_before vault_pending_assets operator_state dlmm_hook_quote \
  dlmm_range_governor twamm_trigger_state options_factory_lifecycle \
  cover_lifecycle launchpad_lifecycle vault_lifecycle perps_lifecycle; do
  typeset "${name}_view_json="'{"ok":true,"normalized_result":[1]}'
done
n3x_quote_view_json='{"ok":true,"result":"1.0000000000000000000000000001","normalized_result":1}'
redeem_quote_view_json='{"ok":true,"result":"1","normalized_result":1}'
n3x_assert_view_json='{"ok":true,"result":"0","normalized_result":0}'
n3x_mirror_view_json='{"ok":true,"result":["1","0","0","0","0","0","0","0","0","3334","3333","3333"]}'
vault_state_before_view_json='{"ok":true,"result":["1","1","1","0","0"]}'
vault_state_view_json='{"ok":true,"result":["1","1","1","15.0000000000000000000000000001","15.0000000000000000000000000001"]}'
vault_pending_assets_view_json='{"ok":true,"result":"0"}'
epoch_auction_state_view_json='{"ok":true,"result":["1","2","20","32","900000","1100000","10000","2","1000000","0.25","32"],
  "normalized_result":[1,2,20,32,900000,1100000,10000,2,1000000,0.25,32]}'
margin_proof_json='{"market":[1,8000,1000],"approval":2000,"locked":[1,100,2000,625,0]}'
margin_account_health_view_json='{"ok":true,"normalized_result":[1,0,0,10000,1]}'
# Indicative quotes exist before the scope branch, but there is no settlement.
options_shout_settled_payout=12 options_outperformance_settled_payout=5 automation_cron_interval_slots=4
'''


class FoundationSmokeTests(unittest.TestCase):
    def test_readonly_quote_uses_the_configured_deposit(self):
        source = (ROOT / "scripts/smoke_public.sh").read_text()
        script = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
config=fixture n3x_hub_contract=hub
submit_contract_view() { [[ "$3" == quote_mint ]] && print -r -- "$5" }
''' + source[source.index('public_env="'):source.index('config="$(client_config_or_default')] + (
            source[source.index('n3x_quote_view_json='):source.index('router_quote_view_json=')]
        ) + 'print -r -- "$n3x_quote_view_json"'
        result = subprocess.run(["zsh", "-f", "-c", script], cwd=ROOT, text=True, capture_output=True,
                                env={"PATH": os.environ["PATH"], "SORASWAP_N3X_SMOKE_USDT_IN": "333400",
                                     "SORASWAP_N3X_SMOKE_USDC_IN": "333300", "SORASWAP_N3X_SMOKE_KUSD_IN": "333300"})
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout), {"usdt_in": "333400", "usdc_in": "333300", "kusd_in": "333300"})

    def test_public_inputs_are_scoped_before_client_setup(self):
        # Execute all input defaults and validation, stopping at the first
        # client lookup. The fixture cannot submit a transaction.
        preflight = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
require_public_mutation_consent() { : }
SORASWAP_PUBLIC_RUN_SUFFIX=fixture
''' + section('public_env="${SORASWAP_PUBLIC_ENV', 'config="$(client_config_or_default')
        for scope, rwa, settings, error in [
            ("full", "0", {}, None),
            ("foundation", "0", {"SORASWAP_N3X_SMOKE_USDT_IN": "0", "SORASWAP_N3X_SMOKE_USDC_IN": "0"}, None),
            ("foundation", "0", {"SORASWAP_N3X_SMOKE_USDT_IN": "0", "SORASWAP_N3X_SMOKE_USDC_IN": "0",
                                  "SORASWAP_N3X_SMOKE_KUSD_IN": "0"}, "at least one n3x deposit"),
            ("foundation", "0", {"SORASWAP_N3X_SMOKE_USDT_IN": "1e2"}, "SORASWAP_N3X_SMOKE_USDT_IN"),
            ("full", "0", {"SORASWAP_N3X_TARGET_USDC_BPS": "3334"}, "sum to 10000"),
            ("full", "0", {"SORASWAP_N3X_REDEEM_FEE_BPS": "10000"}, "between 0 and 9999"),
            ("foundation", "0", {"SORASWAP_PERPS_SMOKE_LIQUIDATION_SCAN_LIMIT": "0",
                                  "SORASWAP_FARM_SMOKE_CLAIM_SLOT": "0",
                                  "SORASWAP_OPTIONS_SHOUT_SMOKE_NOTIONAL": "1",
                                  "SORASWAP_RWA_SMOKE_REPORT_NAV": "0"}, None),
            ("full", "0", {"SORASWAP_PERPS_SMOKE_LIQUIDATION_SCAN_LIMIT": "0"}, "positive integer"),
            ("full", "0", {"SORASWAP_FARM_SMOKE_CLAIM_SLOT": "0"}, "SORASWAP_FARM_SMOKE_CLAIM_SLOT"),
            ("full", "0", {"SORASWAP_OPTIONS_SHOUT_SMOKE_NOTIONAL": "1"}, "integral premium"),
            ("foundation", "1", {"SORASWAP_RWA_SMOKE_REPORT_NAV": "0"}, "SORASWAP_RWA_SMOKE_REPORT_NAV"),
            ("foundation", "0", {"SORASWAP_INTENT_SMOKE_MIN_OUT": "-1"}, "SORASWAP_INTENT_SMOKE_MIN_OUT"),
        ]:
            with self.subTest(scope=scope, rwa=rwa, settings=settings):
                env = {"PATH": os.environ["PATH"], "SORASWAP_SMOKE_SCOPE": scope,
                       "SORASWAP_ENABLE_RWA_RELEASE": rwa, "PYTHONDONTWRITEBYTECODE": "1", **settings}
                run = subprocess.run(["zsh", "-f", "-c", preflight], cwd=ROOT, env=env, text=True, capture_output=True)
                self.assertEqual(run.returncode == 0, error is None, run.stderr)
                if error:
                    self.assertIn(error, run.stderr)

    def test_only_provision_signers_and_permissions_used_by_selected_mutations(self):
        setup = r'''
set -euo pipefail
config=fixture public_env=fixture SORASWAP_AUTHORITY=signer chain_fingerprint_json=null
SORASWAP_BASE_ASSET_ALIAS=xor SORASWAP_XOR_ASSET_DEFINITION_ID=xor
smoke_scope="$1" rwa_release_enabled="$2"
ensure_public_signer_ready() { : }
soraswap_ensure_oracle_account_ready() { print oracle }
ensure_nested_call_runtime_supported() { print null }
ensure_deployment_records_current() { : }
public_current_deploy_snapshot_check_json() { print '{"status":"completed"}' }
deployed_contract_id_for_env() { print "$2" }
contract_subject_account_for_literal() { print "$2" }
treasury_account_for_mode() { print treasury }
asset_definition_id_for_alias() { print "$2" }
ensure_contract_permission() { print "role $3 $4" }
ensure_contract_transfer_permission() { print "transfer $2 $4" }
'''
        script = setup + section('ensure_public_signer_ready "$config"', 'n3x_subject="$(contract_subject_account_for_literal')
        for scope in ("foundation", "full"):
            for rwa in ("0", "1"):
                with self.subTest(scope=scope, rwa=rwa):
                    result = subprocess.run(["zsh", "-f", "-c", script, "fixture", scope, rwa], cwd=ROOT,
                                            env={"PATH": os.environ["PATH"]}, text=True, capture_output=True)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    events = result.stdout.splitlines()
                    self.assertEqual(events.count("oracle"), int(scope == "full"))
                    for contract in ("launchpad.", "referral.", "farms.", "perps.", "options.", "cover.", "automation."):
                        self.assertEqual(any(contract in event for event in events), scope == "full", contract)
                    for prefix in ("role", "transfer"):
                        self.assertEqual(any(e.startswith(prefix + " rwa.market ") for e in events), rwa == "1")
                        self.assertTrue(any(e.startswith(prefix + " margin.portfolio_margin ") for e in events))
                        self.assertEqual(any(e.startswith(prefix + " perps.perps_engine ") for e in events),
                                         scope == "full")

    def test_foundation_builds_report_without_live_derivatives_or_job_state(self):
        script = FIXTURE + DEFAULTS + EXPECTATIONS + REPORT + '\nprint -r -- "$report_json"'
        result = subprocess.run(["zsh", "-f", "-c", script], cwd=ROOT,
                                env={"PATH": os.environ["PATH"], "automation_schedule_json": '{"next_slot":123}'},
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout, parse_float=Decimal)
        self.assertEqual(report["status"], "completed")
        self.assertEqual(report["smoke_scope"], "foundation")
        self.assertEqual(report["view_results"]["n3x_roundtrip"]["payouts"], ["1", "0", "0"])
        self.assertEqual(report["view_results"]["vault_redemption"]["claim_slot"], "19")
        self.assertEqual(report["view_results"]["n3x_quote_mint"], Decimal("1.0000000000000000000000000001"))
        self.assertEqual(report["view_results"]["vault_state"][3], Decimal("15.0000000000000000000000000001"))
        self.assertEqual(report["expectations"]["expected_swap_out"], 42)
        self.assertEqual(report["tx_hashes"]["dlmm_router_route_swap"], "fixture")
        self.assertEqual(report["tx_hashes"]["margin_approve_exposure"], "fixture")
        self.assertEqual(report["view_results"]["margin_market_state"], [1, 8000, 1000])
        self.assertEqual(report["view_results"]["margin_exposure_approval"], 2000)
        self.assertEqual(report["view_results"]["margin_locked_health"], [1, 100, 2000, 625, 0])
        self.assertEqual(report["view_results"]["margin_account_health"], [1, 0, 0, 10000, 1])
        self.assertIsNone(report["view_results"]["rwa_redemption_state"])
        self.assertIsNone(report["view_results"]["rwa_redemption_terms"])
        self.assertIsNone(report["view_results"]["automation_mirror_job"])
        self.assertIsNone(report["expectations"]["expected_perps_collateral_pool"])
        self.assertIsNone(report["expectations"]["expected_cover_reserve"])
        self.assertIsNone(report["view_results"]["cover_reserve_before"])
        self.assertIsNone(report["view_results"]["cover_schedule"])
        self.assertEqual(report["view_results"]["epoch_auction_state"][9], 0.25)
        self.assertEqual(report["view_results"]["perps_lifecycle"], [1])

        skipped = ("launchpad_", "referral_", "farm_", "farms_", "perps_", "options_", "cover_", "automation_")
        for key, value in report["expectations"].items():
            if key.removeprefix("expected_").startswith(skipped) and key not in (
                    "expected_perps_collateral_pool", "expected_cover_reserve"):
                self.assertEqual(value, 0, key)
        for group in ("tx_hashes", "view_results"):
            for key, value in report[group].items():
                if key.startswith(skipped) and not (group == "view_results" and key.endswith("_lifecycle")):
                    self.assertIsNone(value, key)


if __name__ == "__main__":
    unittest.main()
