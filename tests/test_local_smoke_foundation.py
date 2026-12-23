"""Build the local foundation report offline with the runner's actual scope filters."""

import json
import os
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
SOURCE = (ROOT / "scripts/smoke_local.sh").read_text()


def section(start, end):
    offset = SOURCE.index(start)
    return SOURCE[offset:SOURCE.index(end, offset)]


# Only load initializers, view checks and the in-memory report builder. The
# transaction sections, live client setup and evidence writes are excluded.
DEFAULTS = (
    section('smoke_scope="${SORASWAP_SMOKE_SCOPE', 'local_smoke_pause_periodic_triggers=')
    + section('automation_cron_interval_slots="', 'intent_smoke_id=')
    + section('pool_fee_pips="', 'router_bin_quote_in=')
    + section('assert_view_result_equals() {', 'assert_view_result_matches_any() {')
    + section('referral_expected_member_share=0', 'soraswap_validate_automation_smoke')
    + section('intent_open_tx_hash=""', 'if [[ "$smoke_scope" != "foundation" ]]')
    + section("launchpad_token_creation_json='null'", 'if [[ "$smoke_scope" != "foundation" ]]')
)
CHECKS = section('epoch_auction_native_close_evidence_json="$(soraswap_prove_epoch_auction_native_close',
                 '\nrestore_local_smoke_periodic_triggers\n')
REPORT = section('report_json="$(jq -n', 'soraswap_write_json_report_pair')
SETUP = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD" SORASWAP_DEPLOY_SCOPE=foundation
source scripts/common.sh
'''
FIXTURE = r'''
config=fixture timestamp=fixture SORASWAP_AUTHORITY=signer xor_id=xor usdt_id=usdt
chain_fingerprint_json='{"chain":"fixture"}'
n3x_hub_contract=hub dlmm_router_contract=router dlmm_pool_contract=pool batch_epoch_auction_contract=auction
soraswap_display_path() { print fixture }
verify_n3x_smoke_state() { : }
dlmm_smoke_forecast() { [[ "$*" == '0 0 0' ]] && print '1 42 500 500 1000 1000' }
soraswap_prove_epoch_auction_native_close() { print '{"ok":true,"end_slot":32}' }
view() {
  jq -cn --argjson state "$1" '{ok:true, normalized_result:$state,
    result:($state | if type == "array" then map(tostring) else tostring end)}'
}
submit_contract_view() {
  case "$2.$3" in
    hub.assert_initialized|router.assert_router_config|router.contract_binding|router.execution_binding) view 1 ;;
    hub.mirror_state) view '[1,10,10,10,30,0,0,0,0,3334,3333,3333]' ;;
    router.mirror_state) view '[1,3000,0]' ;;
    pool.mirror_state) view '[1,1,3000,1,500,500,1000,1000,10000,0,0,8,0]' ;;
    pool.range_governor_state) view '[1,4,1,0,2]' ;;
    auction.epoch_state) view '[1,2,20,32,900000,1100000,10000,2,1000000,0.25,32]' ;;
    *) print -ru2 -- "unexpected foundation view $2.$3"; return 1 ;;
  esac
}
before_n3x=0 after_mint_n3x=30 after_burn_n3x=0
n3x_roundtrip_json='{"payouts":["10","10","10"]}'
n3x_expected_mint_fee=0 n3x_expected_redeem_fees=0
n3x_config_tx_hash="" mint_tx_hash=mint burn_tx_hash=burn
dlmm_swap_tx_hash=swap dlmm_collect_position_fees_tx_hash=fees dlmm_remove_position_tx_hash=remove
n3x_quote_view_json="$(view 30)" redeem_quote_view_json="$(view 30)" router_bin_quote_view_json="$(view 10)"
conditional_escrow_open_tx_hash=open conditional_escrow_execute_tx_hash=execute
conditional_escrow_completion_json='{"status":"success"}'
conditional_escrow_state_view_json="$(view '[1,5,150,7,2,51]')"
trigger_registration_evidence_json='{"missing_expected_trigger_ids":[]}'
'''


class LocalFoundationSmokeTests(unittest.TestCase):
    def test_foundation_does_not_require_full_deployment_assets_or_trade_settings(self):
        checks = (
            section('xor_id="$(asset_definition_id_for_alias', '# Exact source buckets')
            + section('smoke_run_id="', 'assert_view_result_equals() {')
            + section('reward_asset_scale="$(soraswap_asset_scale_for_definition', 'source "$SORASWAP_ROOT/scripts/smoke_n3x.sh"')
        )
        script = SETUP + r'''
config=fixture smoke_scope=foundation SORASWAP_AUTHORITY=signer
treasury_account_for_mode() { return 41 }
asset_definition_id_for_alias() { [[ "$2" != vn3x* ]] && print "$2" }
soraswap_asset_scale_for_definition() { print 6 }
SORASWAP_LAUNCHPAD_CLAIM_DELAY_SLOTS=0 SORASWAP_AUTOMATION_SMOKE_RESUME_SLOT=invalid
SORASWAP_OPTIONS_SHOUT_SMOKE_NOTIONAL=1 SORASWAP_FARM_SMOKE_CLAIM_SLOT=0
SORASWAP_VAULT_SMOKE_DEPOSIT_AMOUNT=0 SORASWAP_INTENT_SMOKE_AMOUNT_IN=0
SORASWAP_DLMM_HOOK_SMOKE_PHASE=9 SORASWAP_OPERATOR_SMOKE_BOND_AMOUNT=0
''' + checks
        env = {"PATH": os.environ["PATH"], "PYTHONDONTWRITEBYTECODE": "1"}
        result = subprocess.run(["zsh", "-f", "-c", script], cwd=ROOT, env=env, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        # Escrow still runs and must keep its own validation.
        result = subprocess.run(["zsh", "-f", "-c", "SORASWAP_CONDITIONAL_ESCROW_SMOKE_AMOUNT=0\n" + script],
                                cwd=ROOT, env=env, text=True, capture_output=True)
        self.assertNotEqual(result.returncode, 0, result.stderr)
        self.assertIn("escrow", result.stderr)

    def test_only_foundation_operations_populate_the_report(self):
        # Ignore inherited values when the corresponding operations skip.
        env = {"PATH": os.environ["PATH"], "PYTHONDONTWRITEBYTECODE": "1",
               "automation_schedule_json": '{"next_slot":123}', "twamm_start_slot": "123",
               "options_shout_settled_payout": "12", "options_outperformance_settled_payout": "5"}
        script = SETUP + DEFAULTS + FIXTURE + CHECKS + "\n" + REPORT + '\nprint -r -- "$report_json"'
        result = subprocess.run(["zsh", "-f", "-c", script], cwd=ROOT, env=env,
                                text=True, capture_output=True, timeout=45)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["status"], "completed")
        self.assertEqual(report["environment"], "local")
        self.assertEqual(report["smoke_scope"], "foundation")
        self.assertEqual(report["balances"], {"n3x_before": 0, "n3x_after_mint": 30, "n3x_after_burn": 0})
        self.assertEqual(report["view_results"]["n3x_roundtrip"]["payouts"], ["10"] * 3)
        self.assertIsNone(report["view_results"]["vault_redemption"])
        self.assertEqual({k: v for k, v in report["tx_hashes"].items() if v is not None}, {
            "n3x_deposit_and_mint": "mint", "n3x_burn_and_redeem": "burn",
            "dlmm_router_route_swap": "swap", "dlmm_pool_collect_position_fees": "fees",
            "dlmm_pool_remove_position_liquidity": "remove", "conditional_escrow_open": "open",
            "conditional_escrow_execute_trigger": "execute",
        })
        views = report["view_results"]
        self.assertEqual(views["epoch_auction_state"][9], 0.25)
        self.assertEqual(views["conditional_escrow_state"], [1, 5, 150, 7, 2, 51])
        self.assertTrue(report["trigger_evidence"]["epoch_auction_native_close"]["ok"])
        self.assertEqual(report["decoded_state_ints"]["soraswap_dlmm_pool_reserve_base"], 500)
        self.assertTrue(all(key.startswith(("soraswap_dlmm_", "soraswap_n3x_"))
                            for key in report["decoded_state_ints"]))
        self.assertFalse(any(report["rejection_evidence"].values()))
        for key, value in views.items():
            if not key.startswith(("n3x_", "dlmm_router_", "dlmm_pool_", "dlmm_range_governor",
                                   "conditional_escrow_", "epoch_auction_")):
                with self.subTest(view=key):
                    self.assertIsNone(value)
        expectations = report["expectations"]
        self.assertEqual(expectations["expected_swap_out"], 42)
        for key, value in expectations.items():
            if key.startswith(("expected_n3x_", "expected_swap_", "expected_active_", "expected_pool_")):
                continue
            with self.subTest(expectation=key):
                if key in {"expected_perps_collateral_pool", "expected_options_factory_treasury",
                           "expected_cover_reserve", "expected_intent_state", "expected_vault_state",
                           "expected_operator_state", "expected_margin_account_health", "expected_rwa_market_state",
                           "twamm_start_slot", "expected_dlmm_hook_quote"}:
                    self.assertIsNone(value)
                else:
                    self.assertEqual(value, 0)


if __name__ == "__main__":
    unittest.main()
