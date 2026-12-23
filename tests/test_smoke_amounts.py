import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "smoke_amounts.py"


class SmokeAmountTests(unittest.TestCase):
    def test_options_smoke_floors_once_at_settlement_scale_and_caps_payouts(self):
        def quote(scale, multiplier, marks, returns):
            return subprocess.check_output([
                sys.executable, SCRIPT, "options", "--scale", str(scale), "--multiplier-bps", str(multiplier),
                "--premium-bps", "450", "600", "--bump-bps", "0", "0",
                "--shout", "200", "10200", *map(str, marks), "--outperformance", "50", *map(str, returns),
            ], text=True).split()[:4]

        self.assertEqual(quote(0, 10000, (10801, 10600), (1203, 200)), ["200", "50", "12", "5"])
        self.assertEqual(quote(2, 10000, (10801, 10600), (1203, 200)), ["200", "50", "12.02", "5.01"])
        # 50 * 1003 / 10000 * 1.5 = 7.5225. Rounding the first leg would give 7.51.
        self.assertEqual(quote(2, 15000, (10600, 10801), (1203, 200)), ["300", "75", "12.02", "7.52"])
        self.assertEqual(quote(2, 10003, (30000, 10600), (14000, 200)), ["200.06", "50.01", "200.06", "50.01"])
        self.assertEqual(quote(2, 10000, (10100, 9900), (100, 200)), ["200", "50", "0", "0"])

    def test_options_smoke_accounts_for_fractional_writer_refunds_and_existing_treasury(self):
        script = r'''set -euo pipefail
SORASWAP_ROOT="$PWD"
source scripts/common.sh
smoke_scope=foundation usdt_scale=2 options_collateral_multiplier_bps=10000
options_shout_notional=200 options_shout_strike_bps=10200 options_shout_base_premium_bps=450
options_shout_record_mark_bps=10801 options_shout_exercise_mark_bps=10600
options_outperformance_notional=50 options_outperformance_base_premium_bps=600
options_outperformance_final_mark_bps=1203 options_outperformance_final_quote_mark_bps=200
soraswap_quote_smoke_options
baseline='["9007199254740993.29","0","0.29","12","17.03"]'
soraswap_options_expected_treasury "$baseline"
soraswap_options_expected_treasury "$baseline" --writer-balances 196.98 0 47.99 0
'''
        output = subprocess.check_output(["zsh", "-c", script], cwd=SCRIPT.parents[1], text=True)
        self.assertEqual(list(map(json.loads, output.splitlines())), [
            ["9007199254741238.26", "0", "0.29", "24", "34.06"],
            ["9007199254740993.29", "0", "0.29", "24", "34.06"],
        ])

    def test_options_smoke_prices_the_active_guard_for_each_series_and_detects_drift(self):
        script = r'''set -euo pipefail
SORASWAP_ROOT="$PWD"
source scripts/common.sh
smoke_scope=full config=fixture options_factory_contract=factory usdt_scale=2
options_factory_bump_activate_bps=8000 options_factory_bump_deactivate_bps=6000
options_factory_pause_threshold_bps=9500 options_factory_bump_percent_bps=1500
options_collateral_multiplier_bps=10000 options_shout_base_premium_bps=450 options_outperformance_base_premium_bps=600
options_shout_notional=200 options_shout_strike_bps=10200 options_shout_record_mark_bps=10800 options_shout_exercise_mark_bps=10600
options_outperformance_notional=50 options_outperformance_final_mark_bps=1200 options_outperformance_final_quote_mark_bps=200
submit_contract_view() {
  [[ "$1 $2 $3" == 'fixture factory series_guard' ]] || return 1
  jq -cn --argjson payload "$5" --arg active "$active" \
    '{ok:true,result:["8000","6000","9500","1500",(if $payload.series_id == $active then "1" else "0" end)]}'
}
for active in 1 2; do
  soraswap_quote_smoke_options
  print "$options_shout_premium_paid $options_outperformance_premium_paid"
done
options_factory_bump_deactivate_bps=5000
if soraswap_quote_smoke_options; then exit 1; fi
'''
        result = subprocess.run(["zsh", "-c", script], cwd=SCRIPT.parents[1], text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), ["10.35 3", "9 3.45"])
        self.assertIn("utilisation guard does not match", result.stderr)

    def test_options_smoke_checks_canonical_payout_before_numeric_reporting(self):
        script = r'''set -eu
SORASWAP_ROOT="$PWD"
source scripts/common.sh
treasury='{"ok":true,"result":["9007199254740993.29","0","0","12","17"],"normalized_result":[9007199254740994,0,0,12,17]}'
soraswap_assert_options_result treasury "$treasury" '["9007199254740993.29","0","0","12","17"]'
[[ "$(soraswap_numeric_tuple_json "$treasury")" == "[9007199254740993.29,0,0,12,17]" ]]
response='{"ok":true,"result":["1","1","1","200","9","0","2","12.02","1"],"normalized_result":[1,1,1,200,9,0,2,12.02,1]}'
soraswap_assert_options_result shout "$response" '["1","1","1","200","9","0","2","12.02","1"]'
if soraswap_assert_options_result shout "$response" '["1","1","1","200","9","0","2","12.0200000000000000000000000001","1"]'; then
  exit 1
fi
'''
        result = subprocess.run(["zsh", "-c", script], cwd=SCRIPT.parents[1], text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("options factory shout mismatch", result.stderr)

    def test_perps_smoke_retains_the_opening_price_after_each_mark_change(self):
        # At a 9999 entry, the 8420 stress mark leaves 42 of equity (< 43
        # maintenance). The opening price survives both recovery and liquidation.
        script = r'''set -eu
SORASWAP_ROOT="$PWD"
source scripts/common.sh
entry=9999
quote="$(python3 scripts/smoke_amounts.py perps --trade 1000 "$entry" 10200 --margin 250 50 40 \
  --leverage 40000 50000 50000 --risk 500 500 80000 9000 --funding 100 11000 10000 \
  --liquidation 200 8420 10050 4 --pool 100 0 100)"
read -r funding close_payout close_pnl reward residual stress_pnl payouts balance <<<"$quote"
soraswap_perps_expected_position_state 2 "$entry" 10200 0 0 "$close_pnl"
soraswap_perps_expected_position_state 1 "$entry" 10050 1000 200 0
soraswap_perps_expected_position_state 4 "$entry" 8420 0 0 "$stress_pnl"
'''
        output = subprocess.check_output(["zsh", "-c", script], cwd=SCRIPT.parents[1], text=True)
        self.assertEqual(list(map(json.loads, output.splitlines())), [
            [1, 2, 1, 0, 0, 0, 20, 9999, 10200, 10200, 0],
            [1, 1, 1, 1000, 200, 0, 0, 9999, 10050, 10050, 0],
            [1, 4, 1, 0, 0, 0, -158, 9999, 8420, 8420, 0],
        ])

    def test_perps_smoke_validates_both_trades_and_preserves_reserved_funding(self):
        fixture = r'''set -euo pipefail
SORASWAP_ROOT="$PWD"
source scripts/common.sh
smoke_scope=full config=fixture perps_engine_contract=engine perps_engine_contract_subject=custody
farm_claim_slot=4 farm_unstake_slot=6
submit_contract_view() {
  [[ "$2" == engine && "$4" == "$SORASWAP_SMOKE_GAS_LIMIT" ]] || return 1
  case "$3" in
    liquidation_state) print '{"ok":true,"normalized_result":[0,0,0,0,0,0,0]}' ;;
    market_state) print '{"ok":true,"result":["1","1","0","80000","50000","500","500","100","4","120","0","0","6"],"normalized_result":[1,1,0,80000,50000,500,500,100,4,120,0,0,6]}' ;;
    collateral_pool_state) print '{"ok":true,"result":["custody","100","0","100"]}' ;;
    funding_balance_state) print '{"ok":true,"result":["95","5"]}' ;;
    *) return 1 ;;
  esac
}
'''
        for name in ("smoke_local.sh", "smoke_public_mutating.sh"):
            source = SCRIPT.with_name(name).read_text()
            defaults = "\n".join(line for line in source.splitlines()
                                 if line.startswith("perps_") and '="${SORASWAP_PERPS_' in line
                                 and not line.startswith("perps_position="))
            start = source.index("  soraswap_perps_smoke_amounts\n")
            end = source.index("\n", start) + 1
            prepare = source.index("soraswap_prepare_perps_smoke\n", end)
            verify = source.index("soraswap_check_perps_market\n", prepare)
            self.assertLess(verify, source.index('"$perps_engine_contract" open_position'))
            if name == "smoke_public_mutating.sh":
                self.assertLess(prepare, source.index('"$perps_engine_contract" update_market'))
            check = fixture + defaults + "\n" + source[start:end]
            env = {"PATH": os.environ["PATH"]}
            for setting, value, message in [
                ("SIZE", "1000.5", "canonical int"),
                ("COLLATERAL", "249", "initial margin for opening"),
                ("REMOVE_COLLATERAL", "101", "initial margin for after removal"),
                ("LIQUIDATION_COLLATERAL", "199", "initial margin for liquidation opening"),
                ("LIQUIDATION_STRESS_MARK_PRICE_BPS", "10000", "stress mark"),
                ("LIQUIDATION_STRESS_MARK_PRICE_BPS", "8000", "both the keeper and the owner"),
                ("LIQUIDATION_FEE_BPS", "0", "both the keeper and the owner"),
                ("LIQUIDATION_HEALTHY_MARK_PRICE_BPS", "8420", "recovery mark"),
                ("FUNDING_BPS", "1", "funding sync"),
            ]:
                with self.subTest(runner=name, setting=setting):
                    script = f"export SORASWAP_PERPS_SMOKE_{setting}={value}\n" + check
                    result = subprocess.run(["zsh", "-f", "-c", script], cwd=SCRIPT.parents[1],
                                            env=env, text=True, capture_output=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(message, result.stderr)

            # Only 5 of a 100-unit balance can pay the 20-unit profit.
            report = check + r'''soraswap_prepare_perps_smoke
soraswap_check_perps_market
print "$perps_expected_funding_sync $perps_expected_close_payout $perps_expected_realized_pnl"
print "$perps_liquidation_keeper_reward $perps_liquidation_owner_residual $perps_liquidation_realized_pnl"
print "$perps_collateral_pool_expected_json"
'''
            result = subprocess.check_output(["zsh", "-f", "-c", report], cwd=SCRIPT.parents[1], env=env, text=True)
            self.assertEqual(result.splitlines(), ["10 265 5", "10 32 -158", '["custody",253,0,253]'])
            for before, after, message in [
                ("[0,0,0,0,0,0,0]", "[1,0,0,0,0,0,0]", "live positions"),
                ('["95","5"]', '["96","5"]', "do not reconcile"),
                ('"50000","500"', '"50000","400"', "terms already in force"),
            ]:
                result = subprocess.run(["zsh", "-f", "-c", report.replace(before, after)],
                                        cwd=SCRIPT.parents[1], env=env, text=True, capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stderr)

    def test_margin_smoke_uses_weighted_exposure_at_the_liquidation_boundary(self):
        args = [sys.executable, SCRIPT, "margin", "--scale", "2", "--risk-weight", "8000",
                "--threshold", "1000", "--collateral", "100", "--withdraw", "1", "--exposure"]
        # 1250 at an 80% risk weight has health 1000 exactly. Even one
        # additional unit at scale 28 takes the account below the threshold.
        for exposure in ("1200", "1250"):
            result = subprocess.run(args + [exposure], text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("risk-weighted exposure", result.stderr)
        for exposure in ("1250.0000000000000000000000000001", "2000"):
            subprocess.run(args + [exposure], check=True, text=True, capture_output=True)

    def test_margin_smoke_requires_a_payable_withdrawal_within_collateral(self):
        args = [sys.executable, SCRIPT, "margin", "--scale", "2", "--risk-weight", "8000",
                "--threshold", "1000", "--exposure", "2000", "--collateral", "100", "--withdraw"]
        for value, message in [("101", "exceed collateral"), ("0.001", "collateral asset scale"),
                               ("1e-2", "canonical quantity"), ("0", "positive")]:
            result = subprocess.run(args + [value], text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(message, result.stderr)
        subprocess.run(args + ["0.01"], check=True, text=True, capture_output=True)

    def test_reward_splits_and_farm_claims_match_the_ledger_scale(self):
        referral = [sys.executable, SCRIPT, "split", "--amount", "1.01", "--bps", "7000", "--scale", "2"]
        self.assertEqual(subprocess.check_output(referral, text=True).split(), ["0.7", "0.31"])
        farm = [sys.executable, SCRIPT, "farm", "--budget", "5",
                "--total-stake", "4", "--stake", "3", "--unstake", "1", "--distributed", "1",
                "--rate", "1", "--index-remainder", "0",
                "--claim-elapsed", "2", "--unstake-elapsed", "1", "--reward-scale", "0"]
        self.assertEqual(subprocess.check_output(farm, text=True).split(), ["1", "2", "1.25", "3", "2", "2"])

    def test_referral_smoke_rejects_an_unpayable_split_before_funding(self):
        fixture = r'''set -euo pipefail
SORASWAP_ROOT="$PWD"
source scripts/common.sh
config=fixture xor_id=xor vault_account=treasury referral_registry_contract=registry smoke_scope="$5"
referral_direct_share_bps=5000 referral_parent_share_bps=5000
referral_accrual_amount="$1" referral_claim_threshold="$2" scale="$3" actual_threshold="$4"
soraswap_asset_scale_for_definition() { print -r -- "$scale" }
soraswap_prepare_launchpad_smoke() { : }
submit_contract_view() {
  [[ "$2" == registry && "$3" == registry_config ]] || return 1
  printf '{"ok":true,"result":["xor","treasury","%s","5000","5000"]}\n' "$actual_threshold"
}
'''
        for name in ("smoke_local.sh", "smoke_public_mutating.sh"):
            source = SCRIPT.with_name(name).read_text()
            start = source.index('reward_asset_scale="$(soraswap_asset_scale_for_definition')
            end = source.index("soraswap_validate_automation_smoke", start)
            check = fixture + source[start:end] + 'print "$referral_expected_member_share $referral_expected_parent_share"'
            for amount, threshold, scale, actual, scope, shares, error in [
                ("199999999.999999999", "100000000", "9", "100000000", "full", None, "claim threshold"),
                ("6.001", "3", "2", "3", "full", None, "reward asset scale"),
                ("6", "3", "2", "4", "full", None, "registry config"),
                ("6.01", "3", "2", "3", "full", "3 3.01", None),
                ("6.0000000000000000000000000001", "3", "28", "3", "full", "3 3.0000000000000000000000000001", None),
                ("6.001", "3", "2", "4", "foundation", "0 0", None),
            ]:
                with self.subTest(runner=name, amount=amount, scope=scope):
                    result = subprocess.run(["zsh", "-c", check, name, amount, threshold, scale, actual, scope],
                                            cwd=SCRIPT.parents[1], text=True, capture_output=True)
                    if error is None:
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertEqual(result.stdout.strip(), shares)
                    else:
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn(error, result.stderr)

    def test_referral_claim_checks_both_canonical_credits_and_payouts(self):
        script = r'''set -euo pipefail
SORASWAP_ROOT="$PWD"
source scripts/common.sh
referral_direct_share_bps=5000 referral_parent_share_bps=5000 referral_claim_threshold=3
referral_expected_member_share=3 referral_expected_parent_share=3.0000000000000000000000000001
referral_mirror_view_json='{"ok":true,"result":["1","3","5000","5000","0","3","3","1","1","0","3.0000000000000000000000000001","3.0000000000000000000000000001","1"],"normalized_result":[1,3,5000,5000,0,3,3,1,1,0,3,3,1]}'
soraswap_assert_referral_settlement
correct="$referral_mirror_view_json"
for index in 5 6 10 11; do
  referral_mirror_view_json="$(jq -c --argjson i "$index" '.result[$i] = (if $i < 10 then "2.9999999999999999999999999999" else "3" end)' <<<"$correct")"
  if soraswap_assert_referral_settlement; then
    exit 1
  fi
done
'''
        result = subprocess.run(["zsh", "-c", script], cwd=SCRIPT.parents[1], text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_farm_claim_delay_waits_for_one_transferable_reward_unit(self):
        args = [sys.executable, SCRIPT, "farm-claim-delay", "--budget", "10", "--total-stake", "10",
                "--stake", "2", "--rate", "2", "--index-remainder", "0", "--reward-scale", "0"]
        self.assertEqual(subprocess.check_output(args, text=True).strip(), "3")
        # Two slots of the existing budget accrued before the top-up.
        self.assertEqual(subprocess.check_output(
            args + ["--stake-index", "9000000000000000000", "--fund-index", "9000000000400000000"],
            text=True,
        ).strip(), "1")

    def test_farm_sole_position_receives_the_full_remaining_budget(self):
        args = ["--budget", "1", "--total-stake", "3", "--stake", "3", "--rate", "1",
                "--index-remainder", "0", "--reward-scale", "0"]
        self.assertEqual(subprocess.check_output(
            [sys.executable, SCRIPT, "farm-claim-delay", *args], text=True,
        ).strip(), "1")
        forecast = [sys.executable, SCRIPT, "farm", *args, "--unstake", "3", "--distributed", "0",
                    "--claim-elapsed", "1", "--unstake-elapsed", "1"]
        self.assertEqual(subprocess.check_output(forecast, text=True).split(), ["1", "0", "0", "0", "0", "1"])

    def test_farm_unstake_accrues_the_entire_position_before_removing_stake(self):
        args = [sys.executable, SCRIPT, "farm", "--budget", "8", "--total-stake", "6",
                "--stake", "3", "--distributed", "0", "--rate", "1", "--index-remainder", "0",
                "--claim-elapsed", "6", "--unstake-elapsed", "2", "--reward-scale", "0", "--unstake"]
        self.assertEqual(subprocess.check_output(args + ["3"], text=True).split(), ["3", "0", "1", "3", "0", "3"])
        self.assertEqual(subprocess.check_output(args + ["1.5"], text=True).split(),
                         ["3", "1.5", "1", "4.5", "0", "3"])

    def test_shared_farm_excludes_pre_stake_carry_and_does_not_pay_it_twice(self):
        # Two billion units join a position of equal size. Each position has
        # one unit of carry in the index, but the new position owes that unit.
        args = ["--budget", "4", "--stake", "2000000000", "--total-stake", "4000000000",
                "--stake-debt", "1000000000", "--index-remainder", "2000000000",
                "--reward-scale", "0", "--rate", "1"]
        self.assertEqual(subprocess.check_output(
            [sys.executable, SCRIPT, "farm-claim-delay", *args], text=True,
        ).strip(), "2")
        forecast = [sys.executable, SCRIPT, "farm", *args, "--unstake", "1", "--distributed", "0",
                    "--claim-elapsed", "2", "--unstake-elapsed", "2"]
        self.assertEqual(subprocess.check_output(forecast, text=True).split(),
                         ["1", "1999999999", "1", "3999999999", "0", "1"])

    def test_farm_smoke_forecasts_from_committed_heights(self):
        # Another position owns one quarter of the stake. Two units from an old
        # budget accrue between staking and funding, then 12 before the claim.
        script = r'''set -eu
SORASWAP_ROOT="$PWD"
source scripts/common.sh
config=fixture
farms_farm_contract=farm
SORASWAP_SMOKE_GAS_LIMIT=10000
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1
farm_position=new
farm_reward_fund_amount=20
farm_stake_amount=3
farm_unstake_amount=1
reward_asset_scale=0
farm_claim_slot=4
farm_unstake_slot=6
statefile="$1/state"
print before > "$statefile"
call_contract_and_wait() {
  if [[ "$3" == sync_slot ]]; then [[ "$4" == null ]] || return 1; fi
  print "$3" > "$statefile"
  print "tx-$3"
}
soraswap_wait_for_block_height_at_least() { :; }
submit_contract_view() {
  case "$(cat "$statefile"):$3" in
    before:mirror_position) print '{"ok":true,"result":["0"],"normalized_result":[0]}' ;;
    stake:position_reward_debt) print '{"ok":true,"result":["1000000000","0"],"normalized_result":[1000000000,0]}' ;;
    stake:farm_state) print '{"ok":true,"result":["98","98","1000000000","0"]}' ;;
    fund_rewards:mirror_position)
      print '{"ok":true,"result":["1","3","0","0","4","20","1","1"],"normalized_result":[1,3,0,0,4,20,1,1]}' ;;
    fund_rewards:farm_state) print '{"ok":true,"result":["100","100","1500000000","0"],"normalized_result":[100,100,1500000000,0]}' ;;
    claim:farm_state) print '{"ok":true,"result":["112","112","4500000000","0"],"normalized_result":[112,112,4500000000,0]}' ;;
    unstake:farm_state) print '{"ok":true,"result":["119","119","6250000000","0"],"normalized_result":[119,119,6250000000,0]}' ;;
    unstake:mirror_position)
      print '{"ok":true,"result":["1","2","5.75","10","3","1","11","1"],"normalized_result":[1,2,5.75,10,3,1,11,1]}' ;;
    *) return 1 ;;
  esac
}
source scripts/smoke_farm.sh
print "$farm_expected_claim $farm_expected_accrued $farm_expected_reward_budget"
'''
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(["zsh", "-c", script, "farm-smoke", directory],
                                    cwd=SCRIPT.parents[1], text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "10 5.75 1")

    def test_public_topup_uses_the_smallest_transferable_quote_unit(self):
        args = [sys.executable, SCRIPT, "topup", "--active", "1", "--step", "1",
                "--amount", "2", "--fee", "3000", "--min-quote", "1",
                "--cap", "0", "--reserves", "0", "0", "--supply", "0", "--position", "50", "1",
                "--min-shares", "1", "--base-scale", "2", "--quote-scale"]
        # Gross transfer, runtime shares, then the two reserves and total shares.
        self.assertEqual(subprocess.check_output(args + ["0"], text=True).split(),
                         ["3", "51.00005", "50", "3", "53.00005"])
        self.assertEqual(subprocess.check_output(args + ["3"], text=True).split(),
                         ["2.001", "51.00005", "50", "2.995", "52.99505"])

    def test_public_topup_handles_nonmonotone_composition_fees(self):
        args = [sys.executable, SCRIPT, "topup", "--active", "0", "--step", "1", "--min-shares", "1",
                "--base-scale", "18", "--quote-scale", "0", "--min-quote", "0", "--cap", "0"]
        # After adding (1,1), a top-up of 14 pays 4 in fees. A top-up of 15
        # pays 6 and falls below the target, which fooled the binary search.
        skewed = args + ["--supply", "5", "--amount", "39", "--fee", "666666",
                         "--reserves", "2", "3", "--position", "1", "1", "--max-topup"]
        self.assertEqual(subprocess.check_output(skewed + ["14"], text=True).split(), ["14", "2", "3", "14", "17"])
        refused = subprocess.run(skewed + ["13"], text=True, capture_output=True)
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("preflight budget", refused.stderr)
        large = args + ["--supply", "0", "--amount", "2", "--fee", "500000", "--reserves", "0", "0",
                        "--position", str(10**28), "1"]
        self.assertEqual(subprocess.check_output(large, text=True, timeout=5).split(),
                         [str(10**14 + 1), str(10**28 + 1), str(10**28), "2", str(10**28 + 2)])

    def test_topup_and_swap_respect_the_signed_one_unit_minimum(self):
        args = ["--active", "0", "--step", "1", "--fee", "3000", "--amount", "1",
                "--base-scale", "2", "--quote-scale", "2", "--min-quote", "0", "--cap", "0"]
        for command in (["topup", "--reserves", "10", "10", "--supply", "20", "--position", "1", "1", "--min-shares", "1"],
                        ["swap", "--max-bins", "1", "--position-bin", "0", "--impact-cap", "0",
                         "--removed", "0", "--launchpad", "0", "0", "0", "0"]):
            with self.subTest(command=command[0]):
                result = subprocess.run([sys.executable, SCRIPT, *command, *args], text=True, capture_output=True,
                                        input='[{"bin_id":0,"result":["10","10","20"]}]')
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("below the smoke minimum", result.stderr)

    def test_removal_must_pay_at_least_one_atom_even_if_swap_ends_in_another_bin(self):
        args = [sys.executable, SCRIPT, "swap", "--active", "0", "--step", "1", "--fee", "3000",
                "--max-bins", "2", "--position-bin", "0", "--impact-cap", "0", "--base-scale", "0",
                "--quote-scale", "0", "--min-quote", "0", "--cap", "0", "--removed", "1",
                "--launchpad", "0", "0", "0", "0", "--amount"]
        rows = '[{"bin_id":0,"result":["10","10","20"]},{"bin_id":-1,"result":["0","10","10"]}]'
        dust = subprocess.run(args + ["2"], text=True, capture_output=True, input=rows)
        self.assertNotEqual(dust.returncode, 0)
        self.assertIn("removal rounds to zero", dust.stderr)
        # Emptying bin 0 puts enough base in it to pay one unit. The withdrawal
        # does not change the reserves of the final active bin -1.
        result = subprocess.check_output(args + ["13"], text=True, input=rows)
        self.assertEqual(result.split(), ["-1", "11", "1.994", "9", "10", "10.994"])

    def test_exact_proportional_mint_at_fractional_quote_tick(self):
        from decimal import Decimal
        # At price 1.1 the last digit of the first deposit's value is floored.
        tick = Decimal("1e-28")
        initial, shares = Decimal("1e-12") + tick, Decimal("1.1e-12") + tick
        result = subprocess.check_output([
            sys.executable, SCRIPT, "seed", "--active", "1", "--step", "100000",
            "--initial", str(initial), "0", "--position", str(100 * initial), "0",
            "--next", "0", "1", "--far", "1", "0", "--fee", "0",
            "--base-scale", "28", "--quote-scale", "28",
        ], text=True)
        self.assertEqual(Decimal(result.split()[1]), 100 * shares)

    def test_positions_below_the_pool_minimum_are_refused_before_signing(self):
        def seed(**amounts):
            amounts = {"initial": ("1", "0"), "position": ("1", "0"), "next": ("0", "1"), "far": ("1", "0"), **amounts}
            args = [value for name, pair in amounts.items() for value in ("--" + name, *pair)]
            return subprocess.run([sys.executable, SCRIPT, "seed", "--active", "0", "--step", "1", "--fee", "0",
                                   "--base-scale", "28", "--quote-scale", "28", *args], text=True, capture_output=True)
        dust, least = "0.0000000000009999999999999999", "0.000000000001"
        for name, amounts in (("initial", (dust, "0")), ("position", (dust, "0")), ("next", ("0", dust))):
            with self.subTest(seed=name):
                refused = seed(**{name: amounts})
                self.assertNotEqual(refused.returncode, 0)
                self.assertIn("at least 1e-12 shares", refused.stderr)
        self.assertEqual(seed(position=(least, "0")).returncode, 0)

        def swap(removed, launchpad="0"):
            return subprocess.run([
                sys.executable, SCRIPT, "swap", "--active", "0", "--step", "1", "--fee", "0", "--max-bins", "1",
                "--position-bin", "0", "--position-shares", "5", "--impact-cap", "0", "--base-scale", "28",
                "--quote-scale", "28", "--min-quote", "0", "--cap", "0", "--removed", removed, "--amount", "1",
                "--launchpad", "0", launchpad, "0", "0", "--preview-launchpad",
            ], text=True, capture_output=True, input='[{"bin_id":0,"result":["10","10","20"]}]')
        for removed in ("5", "4.999999999999"):
            self.assertEqual(swap(removed).returncode, 0)
        refused = swap("4.9999999999990000000000000001")
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("leaves less than 1e-12 shares", refused.stderr)
        self.assertEqual(swap("0", launchpad=least).returncode, 0)
        refused = swap("0", launchpad=dust)
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("launchpad seed must mint at least 1e-12 shares", refused.stderr)

    def test_adjacent_bin_seed_shares_use_the_bin_price(self):
        result = subprocess.check_output([
            sys.executable, SCRIPT, "seed", "--active", "0", "--step", "1",
            "--initial", "1000", "1000", "--position", "500", "500",
            "--next", "0", "1000", "--far", "1000", "0",
            "--fee", "3000", "--base-scale", "2", "--quote-scale", "2",
        ], text=True)
        self.assertEqual(result.split(), ["3000", "1000", "1000", "1000.001", "1500", "1500", "0", "0", "0", "0"])

    def test_router_and_remove_round_each_outgoing_asset_to_its_ledger_scale(self):
        args = [sys.executable, SCRIPT, "swap", "--active", "0", "--step", "1",
                "--max-bins", "8", "--position-bin", "0", "--impact-cap", "100",
                "--amount", "1500", "--min-quote", "1",
                "--fee", "3000", "--cap", "0", "--removed", "500",
                "--launchpad", "0", "0", "0", "0",
                "--base-scale", "9", "--quote-scale", "0"]
        result = subprocess.check_output(args, text=True, input='[{"bin_id":0,"result":["1500","1500","3000","0","0","0","0"]}]')
        self.assertEqual(result.split(), ["0", "1495", "2496.25", "5", "2500", "2501.25"])

    def test_dlmm_smoke_preserves_canonical_reserves_and_shares(self):
        tick = "0.0000000000000000000000000001"
        reserve = "9007199254740993.0000000000000000000000000001"
        pool = ["1", "-3", "3000", "10", reserve, tick, "9007199254740993.0000000000000000000000000002",
                "2000", "100", "1", "0", "8", "0"]
        def view(items):
            return json.dumps({"ok": True, "result": items, "normalized_result": list(map(float, items))})
        script = r'''set -eu
SORASWAP_ROOT="$PWD"
source scripts/common.sh
soraswap_dlmm_base_bin_quote_payload "$1" "7"
soraswap_dlmm_full_removal_payload "$2" "runtime_lp" "-3" "$3"
'''
        for shares in ["1234.9999999999999999999999999999", "1234.0000000000000000000000000001", "0.000000000001"]:
            with self.subTest(shares=shares):
                position = ["1", "-3", shares, "0", "0", "0", "0"]
                output = subprocess.check_output(
                    ["zsh", "-c", script, "dlmm-smoke", view(pool), view(position), shares],
                    cwd=SCRIPT.parents[1], text=True)
                quote, removal = map(json.loads, output.splitlines())
                self.assertEqual(quote, {
                    "reserve_base": reserve, "reserve_quote": tick, "amount_in": "7", "fee_pips": "3000",
                    "bin_id": "-3", "bin_step": "10", "input_is_base": "1", "min_reserve_base": "1",
                    "min_reserve_quote": "0", "bin_liquidity_cap": "0",
                })
                self.assertEqual(removal, {"position_id": "runtime_lp", "shares": shares})

    def test_dlmm_smoke_checks_local_removal_before_the_swap(self):
        script = r'''set -euo pipefail
SORASWAP_ROOT="$PWD"
source scripts/common.sh
config=fixture
SORASWAP_SMOKE_GAS_LIMIT=10000
SORASWAP_NESTED_CALL_GAS_CEILING="$7"
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1
dlmm_pool_contract=pool dlmm_router_contract=router xor_id=xor usdt_scale="$2"
sample="$3" direct="$4" smoke_scope="$6"
launchpad_seed_payment_amount=4 launchpad_seed_sale_amount=6
pool_before_swap_view_json='{"ok":true,"result":["1","0","3000","1","10","10","20","20","0","0","0","2","0"]}'
pool_position_id=lp launchpad_initialization_bin=0 router_bin_quote_in=2
pool_bin_step=1 pool_max_bins_per_swap=2 pool_impact_cap_bps=0 pool_bin_liquidity_cap=0
pool_fee_pips=3000 pool_min_reserve_quote=0 swap_amount_in="$5" dlmm_remove_before_mirror="$1"
soraswap_asset_scale_for_definition() { print 0; }
soraswap_dlmm_book_snapshot() { print '[{"bin_id":0,"result":["10","10","20"]},{"bin_id":-1,"result":["0","20","20"]}]'; }
submit_contract_view() {
  case "$3" in
    mirror_position) print '{"ok":true,"result":["1","0","3","0","0","0","0"],"normalized_result":[1,0,3,0,0,0,0]}' ;;
    quote_bin) [[ "$4" == 10000 ]] || return 1; jq -cn --arg value "$sample" '{ok:true,result:$value}' ;;
    quote_direct) [[ "$4" == 7500000 ]] || return 1; print "preview $5" >&2; jq -cn --arg value "$direct" '{ok:true,result:$value}' ;;
    *) return 1 ;;
  esac
}
call_contract_and_wait() { print "signed $3 $4" >&2; print tx; }
source scripts/smoke_dlmm_swap.sh
dlmm_smoke_forecast 0 0 0
'''
        def run(shares, scale="0", sample="1", direct="1", amount="2", scope="foundation", ceiling="7500000"):
            return subprocess.run(["zsh", "-c", script, "dlmm-smoke", shares, scale, sample, direct, amount, scope, ceiling],
                                  cwd=SCRIPT.parents[1], text=True, capture_output=True)
        invalid = run("2", ceiling="0")
        self.assertNotEqual(invalid.returncode, 0)
        self.assertIn("SORASWAP_NESTED_CALL_GAS_CEILING", invalid.stderr)
        self.assertNotIn("signed route_swap", invalid.stderr)
        for shares, reason in (("1", "removal rounds to zero"), ("3.0000000000000000000000000001", "exceeds")):
            refused = run(shares)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn(reason, refused.stderr)
            self.assertNotIn("signed route_swap", refused.stderr)
        valid = run("2")
        self.assertEqual(valid.returncode, 0, valid.stderr)
        self.assertIn('signed route_swap {"amount_in":"2","input_is_base":"1","min_out":"1"}', valid.stderr)
        self.assertEqual(valid.stdout.split(), ["0", "1", "10.994", "9", "18", "19.994"])
        for sample, direct, entry in [
            ("1.9940000000000000000000000001", "4.985", "quote_bin"),
            ("1.994", "4.9849999999999999999999999999", "quote_direct"),
            ("1.994", "4.9850000000000000000000000001", "quote_direct"),
        ]:
            with self.subTest(sample=sample, direct=direct):
                refused = run("0", "28", sample, direct, "5")
                self.assertNotEqual(refused.returncode, 0)
                self.assertIn(entry, refused.stderr)
                self.assertNotIn("signed route_swap", refused.stderr)
        valid = run("0", "28", "1.994", "4.985", "5")
        self.assertEqual(valid.returncode, 0, valid.stderr)
        payload = '{"amount_in":"5","input_is_base":"1","min_out":"4.985"}'
        self.assertIn(f"preview {payload}", valid.stderr)
        self.assertIn(f"signed route_swap {payload}", valid.stderr)
        crossing = run("0", amount="13", direct="11")
        self.assertEqual(crossing.returncode, 0, crossing.stderr)
        self.assertEqual(crossing.stdout.split()[:2], ["-1", "11"])
        refused = run("0", amount="13", direct="11", scope="full")
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("launchpad seed violates placement", refused.stderr)
        self.assertNotIn("signed route_swap", refused.stderr)
        full = run("0", scope="full")
        self.assertEqual(full.returncode, 0, full.stderr)

    def basket(self, deposits, basket=("0", "0", "0"), tolerance="10", scales=("0", "0", "0", "0"), supply="0"):
        return subprocess.run(
            [sys.executable, SCRIPT, "basket", "--deposits", *deposits, "--basket", *basket,
             "--fees", "0", "0", "--supply", supply, "--mint-bps", "100", "--redeem-bps", "100",
             "--targets", "3334", "3333", "3333", "--tolerance", tolerance, "--scales", *scales],
            text=True, capture_output=True)

    def test_integer_and_mixed_scale_baskets(self):
        integer = self.basket(["300", "300", "300"])
        mixed = self.basket(["300", "300", "300"], scales=["2", "0", "2", "0"])
        self.assertEqual(integer.returncode, 0, integer.stderr)
        self.assertEqual(mixed.returncode, 0, mixed.stderr)
        self.assertEqual(integer.stdout.split(), ["891", "9", "6", "0", "0", "0", "9", "6", "885", "295", "295", "295"])
        self.assertEqual(mixed.stdout.split(), ["891", "9", "7.94", "0", "0", "0", "9", "7.94", "883.06",
                                               "294.03", "295", "294.03"])

    def test_n3x_redemption_quote_sums_each_rounded_basket_leg(self):
        # After the mint the basket holds 301/300/300 against 901 n3x. Burning
        # 891 releases 297/296/296 gross and each asset charges two in fees.
        result = self.basket(["300"] * 3, basket=["4", "3", "3"], supply="10")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.split(), ["891", "9", "6", "4", "4", "4", "9", "6", "883", "295", "294", "294"])

    def test_bootstrap_buys_only_the_operators_missing_n3x_from_the_hub(self):
        def run(command, **changes):
            inputs = {"scales": ["0"] * 4, "tolerance_bps": "10", "balance": "0", "wanted": "10000",
                      "mirror": ["1", "0", "0", "0", "0", "100", "100", "0", "0", "3334", "3333", "3333"], **changes}
            return subprocess.run([sys.executable, SCRIPT.with_name("smoke_n3x.py"), command],
                                  text=True, capture_output=True, input=json.dumps(inputs))
        funded = ["1", "3335", "3334", "3334", "10003", "100", "100", "99", "0", "3334", "3333", "3333"]
        for held, deposit in [("0", ["3368", "3367", "3367"]), ("5000", ["1684", "1684", "1684"]),
                              ("10000", None), ("10001", None)]:
            with self.subTest(held=held):
                result = run("fund", balance=held)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(json.loads(result.stdout),
                                 deposit and dict(zip(("usdt_in", "usdc_in", "kusd_in"), deposit)))
        # The expected mirror depends on the hub's terms, never on its balances.
        for mirror in (funded, ["1", "9", "9", "9", "27", *funded[5:]]):
            result = run("bootstrap", mirror=mirror)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(result.stdout), funded)
        for command, changes in [("fund", {"mirror": ["0", *funded[1:]]}), ("fund", {"balance": "-1"}),
                                 ("bootstrap", {"wanted": "0"}), ("bootstrap", {"mirror": funded[:5]}),
                                 ("bootstrap", {"mirror": None})]:
            with self.subTest(command=command, changes=changes):
                refused = run(command, **changes)
                self.assertNotEqual(refused.returncode, 0)
                self.assertIn("invalid n3x smoke", refused.stderr)

    def test_balance_poll_accepts_trailing_zeroes_but_preserves_one_tick_differences(self):
        script = r'''set -euo pipefail
SORASWAP_ROOT="$PWD"
source scripts/common.sh
asset_value_for_account() { print 891.00; }
wait_for_asset_balance fixture n3x trader 891 1 0
if wait_for_asset_balance fixture n3x trader 891.0000000000000000000000000001 1 0; then
  exit 1
fi
'''
        subprocess.run(["zsh", "-c", script], cwd=SCRIPT.parents[1], text=True, capture_output=True, check=True)

    def test_n3x_smoke_uses_outstanding_supply_and_cumulative_fees_at_full_precision(self):
        script = r'''set -euo pipefail
SORASWAP_ROOT="$PWD"
source scripts/common.sh
config=fixture
SORASWAP_SMOKE_GAS_LIMIT=10000 SORASWAP_AUTHORITY=trader
n3x_hub_contract=hub n3x_subject=custody usdt_id=usdt usdc_id=usdc kusd_id=kusd n3x_id=n3x
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1
unset SORASWAP_N3X_VAULT_ACCOUNT
n3x_mint_fee_bps=100 n3x_redeem_fee_bps=100
n3x_target_usdt_bps=3334 n3x_target_usdc_bps=3333 n3x_target_kusd_bps=3333
n3x_usdt_in=300 n3x_usdc_in=300 n3x_kusd_in=300
mint_quote="$1" redeem_quote="$3" asset_quote="$4" scenario="$5"
mint_tx_hash="" burn_tx_hash=""
fee_asset_definition_id_for_config() {
  case "$scenario" in
    fee_coin|fee_reversal) print usdt ;;
    fee_n3x|fee_shortfall) print n3x ;;
    *) print xor ;;
  esac
}
soraswap_asset_scale_for_definition() {
  case "$2" in usdt|n3x) print 28 ;; *) print 0 ;; esac
}
asset_value_for_account() {
  if [[ "$2" == n3x#* && "$scenario" == (fee_n3x|fee_shortfall) ]]; then
    if [[ -n "$burn_tx_hash" ]]; then print 8
    elif [[ -z "$mint_tx_hash" ]]; then print 10
    elif [[ "$scenario" == fee_shortfall ]]; then print 890
    else print 900; fi
    return
  fi
  if [[ "$2" == usdt#* && "$3" == trader && "$scenario" == (fee_coin|fee_reversal) ]]; then
    if [[ -z "$mint_tx_hash" ]]; then print 310
    elif [[ -z "$burn_tx_hash" ]]; then print 9
    elif [[ "$scenario" == fee_reversal ]]; then print 304.03
    else print 302.03; fi
    return
  fi
  if [[ "$2" == n3x#* ]]; then print 0.0000000000000000000000000001
  elif [[ "$3" == trader ]]; then print 300.00
  elif [[ "$scenario" == unfunded ]]; then print 99
  else print 100; fi
}
submit_contract_view() {
  case "$3" in
    assert_initialized)
      local supply=1191
      if [[ "$scenario" == short_mint ]]; then supply=1190; fi
      jq -cn --arg supply "$supply" '{ok:true,result:$supply,normalized_result:($supply|tonumber)}' ;;
    hub_config)
      local first=usdt
      if [[ "$scenario" == asset ]]; then first=usdc; fi
      jq -cn --arg first "$first" '{ok:true,result:[$first,"usdc","kusd","n3x","custody","100","100","3334","3333","3333"]}' ;;
    fee_reserve_state)
      if [[ -z "${burn_tx_hash:-}" ]]; then
        print '{"ok":true,"result":["0","0","0","1.0000000000000000000000000001","2"]}'
      elif [[ "$scenario" == reserves ]]; then
        print '{"ok":true,"result":["5.97","4","6","10.0000000000000000000000000001","8.97"],"normalized_result":[5.97,4,6,10,8.97]}'
      else
        print '{"ok":true,"result":["5.97","5","5","10.0000000000000000000000000001","8.97"],"normalized_result":[5.97,5,5,10,8.97]}'
      fi ;;
    target_tolerance_bps) print '{"ok":true,"result":"10"}' ;;
    mirror_state)
      print '{"ok":true,"result":["1","100","100","100","300","100","100","1.0000000000000000000000000001","2","3334","3333","3333"],"normalized_result":[1,100,100,100,300,100,100,1,2,3334,3333,3333]}' ;;
    quote_mint) jq -cn --arg amount "$mint_quote" '{ok:true,result:$amount}' ;;
    quote_redeem) jq -cn --arg amount "$redeem_quote" '{ok:true,result:$amount,normalized_result:($amount|tonumber)}' ;;
    quote_redemption_assets) jq -cn --argjson amounts "$asset_quote" '{ok:true,result:$amounts,normalized_result:($amounts|map(tonumber))}' ;;
    *) return 1 ;;
  esac
}
call_contract_and_wait() { print "signed $3 $4" >&2; print "tx-$3"; }
wait_for_asset_balance() {
  if [[ "$scenario" == payout && "$3" == trader && "$4" == 294.03 ]]; then
    print 294.0300000000000000000000000001; return 1
  fi
  if [[ "$scenario" == deposit && "$3" == custody && "$4" == 400 ]]; then
    print 399; return 1
  fi
  print "$4"
}
usdt_scale="$(soraswap_asset_scale_for_definition "$config" "$usdt_id")"
source scripts/smoke_n3x.sh
print "$after_mint_n3x $n3x_expected_mint_fee $n3x_expected_redeem_fees"
verify_n3x_smoke_state "$2" '{"ok":true,"result":"300"}'
jq -cn --argjson roundtrip "$n3x_roundtrip_json" --argjson mirror "$2" \
  --argjson start "$before_n3x" --argjson minted "$after_mint_n3x" --argjson final "$after_burn_n3x" '
  {view_results:{n3x_roundtrip:$roundtrip, n3x_quote_mint:891, n3x_quote_redeem:884.03,
     n3x_assert_initialized:300, n3x_mirror_state:($mirror.result|map(tonumber))},
   tx_hashes:{}, balances:{n3x_before:$start,n3x_after_mint:$minted,n3x_after_burn:$final},
   expectations:{expected_n3x_mint_fee:9,expected_n3x_redeem_fees:6.97}}' | python3 scripts/smoke_n3x.py
'''
        def run(quote, mint_fees, redemption="884.03", payouts=("294.03", "295", "295"), scenario="ok"):
            state = ["1", "100", "100", "100", "300", "100", "100", mint_fees, "8.97", "3334", "3333", "3333"]
            return subprocess.run(["zsh", "-c", script, "n3x-smoke", quote,
                                   json.dumps({"ok": True, "result": state}), redemption, json.dumps(payouts), scenario],
                                  cwd=SCRIPT.parents[1], text=True, capture_output=True)
        valid = run("891", "10.0000000000000000000000000001")
        self.assertEqual(valid.returncode, 0, valid.stderr)
        self.assertEqual(valid.stdout.strip(), "891.0000000000000000000000000001 9 6.97")
        self.assertIn('signed burn_and_redeem {"n3x_amount":"891"}', valid.stderr)
        for scenario in ("fee_coin", "fee_n3x"):
            result = run("891", "10.0000000000000000000000000001", scenario=scenario)
            self.assertEqual(result.returncode, 0, result.stderr)
        for scenario, failure, blocked in [
            ("asset", "smoke binding", "deposit_and_mint"),
            ("unfunded", "custody does not cover", "deposit_and_mint"),
            ("deposit", "custody_deposited", "burn_and_redeem"),
            ("short_mint", "supply after deposit", "burn_and_redeem"),
            ("fee_shortfall", "cannot cover the full burn", "burn_and_redeem"),
            ("fee_reversal", "signer_redeemed", None),
            ("payout", "signer_redeemed", None),
            ("reserves", "fee reserves", None),
        ]:
            with self.subTest(scenario=scenario):
                result = run("891", "10.0000000000000000000000000001", scenario=scenario)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(failure, result.stderr)
                if blocked:
                    self.assertNotIn(f"signed {blocked}", result.stderr)
        for redemption in ("1", "884.0300000000000000000000000001"):
            with self.subTest(redemption=redemption):
                refused = run("891", "10.0000000000000000000000000001", redemption)
                self.assertNotEqual(refused.returncode, 0)
                self.assertIn("redemption quote disagrees", refused.stderr)
                self.assertNotIn("signed burn_and_redeem", refused.stderr)
        # The right total can still hide an incorrect split across assets.
        wrong_split = run("891", "10.0000000000000000000000000001", payouts=("294.03", "294", "296"))
        self.assertNotEqual(wrong_split.returncode, 0)
        self.assertIn("redemption amounts disagree", wrong_split.stderr)
        self.assertNotIn("signed burn_and_redeem", wrong_split.stderr)
        rounded = run("891", "10")
        self.assertNotEqual(rounded.returncode, 0)
        self.assertIn("expected post-smoke basket", rounded.stderr)
        mismatch = run("890", "10")
        self.assertNotEqual(mismatch.returncode, 0)
        self.assertIn("mint quote disagrees", mismatch.stderr)
        self.assertNotIn("signed deposit_and_mint", mismatch.stderr)

    def test_basket_refuses_deposits_the_hub_refuses_as_off_target(self):
        # 99/198/297 after fees is 33 points of the basket off its 33.34% USDT target.
        skewed = self.basket(["100", "200", "300"])
        self.assertNotEqual(skewed.returncode, 0)
        self.assertIn("n3x deposit is off the basket target", skewed.stderr)
        # Equal coins sit 594 / 891 of a basis point off the 3334 target: within 10 bps, not 0.
        self.assertNotEqual(self.basket(["300", "300", "300"], tolerance="0").returncode, 0)
        # On target after the 1% fee: 330066/329967/329967 is exactly 3334/3333/3333.
        exact = self.basket(["333400", "333300", "333300"], tolerance="0")
        self.assertEqual(exact.returncode, 0, exact.stderr)
        # A deposit that narrows an existing deviation passes without the tolerance.
        narrowing = self.basket(["0", "0", "100"], basket=["100", "100", "0"], tolerance="0")
        self.assertEqual(narrowing.returncode, 0, narrowing.stderr)

    def test_basket_refuses_deposits_past_the_hub_cap(self):
        gross = self.basket([str(10**46 + 1), "0", "0"], tolerance="10000")
        self.assertNotEqual(gross.returncode, 0)
        self.assertIn("n3x deposit exceeds the per-asset cap", gross.stderr)
        # The hub holds at most 10^46 whole units in all; the cap applies to the net deposit.
        # 9.01 * 10^45 in the basket plus 0.99 * 10^45 after the 1% fee is exactly the cap.
        at_cap = self.basket(["3334" + "0" * 41, "3333" + "0" * 41, "3333" + "0" * 41],
                             basket=[str(3334 * 901 * 10**39), str(3333 * 901 * 10**39), str(3333 * 901 * 10**39)],
                             tolerance="0")
        self.assertEqual(at_cap.returncode, 0, at_cap.stderr)
        past = self.basket(["1", "0", "0"], basket=["3334" + "0" * 42, "3333" + "0" * 42, "3333" + "0" * 42],
                           tolerance="10000")
        self.assertNotEqual(past.returncode, 0)
        self.assertIn("n3x deposit takes the basket past its cap", past.stderr)

    def test_basket_rejects_zero_mint_or_zero_redemption_before_signing(self):
        tiny = self.basket(["0.1"] * 3, scales=["1", "1", "1", "0"])
        self.assertNotEqual(tiny.returncode, 0)
        self.assertIn("n3x mint rounds to zero", tiny.stderr)
        # Minting one unit succeeds, but every leg of the burn rounds down to zero.
        dust = self.basket(["1", "0", "0"], basket=["100"] * 3, supply="300", tolerance="10000")
        self.assertNotEqual(dust.returncode, 0)
        self.assertIn("n3x redemption rounds to zero", dust.stderr)

    def test_price_matches_floor28_geometric_bin(self):
        import importlib.util
        from decimal import Decimal
        spec = importlib.util.spec_from_file_location("smoke_amounts", SCRIPT)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        self.assertEqual(module.bin_price(2, 100000), Decimal("1.21"))
        self.assertEqual(module.bin_price(-2, 100000), Decimal("0.8264462809917355371900826446"))
        with self.assertRaises(ValueError):
            module.bin_price(104, 100000)

    def test_reserved_liquidity_and_sparse_descending_walk(self):
        args = [sys.executable, SCRIPT, "swap", "--active", "0", "--step", "1000",
                "--max-bins", "3", "--position-bin", "0", "--impact-cap", "0",
                "--amount", "12", "--min-quote", "0.005", "--fee", "0",
                "--cap", "0", "--removed", "0", "--launchpad", "0", "0", "0", "0",
                "--base-scale", "2", "--quote-scale", "2"]
        rows = [{"bin_id": i, "result": values} for i, values in [
            (-4, [0, 10, 10]), (0, [0, 10, 10]), (-2, [0, 0, 0])]]
        result = subprocess.run(args, text=True, capture_output=True, input=json.dumps(rows))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.split(), ["-4", "11.99", "2.01", "8", "10", "10.01"])
        args[args.index("--max-bins") + 1] = "2"
        result = subprocess.run(args, text=True, capture_output=True, input=json.dumps(rows))
        self.assertNotEqual(result.returncode, 0)

    def test_composition_updates_reserves_growth_pots_and_shares(self):
        cmd = [sys.executable, SCRIPT, "seed", "--active", "0", "--step", "100000",
               "--initial", "100", "100", "--position", "100", "0", "--next", "0", "10",
               "--far", "10", "0", "--fee", "100000", "--base-scale", "0", "--quote-scale", "0"]
        self.assertEqual(subprocess.check_output(cmd, text=True).split(),
                         ["296", "96", "10", "11", "196", "100", "0.02", "0", "4", "0"])
        self.assertEqual(subprocess.run(cmd + ["--cap", "196"], capture_output=True).returncode, 0)
        self.assertNotEqual(subprocess.run(cmd + ["--cap", "195"], capture_output=True).returncode, 0)
        self.assertNotEqual(subprocess.run(cmd + ["--min-shares", "97"], capture_output=True).returncode, 0)
        cmd[cmd.index("--next") + 1] = "1"
        self.assertNotEqual(subprocess.run(cmd, capture_output=True).returncode, 0)

    def test_custody_sums_reserve_and_pot_once_per_bin(self):
        cmd = [sys.executable, SCRIPT, "custody-shortfall", "--balances", "1", "2"]
        rows = '[{"result":["1.997","0","2","0","0","0.003","0"]},' \
               '{"result":["0","2.995","3","0","0","0","0.005"]}]'
        self.assertEqual(subprocess.check_output(cmd, text=True, input=rows).split(), ["1", "1"])

    def test_snapshot_visits_sparse_empty_bins_from_index_links(self):
        script = r'''set -eu
SORASWAP_ROOT="$PWD"
source scripts/common.sh
submit_contract_view() {
  local id="$(jq -r '.bin_id' <<<"$5")"
  if [[ "$3" == mirror_bin ]]; then
    print '{"result":["0","0","0","0","0","0","0"]}'
    return
  fi
  case "$id" in
    0) print '{"result":["0","0","0","3"]}' ;;
    -4) print '{"result":["1","-12","7","3"]}' ;;
    -12) print '{"result":["1","-12","-4","3"]}' ;;
    7) print '{"result":["1","-4","7","3"]}' ;;
    *) return 1 ;;
  esac
}
soraswap_dlmm_book_snapshot fixture pool 100 0 -4 | jq -c '[.[].bin_id] | sort'
'''
        result = subprocess.run(["zsh", "-c", script], cwd=SCRIPT.parents[1], capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "[-12,-4,7]")

    def test_input_cap_does_not_skip_to_lower_quote_bin(self):
        cmd = [sys.executable, SCRIPT, "swap", "--active", "0", "--step", "1",
               "--max-bins", "4", "--position-bin", "0", "--impact-cap", "100",
               "--amount", "3", "--min-quote", "0", "--fee", "0", "--cap", "10",
               "--removed", "0", "--launchpad", "0", "0", "0", "0", "--base-scale", "0", "--quote-scale", "0"]
        rows = '[{"bin_id":0,"result":["10","10","20"]},{"bin_id":-1,"result":["0","10","10"]}]'
        result = subprocess.run(cmd, text=True, input=rows, capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("cannot fully execute", result.stderr)

    def test_launchpad_activation_accounts_for_composition_fees_after_the_trade(self):
        cmd = [sys.executable, SCRIPT, "swap", "--active", "0", "--step", "1",
               "--max-bins", "1", "--position-bin", "0", "--impact-cap", "0",
               "--amount", "10", "--min-quote", "0", "--fee", "100000", "--cap", "0",
               "--removed", "0", "--launchpad", "0", "100", "0", "96",
               "--base-scale", "0", "--quote-scale", "0"]
        rows = '[{"bin_id":0,"result":["100","100","200","0","0","0","0"]}]'
        self.assertEqual(subprocess.check_output(cmd, text=True, input=rows).split(),
                         ["0", "9", "205", "91", "296", "296"])

    def test_launchpad_smoke_distinguishes_payments_from_vested_and_refunded_allocations(self):
        script = r'''set -euo pipefail
SORASWAP_ROOT="$PWD"
source scripts/common.sh
launchpad_sale_asset_id=usdt usdt_id=usdt usdt_scale=2 reward_asset_scale=9
launchpad_payment_amount=10.129 launchpad_seed_payment_amount=4.01 launchpad_seed_sale_amount=6
refund_payment_amount=3.141 refund_soft_cap=20
SORASWAP_LAUNCHPAD_CLAIM_INVENTORY_AMOUNT=12.5
soraswap_prepare_launchpad_smoke
print "$launchpad_claim_inventory_amount $launchpad_expected_sale $launchpad_expected_remaining_inventory $launchpad_expected_treasury $launchpad_expected_refund_sale"
launchpad_mirror_view_json='{"ok":true,"result":["1","10.129","10.12","1","1","1","0","2.38","10.12","0","4.01","6","10.01"]}'
launchpad_mirror_accounting_view_json='{"ok":true,"result":["10.129","6.119","0","4.01"]}'
refund_allocation_mirror_view_json='{"ok":true,"result":["1","3.141","3.14","0","1"]}'
soraswap_assert_launchpad_settlement
refund_allocation_mirror_view_json='{"ok":true,"result":["1","3.14","3.14","0","1"]}'
if soraswap_assert_launchpad_settlement; then exit 1; fi
unset SORASWAP_LAUNCHPAD_CLAIM_INVENTORY_AMOUNT
soraswap_prepare_launchpad_smoke
print "$launchpad_claim_inventory_amount $launchpad_expected_remaining_inventory"
'''
        result = subprocess.run(["zsh", "-c", script], cwd=SCRIPT.parents[1], text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), ["12.5 10.12 2.38 6.119 3.14", "10.12 0"])

    def test_launchpad_smoke_checks_claim_inventory_and_refund_before_escrowing(self):
        args = [sys.executable, SCRIPT, "launchpad", "--sale-scale", "2", "--payment-scale", "9",
                "--payment", "10.129", "--seed-payment", "4.01", "--seed-sale", "6",
                "--refund-soft-cap", "20"]
        for refund, inventory, message in [
            ("3.141", "10.11", "insufficient claim inventory"),
            ("3.141", "10.129", "sale asset scale"),
            ("20", "12", "below its soft cap"),
            ("0.001", "12", "zero sale output"),
        ]:
            with self.subTest(refund=refund, inventory=inventory):
                result = subprocess.run(args + ["--refund-payment", refund, "--claim-inventory", inventory],
                                        capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stderr)

    def public_preflight(self, check):
        # Load only the balance helpers. The public runner itself must never execute here.
        source = SCRIPT.with_name("smoke_public_mutating.sh").read_text()
        start = source.index("preflight_required_balances_json() {")
        end = source.index("\n}\n", source.index("ensure_mutating_smoke_balances() {", start))
        helpers = source[start:end + 3]
        fixture = r'''set -euo pipefail
SORASWAP_ROOT="$PWD"
public_env=fixture smoke_scope=full dlmm_router_contract=router rwa_release_enabled=0
xor_id=xor usdt_id=usdt usdc_id=usdc kusd_id=kusd n3x_id=n3x launchpad_sale_asset_id=usdt
n3x_usdt_in=300 n3x_usdc_in=300 n3x_kusd_in=300 swap_amount_in=1500
pool_position_base=200000 pool_position_quote=100000 dlmm_route_topup_quote=0
intent_amount_in=10 vault_deposit_amount=25 operator_bond_amount=125
margin_collateral_amount=100 dlmm_hook_amount_in=20
launchpad_payment_amount=10 launchpad_claim_inventory_amount=10 launchpad_seed_sale_amount=6
refund_payment_amount=10 referral_accrual_amount=10 farm_reward_fund_amount=100 farm_stake_amount=3
perps_initial_collateral=250 perps_add_collateral=50 perps_liquidation_collateral=200
options_shout_premium_paid=9 options_shout_collateral_locked=200
options_outperformance_premium_paid=3 options_outperformance_collateral_locked=50
cover_premium_paid=10 cover_reserve_topup=0 conditional_escrow_amount=1
xor_topup_max_attempts=3 xor_topup_max_usdt_in=5000 xor_topup_buffer=0 usdt_scale=2
wallet_xor=0 wallet_usdt=101189
asset_value_for_account_id() {
  case "$2" in
    xor) print -r -- "$wallet_xor" ;;
    usdt) print -r -- "$wallet_usdt" ;;
    n3x) print -r -- 25 ;;
    *) return 1 ;;
  esac
}
call_contract_and_wait() {
  [[ "$2" == router && "$3" == route_swap ]] || return 1
  print -r -- "$4" >&3
  wallet_usdt="${remaining_usdt:-101189}"
  remaining_usdt=101189
}
exec 3>&1
'''
        result = subprocess.run(["zsh", "-c", fixture + helpers + check], cwd=SCRIPT.parents[1],
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        return list(map(json.loads, result.stdout.splitlines()))

    def test_public_preflight_reserves_runtime_lp_and_all_unconditional_deposits_in_both_scopes(self):
        full, foundation = self.public_preflight("""
preflight_required_balances_json
smoke_scope=foundation
preflight_required_balances_json
""")
        for rows, xor, usdt, n3x in [(foundation, 201656, 100401, 25), (full, 201786, 101189, 28)]:
            self.assertEqual({row["asset_id"]: row["required"] for row in rows},
                             {"xor": xor, "usdt": usdt, "usdc": 300, "kusd": 300, "n3x": n3x})
            labels = {row["asset_id"]: set(row["labels"]) for row in rows}
            self.assertTrue({"dlmm_position_base", "intent_input", "operator_bond", "operator_fees",
                             "twamm_input"}.issubset(labels["xor"]))
            self.assertTrue({"dlmm_position_quote", "margin_collateral", "conditional_escrow"}
                            .issubset(labels["usdt"]))
            self.assertIn("vault_deposit", labels["n3x"])
        self.assertIn("referral_accrual", next(row["labels"] for row in full if row["asset_id"] == "xor"))
        usdt = next(row for row in full if row["asset_id"] == "usdt")
        self.assertTrue({"perps_liquidation_collateral", "options_shout_collateral_locked",
                         "options_outperformance_collateral_locked"}.issubset(usdt["labels"]))

    def test_public_preflight_includes_cover_topup_only_in_full_scope(self):
        full, foundation = self.public_preflight("""
cover_reserve_topup=5.99
preflight_required_balances_json
smoke_scope=foundation
preflight_required_balances_json
""")
        for rows, amount, funded in [(full, 101194.99, True), (foundation, 100401, False)]:
            usdt = next(row for row in rows if row["asset_id"] == "usdt")
            self.assertEqual(usdt["required"], amount)
            self.assertEqual("cover_reserve_topup" in usdt["labels"], funded)

    def test_rwa_preflight_reserves_escrow_and_self_transfer_payout_in_both_scopes(self):
        full, foundation = self.public_preflight("""
rwa_release_enabled=1 rwa_redeem_shares=100 rwa_expected_payout=10500
preflight_required_balances_json
smoke_scope=foundation
preflight_required_balances_json
""")
        for rows, usdt, n3x in [(full, 111689, 128), (foundation, 110901, 125)]:
            required = {row["asset_id"]: row["required"] for row in rows}
            self.assertEqual((required["usdt"], required["n3x"]), (usdt, n3x))

    def test_public_xor_autofund_floors_every_swap_and_preserves_the_usdt_reserve(self):
        calls = self.public_preflight("""
requirements="$(preflight_required_balances_json)"
wallet_usdt=101203.12 remaining_usdt=101193 xor_topup_max_usdt_in=10.129
autofund_mutating_smoke_xor_balance fixture signer "$requirements"
""")
        self.assertEqual(calls, [
            {"input_is_base": "0", "amount_in": "10.12", "min_out": "0"},
            {"input_is_base": "0", "amount_in": "4", "min_out": "0"},
        ])

    def test_public_xor_autofund_reserves_the_planned_route_topup(self):
        calls = self.public_preflight("""
dlmm_route_topup_quote=2.01 wallet_usdt=101192.02 xor_topup_max_attempts=1
autofund_mutating_smoke_xor_balance fixture signer "$(preflight_required_balances_json)"
""")
        self.assertEqual([call["amount_in"] for call in calls], ["1.01"])

    def test_public_xor_autofund_skips_unspendable_surplus_and_retains_one_tick(self):
        calls = self.public_preflight("""
requirements="$(preflight_required_balances_json)"
for wallet_usdt in 101188 101189 101189.009; do
  autofund_mutating_smoke_xor_balance fixture signer "$requirements"
done
usdt_scale=28 pool_position_quote=100000.0000000000000000000000000001
wallet_usdt=101189.0000000000000000000000000002
autofund_mutating_smoke_xor_balance fixture signer "$(preflight_required_balances_json)"
""")
        self.assertEqual([call["amount_in"] for call in calls], ["0.0000000000000000000000000001"])

    def test_public_xor_autofund_stops_at_buffered_target_and_obeys_attempt_limit(self):
        calls = self.public_preflight("""
smoke_scope=foundation xor_topup_buffer=0.5 xor_topup_max_attempts=1
requirements="$(preflight_required_balances_json)"
wallet_usdt=105101 wallet_xor=201656.5
autofund_mutating_smoke_xor_balance fixture signer "$requirements"
wallet_xor=201656.499999999
autofund_mutating_smoke_xor_balance fixture signer "$requirements"
wallet_usdt=105101 wallet_xor=200156.125
autofund_mutating_smoke_xor_balance fixture signer "$requirements"
""")
        self.assertEqual([call["amount_in"] for call in calls], ["1000", "1500.37"])

    def test_public_xor_autofund_handles_assets_with_no_booked_spend(self):
        calls = self.public_preflight("""
smoke_scope=foundation xor_topup_max_attempts=1 wallet_usdt=25.12
autofund_mutating_smoke_xor_balance fixture signer '[]'
autofund_mutating_smoke_xor_balance fixture signer '[{"asset_id":"xor","required":1500}]'
""")
        self.assertEqual([call["amount_in"] for call in calls], ["25.12"])

    def test_public_balance_check_rejects_a_one_unit_shortfall_at_scale_28(self):
        result = self.public_preflight(r'''
smoke_scope=foundation usdt_scale=28 pool_position_quote=100000.0000000000000000000000000001
n3x_usdc_in=0 n3x_kusd_in=0 wallet_xor=201656 wallet_usdt=100401
requirements="$(preflight_required_balances_json)"
if message="$(ensure_mutating_smoke_balances fixture signer "$requirements" 2>&1)"; then
  echo "preflight missed a shortfall" >&2
  exit 1
fi
print -r -- "$message" | tail -n +2 | jq -c '.deficiencies[0] | [.asset_id, .missing]'
wallet_usdt=100401.0000000000000000000000000001
ensure_mutating_smoke_balances fixture signer "$requirements"
print -r -- "$SMOKE_BALANCE_DEFICIENCIES_JSON"
''')
        self.assertEqual(result, [["usdt", 1e-28], []])

    def test_public_preflight_stops_after_a_failed_topup(self):
        calls = self.public_preflight(r'''
wallet_usdt=102200
call_contract_and_wait() {
  print -r -- "$4" >&3
  return 1
}
if ensure_mutating_smoke_balances fixture signer "$(preflight_required_balances_json)"; then
  exit 1
fi
''')
        # The first attempt is capped at the surplus over the 101,189 USDT reserve.
        self.assertEqual([call["amount_in"] for call in calls], ["1011"])
