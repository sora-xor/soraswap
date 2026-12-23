"""Check farm transfers, committed heights and exact mirror amounts without a node."""

from decimal import Decimal
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]
FIXTURE = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
config=fixture farms_farm_contract=farm farm_position=new SORASWAP_SMOKE_GAS_LIMIT=10000
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1 SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_DELAY_SECS=0
xor_id=xor n3x_id=n3x vault_account=treasury reward_asset_scale=9
exec 3>&1
soraswap_asset_scale_for_definition() {
  [[ "$1" == fixture && "$2" == n3x ]] || return 1
  print 2
}
view() {
  # The result is exact wire text, normalized decimals can lose precision.
  jq -cn --args '{ok:true,result:$ARGS.positional,
    normalized_result:($ARGS.positional | map((tonumber? + 0) // .))}' "$@"
}
submit_contract_view() {
  [[ "$1" == fixture && "$2" == farm && "$4" == 10000 ]] || return 1
  case "$3" in
    farm_config) view "$STAKE_ASSET" xor treasury 10 ;;
    position_reward_debt)
      [[ -n "$farm_stake_tx_hash" && -z "${farm_fund_tx_hash:-}" && "$5" == '{"position":"new"}' ]] || return 1
      if [[ "$EXHAUSTED" == 1 ]]; then view 333333333 1; else view 10 0; fi ;;
    farm_state)
      read -r height <&4 || return 1
      if [[ "$EXHAUSTED" == 1 ]]; then
        view "$height" "$height" 333333333 1.3333333333333333333333333333
      else
        view "$height" "$height" 10 0
      fi ;;
    mirror_position)
      [[ "$5" == '{"position":"new"}' ]] || return 1
      if [[ "$EXHAUSTED" == 1 ]]; then
        if [[ -n "${farm_unstake_tx_hash:-}" ]]; then
          view 1 2 0.0000000009999999999999999999 0.749999999 3 0 0.749999999 10
        elif [[ -n "${farm_stake_tx_hash:-}" ]]; then
          view 1 3 0 0 4 1 0 10
        else
          view 0 0 0 0 1 0 0 10
        fi
      elif [[ -n "${farm_unstake_tx_hash:-}" ]]; then
        view 1 2 "$ACCRUED" 13.333333333 8 20 15.333333333 10
      elif [[ -n "${farm_stake_tx_hash:-}" ]]; then
        view 1 3 0 0 9 100 2 10
      else
        view 0 0 0 0 6 0 2 10
      fi ;;
    *) return 1 ;;
  esac
}
call_contract_and_wait() {
  print -u3 "call $3"
  print "tx-$3"
}
soraswap_wait_for_block_height_at_least() { print -u3 "wait $2" }
'''

FLOW = r'''
exec 4<<<"$HEIGHTS"
source scripts/smoke_farm.sh
print -r -- "$farm_forecast_inputs_json"
contract_view_result_json "$farm_mirror_view_json"
'''
ACCRUED = "13.3333333336666666666666666666"


class FarmSmokeTests(unittest.TestCase):
    def run_fixture(self, commands, height=100, **overrides):
        env = {"PATH": os.environ["PATH"], "PYTHONDONTWRITEBYTECODE": "1",
               "STAKE_ASSET": "n3x", "ACCRUED": ACCRUED, "smoke_scope": "full", "EXHAUSTED": "0",
               "farm_claim_slot": "4", "farm_unstake_slot": "6", "farm_reward_fund_amount": "100",
               "farm_stake_amount": "3", "farm_unstake_amount": "1",
               "HEIGHTS": "\n".join(str(height + offset) for offset in (-2, 0, 4, 8)), **overrides}
        return subprocess.run(["zsh", "-f", "-c", FIXTURE + commands], cwd=ROOT, env=env,
                              text=True, capture_output=True, timeout=20)

    def test_both_runners_reject_impossible_transfers_before_stake(self):
        for runner in ("smoke_local.sh", "smoke_public_mutating.sh"):
            source = (ROOT / "scripts" / runner).read_text()
            start = source.index("\nfi\n", source.index("soraswap_check_referral_members")) + 4
            end = source.index("  soraswap_perps_smoke_amounts", start)
            check = source[start:end] + "  :\nfi\n"
            self.assertLess(end, source.index('source "$SORASWAP_ROOT/scripts/smoke_farm.sh"'))
            for key, value, error in [
                ("farm_unstake_amount", "4", "unstake"),
                ("farm_unstake_amount", "0", "unstake"),
                ("farm_stake_amount", "3.001", "n3x"),
                ("farm_unstake_amount", "0.001", "n3x"),
                ("farm_reward_fund_amount", "0.0000000001", "XOR"),
                ("farm_reward_fund_amount", "0", "fund"),
                ("farm_unstake_slot", "3", "slot"),
                ("farm_claim_slot", str(2**64), "slot"),
                ("STAKE_ASSET", "other", "farm config"),
            ]:
                with self.subTest(runner=runner, key=key, value=value):
                    result = self.run_fixture(check, **{key: value})
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(error, result.stderr)
                    self.assertNotIn("call ", result.stdout)
            for settings in ({"farm_unstake_amount": "3"}, {"farm_stake_amount": "1.01"},
                             {"smoke_scope": "foundation", "farm_unstake_amount": "4", "STAKE_ASSET": "other"}):
                result = self.run_fixture(check, **settings)
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_shared_stake_preserves_fractional_accrual_and_forecast_inputs(self):
        for height in (100, 2**63 + 5):
            with self.subTest(height=height):
                result = self.run_fixture(FLOW, height=height)
                self.assertEqual(result.returncode, 0, result.stderr)
                *events, forecast, mirror = result.stdout.splitlines()
                self.assertEqual(events, ["call stake", "call fund_rewards", f"wait {height + 1}",
                                          "call sync_slot", "call claim", f"wait {height + 6}",
                                          "call sync_slot", "call unstake"])
                self.assertEqual(json.loads(forecast), {
                    "stake": "3", "total_stake": "9", "stake_index": "10", "stake_debt": "0",
                    "fund_index": "10", "budget": "100", "rate": "10", "index_remainder": "0",
                    "reward_scale": "9", "distributed": "2", "unstake": "1",
                    "claim_elapsed": "4", "unstake_elapsed": "4",
                })
                self.assertEqual(json.loads(mirror, parse_float=Decimal)[2], Decimal(ACCRUED))

    def test_exhausted_budget_preserves_the_checkpoint_from_the_last_emission(self):
        # Two shares leave a three-share farm with remainder 1 and no budget.
        # A new stake of 3 owes exactly 1. Pro-rating the displayed floor(4/3)
        # again would lower this debt by 1e-28 and overpay the claim by 1e-9.
        result = self.run_fixture(FLOW, EXHAUSTED="1", farm_reward_fund_amount="1")
        self.assertEqual(result.returncode, 0, result.stderr)
        *events, forecast, mirror = result.stdout.splitlines()
        self.assertIn("wait 101", events)
        self.assertEqual(json.loads(forecast)["stake_debt"], "1")
        self.assertEqual(json.loads(mirror, parse_float=Decimal)[3], Decimal("0.749999999"))

    def test_release_check_recomputes_each_runners_fractional_rewards(self):
        for name in ("smoke_local.sh", "smoke_public_mutating.sh"):
            source = (ROOT / "scripts" / name).read_text()
            report = source[source.index('  --argjson expected_launchpad_activation_value '):].splitlines()
            args = "\n".join(line for line in report if line.startswith((
                "  --argjson expected_farm_", "  --argjson farm_forecast_inputs ", "  --argjson farm_mirror_result ")))
            expected = "\n".join(line for line in report if line.startswith("      expected_farm_")).rstrip(",")
            views = "\n".join(line for line in report if line.startswith(
                ("      farm_forecast_inputs:", "      farms_mirror_position:"))).rstrip(",")
            script = FLOW + "jq -cn " + args + "\n'{expectations:{" + expected + "},view_results:{" + views + "}}'"
            result = self.run_fixture(script)
            self.assertEqual(result.returncode, 0, result.stderr)
            evidence = result.stdout.splitlines()[-1]
            self.assertIn(ACCRUED, evidence)
            for valid, payload in [
                (True, evidence),
                # Tamper with both sides of the comparison by 10^-28.
                (False, evidence.replace(ACCRUED, ACCRUED[:-1] + "7")),
                (False, evidence.replace('"stake_debt":"0"', '"stake_debt":"3"')),
            ]:
                with self.subTest(runner=name, valid=valid):
                    check = subprocess.run([sys.executable, "-B", "scripts/smoke_farm.py"], cwd=ROOT,
                                           input=payload, text=True, capture_output=True)
                    self.assertEqual(check.returncode == 0, valid, check.stderr)

    def test_claim_delay_and_invalid_checkpoint_bounds(self):
        def delay(debt="1", remainder="1.3333333333333333333333333333", budget="2"):
            return subprocess.run([
                sys.executable, "-B", "scripts/smoke_amounts.py", "farm-claim-delay",
                "--stake", "3", "--total-stake", "4", "--rate", "1", "--reward-scale", "0",
                "--budget", budget, "--stake-debt", debt, "--index-remainder", remainder,
            ], cwd=ROOT, text=True, capture_output=True)

        self.assertEqual(delay().stdout.strip(), "2")
        self.assertIn("insufficient farm reward budget", delay(budget="1").stderr)
        for debt, remainder in (("-1", "0"), ("3", "0"), ("1", "-1"), ("0", "4")):
            with self.subTest(debt=debt, remainder=remainder):
                self.assertIn("invalid farm stake", delay(debt, remainder).stderr)

    def test_drift_in_last_accrual_digit_is_rejected(self):
        result = self.run_fixture(FLOW, ACCRUED=ACCRUED[:-1] + "7")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("farm post-claim unstake mirror", result.stderr)

    def test_stale_height_cannot_shorten_the_next_wait(self):
        for heights, blocked in [("98\n98\n104\n108", "call claim"), ("98\n100\n100\n108", "call unstake")]:
            with self.subTest(heights=heights):
                result = self.run_fixture(FLOW, HEIGHTS=heights)
                self.assertNotEqual(result.returncode, 0)
                self.assertNotIn(blocked, result.stdout)


if __name__ == "__main__":
    unittest.main()
