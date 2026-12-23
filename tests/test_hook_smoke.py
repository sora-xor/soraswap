"""Exercise the live limits, route and order probes with offline views."""

import json
import os
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
FIXTURE = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
config=fixture scenario="$1" SORASWAP_SMOKE_GAS_LIMIT=10000 SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1
dlmm_hooks_manager_contract=manager dlmm_router_contract=router reward_asset_scale=9
dlmm_twamm_order_id=scheduled dlmm_limit_order_id=bid dlmm_hook_id=enabled dlmm_disabled_hook_id=disabled
dlmm_hook_phase=1 dlmm_hook_max_fee_pips=5000 dlmm_hook_amount_in=20.000000001
dlmm_hook_min_out=18 dlmm_hook_amount_out=19 dlmm_hook_interval_slots=4
dlmm_configure_hook_tx_hash="" dlmm_schedule_twamm_tx_hash=""
limit=7200 min_slice=1 enabled=1 active=0 quote=18 height=100
case "$scenario" in
  precision) dlmm_hook_amount_in=20.0000000001 ;;
  below) dlmm_hook_amount_out=17.9999999999999999999999999999 ;;
  minimum) min_slice=20.0000000010000000000000000001 ;;
  interval) limit=3 ;;
  zero_interval) dlmm_hook_interval_slots=0 ;;
  short) limit=5 ;;
  paused) enabled=0 ;;
  full) active=64 ;;
  expensive) quote=17.9999999999999999999999999999 ;;
  big|early) height=9223372036854775807 ;;
  missing_height) height=0 ;;
esac
exec 3>&1
call_contract_and_wait() { print -r -- "$3 $4" >&3; print signed; }
expect_contract_call_rejection() { print -r -- "reject_$3 $4" >&3; print "$1"; }
soraswap_current_block_height() { print "$height" }
soraswap_nested_call_gas_ceiling() { print 123456 }
view() { jq -cn --args '{ok:true,result:$ARGS.positional,normalized_result:($ARGS.positional|map(tonumber))}' "$@"; }
submit_contract_view() {
  local amount="$dlmm_hook_amount_in"
  case "$3" in
    twamm_limits) view "$min_slice" 1 "$limit" 32 ;;
    twamm_trigger_state) view "$enabled" 2 4 1 "$active" 1 0 ;;
    quote_direct)
      [[ "$2" == router && "$4" == 123456 ]] || return 1
      jq -e --arg a "$amount" '. == {amount_in:$a, input_is_base:"1", min_out:"0"}' <<<"$5" >/dev/null || return 1
      jq -cn --arg q "$quote" '{ok:true,result:$q}' ;;
    hook_policy)
      if [[ "$5" == *disabled* ]]; then view 1 1 5000 0
      elif [[ "$scenario" == conflict ]]; then view 1 2 99 1
      elif [[ -z "$dlmm_configure_hook_tx_hash" ]]; then view 0 0 0 0
      elif [[ "$scenario" == stale_policy ]]; then view 1 1 5000 0
      else view 1 1 5000 1; fi ;;
    quote_hooked_swap)
      if [[ "$scenario" == wrong_limit ]]; then view "$amount" 18 "$amount" 19.0000000000000000000000000001 1
      else view "$amount" 18 "$amount" 19 1; fi ;;
    twamm_order_state)
      if [[ "$scenario" == used ]]; then view 1 20 0 20 20 0 99 4 3
      elif [[ -z "$dlmm_schedule_twamm_tx_hash" ]]; then view 0 0 0 0 0 0 0 0 0
      elif [[ "$scenario" == done ]]; then view 1 "$amount" 0 "$amount" 18 0 116 4 3
      elif [[ "$scenario" == early ]]; then view 1 "$amount" 0 "$amount" 18 0 9223372036854775822 4 3
      elif [[ "$scenario" == underpaid ]]; then view 1 "$amount" 0 "$amount" 17.9999999999999999999999999999 0 116 4 3
      elif [[ "$scenario" == changed ]]; then view 1 "$amount" 20.0000000010000000000000000001 0 0 0 "$twamm_start_slot" 4 1
      else view 1 "$amount" "$amount" 0 0 0 "$twamm_start_slot" 4 1; fi ;;
    *) return 1 ;;
  esac
}
soraswap_hook_amounts
source scripts/smoke_hooks.sh
'''


class HookSmokeTests(unittest.TestCase):
    def exercise(self, scenario, success=False):
        result = subprocess.run(["zsh", "-f", "-c", FIXTURE, "hooks-smoke", scenario], cwd=ROOT,
                                env={"PATH": os.environ["PATH"]}, text=True, capture_output=True, timeout=25)
        self.assertEqual(result.returncode == 0, success, result.stderr + result.stdout)
        return [line.split(" ", 1) for line in result.stdout.splitlines()]

    def test_stops_before_writing_policy_or_orders_for_unusable_slice(self):
        for scenario in ("precision", "below", "minimum", "interval", "zero_interval", "paused",
                         "full", "expensive", "used", "conflict"):
            with self.subTest(scenario=scenario):
                self.assertEqual(self.exercise(scenario), [])

    def test_books_one_slice_within_the_current_wait_window(self):
        for scenario, start in (("live", "112"), ("done", "112"), ("short", "105"), ("big", "9223372036854775819")):
            with self.subTest(scenario=scenario):
                calls = self.exercise(scenario, True)
                self.assertEqual([name for name, _ in calls], ["reject_place_limit_order", "configure_hook_policy",
                                                                "place_limit_order", "record_execution", "schedule_twamm"])
                self.assertEqual(json.loads(calls[-1][1]), {
                    "order_id": "scheduled", "input_is_base": "1", "total_in": "20.000000001",
                    "slice_in": "20.000000001", "min_total_out": "18", "interval_slots": "4", "start_slot": start,
                })

    def test_does_not_escrow_after_failed_limit_checks_or_unavailable_height(self):
        for scenario in ("stale_policy", "wrong_limit", "missing_height"):
            with self.subTest(scenario=scenario):
                self.assertNotIn("schedule_twamm", [name for name, _ in self.exercise(scenario)])

    def test_rejects_rounded_away_changes_in_both_possible_order_states(self):
        for scenario in ("early", "underpaid", "changed"):
            with self.subTest(scenario=scenario):
                self.assertEqual(self.exercise(scenario)[-1][0], "schedule_twamm")


if __name__ == "__main__":
    unittest.main()
