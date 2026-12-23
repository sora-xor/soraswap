"""Exercise the exact perps position counters and manual passes without a node."""

import json
import os
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
FIRST = 2**64 + 1
DEFAULTS = "\n".join(
    line for line in (ROOT / "scripts/smoke_local.sh").read_text().splitlines()
    if line.startswith("perps_") and '="${SORASWAP_PERPS_' in line and not line.startswith("perps_position=")
)
FIXTURE = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
config=fixture perps_engine_contract=engine perps_engine_contract_subject=custody
usdt_id=usdt SORASWAP_ACTIVE_ORACLE_ACCOUNT=oracle SORASWAP_SMOKE_GAS_LIMIT=10000
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=2 SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_DELAY_SECS=0
perps_position_id=1 perps_liquidation_position_id=2 perps_next_position_id=3
engine_next="$FIRST" stage=initial
exec 3>&1
view() {
  jq -cn --args '{ok:true,result:$ARGS.positional,
    normalized_result:($ARGS.positional | map(tonumber? // .))}' "$@"
}
submit_contract_view() {
  [[ "$1" == fixture && "$2" == engine && "$4" == 10000 ]] || return 1
  local id margin=250 custody=custody
  case "$3" in
    collateral_pool_state) view custody 100 0 100 ;;
    funding_balance_state)
      if [[ "$stage" != 174 ]]; then view 95 5
      elif [[ "$SCENARIO" == depleted ]]; then view 94 159
      else view 95 158; fi ;;
    market_state) view 1 1 0 80000 50000 500 500 100 4 120 0 0 6 ;;
    engine_config)
      [[ "${5:-null}" == null ]] || return 1
      print -u3 "engine $engine_next"
      if [[ "$SCENARIO" == wrong_custody ]]; then custody=other; fi
      view usdt "$custody" oracle 0 2 "$engine_next" 201 202 6 ;;
    position_state|position_liquidation_state)
      id="$(jq -er '.position_id | select(type == "string")' <<<"$5")" || return 1
      print -u3 "$3 $id"
      if [[ "$3" == position_liquidation_state ]]; then
        view 0 0 0
      elif [[ "$stage" == 172 ]]; then
        view 1 1 1 1000 200 0 0 10000 10050 10050 0
      else
        if [[ "$id" == "$SECOND" ]]; then margin=200; fi
        if [[ "$stage" == after_add ]]; then margin=300; fi
        if [[ "$stage" == after_remove && "$SCENARIO" != missed_remove ]]; then margin=260; fi
        if [[ "$SCENARIO" == wrong_margin ]]; then margin=249; fi
        view 1 1 1 1000 "$margin" 0 0 10000 10000 10000 0
      fi ;;
    liquidation_state)
      [[ "$5" == '{"market_id":"1"}' ]] || return 1
      print -u3 "counters $stage"
      case "$stage" in
        initial) view 0 0 0 0 0 0 0 ;;
        171|173)
          if [[ "$SCENARIO" == stale_queue ]]; then view 1 0 0 0 0 0 0
          else view 1 0 1 1 1 0 0; fi ;;
        172) view 1 0 0 1 0 1 0 ;;
        174) view 0 0 0 1 0 0 1 ;;
        *) return 1 ;;
      esac ;;
    *) return 1 ;;
  esac
}
publish_perps_market_oracle() {
  stage="$4"
  print -u3 "oracle $stage $2 $3"
  typeset -g "$1=$(printf '%064x' "$stage")"
}
call_contract_and_wait() {
  [[ "$1" == fixture && "$2" == engine && "$3" == run_liquidation_pass ]] || return 1
  jq -e '. == {market_id:"1",max_positions:"3"}' <<<"$4" >/dev/null || return 1
  print -u3 "pass $stage"
  printf '%064x\n' "$((stage + 10))"
}
'''

OPEN = r'''
soraswap_prepare_perps_positions
soraswap_expect_perps_next_id "$perps_position_id" >/dev/null
engine_next="$SECOND"
if [[ "$SCENARIO" == stale ]]; then engine_next="$FIRST"; fi
if [[ "$SCENARIO" == drift ]]; then engine_next="$THIRD"; fi
soraswap_confirm_perps_open "$perps_position_id" "$perps_initial_collateral" "$perps_liquidation_position_id"
soraswap_expect_perps_next_id "$perps_liquidation_position_id" >/dev/null
engine_next="$THIRD"
soraswap_confirm_perps_open "$perps_liquidation_position_id" "$perps_liquidation_collateral" "$perps_next_position_id"
'''
PASSES = r'''
perps_liquidation_position_id="$SECOND" perps_liquidation_scan_limit=3
perps_funding_balance_expected='["95","158"]'
source scripts/smoke_perps_liquidation.sh
for state in "$perps_liquidation_queue_state_view_json" "$perps_liquidation_recovery_state_view_json" \
             "$perps_liquidation_requeue_state_view_json" "$perps_liquidation_execute_state_view_json"; do
  contract_view_result_json "$state"
done
'''


class PerpsSmokeTests(unittest.TestCase):
    def run_fixture(self, commands, scenario="normal", first=FIRST, error=None):
        env = {"PATH": os.environ["PATH"], "PYTHONDONTWRITEBYTECODE": "1", "SCENARIO": scenario,
               "FIRST": str(first), "SECOND": str(FIRST + 1), "THIRD": str(FIRST + 2)}
        result = subprocess.run(["zsh", "-f", "-c", FIXTURE + DEFAULTS + "\n" + commands],
                                text=True, capture_output=True, cwd=ROOT, env=env, timeout=30)
        if error is None:
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn(error, result.stderr)
        return result.stdout.splitlines()

    def test_both_opens_use_adjacent_wire_ids_above_u64(self):
        events = self.run_fixture(OPEN)
        self.assertEqual(events, [
            "counters initial", f"engine {FIRST}", f"engine {FIRST}",
            f"engine {FIRST + 1}", f"position_state {FIRST}",
            f"engine {FIRST + 1}", f"engine {FIRST + 2}", f"position_state {FIRST + 1}",
        ])

    def test_engine_must_match_and_allow_both_allocations(self):
        self.run_fixture(OPEN, "wrong_custody", error="configured engine")
        for invalid in ("0", "01", 2**511 - 2):
            with self.subTest(first=invalid):
                self.run_fixture(OPEN, first=invalid, error="invalid perps smoke")

    def test_stale_or_advanced_counter_stops_before_position_lookup(self):
        for scenario in ("stale", "drift"):
            with self.subTest(scenario=scenario):
                events = self.run_fixture(OPEN, scenario, error=f"perps engine next position {FIRST + 1}")
                self.assertFalse(any(event.startswith("position_state") for event in events))

    def test_incorrect_open_margin_stops_before_second_position(self):
        events = self.run_fixture(OPEN, "wrong_margin", error=f"perps opened position {FIRST}")
        self.assertEqual(events[-2:], [f"position_state {FIRST}"] * 2)
        self.assertNotIn(f"engine {FIRST + 2}", events)

    def test_margin_changes_use_live_readbacks_and_reserved_profit_cap(self):
        checks = r'''
soraswap_prepare_perps_positions
stage=after_add
soraswap_expect_perps_margin "$perps_position_id" "$perps_margin_after_add" after-add >/dev/null
stage=after_remove
soraswap_expect_perps_margin "$perps_position_id" "$perps_margin_after_remove" after-remove >/dev/null
print "$perps_expected_close_payout $perps_funding_balance_expected"
'''
        self.assertEqual(self.run_fixture(checks)[-1], '265 ["95","158"]')
        self.run_fixture(checks, "missed_remove", error="perps after-remove position")

    def test_funding_reserve_must_survive_even_when_total_pool_matches(self):
        self.run_fixture(PASSES, "depleted", error="perps reserved funding")

    def test_each_pass_and_recovery_are_confirmed_before_next_price(self):
        events = self.run_fixture(PASSES)
        self.assertEqual(events[:-4], [
            "oracle 171 8420 8420", "pass 171", "counters 171",
            "oracle 172 10050 10050", "pass 172", "counters 172",
            f"position_state {FIRST + 1}", f"position_liquidation_state {FIRST + 1}",
            "oracle 173 8420 8420", "pass 173", "counters 173",
            "oracle 174 8420 8420", "pass 174", "counters 174",
        ])
        self.assertEqual([json.loads(line) for line in events[-4:]], [
            [1, 0, 1, 1, 1, 0, 0], [1, 0, 0, 1, 0, 1, 0],
            [1, 0, 1, 1, 1, 0, 0], [0, 0, 0, 1, 0, 0, 1],
        ])

    def test_stale_queue_retries_only_the_read_then_aborts(self):
        events = self.run_fixture(PASSES, "stale_queue", error="perps queue pass")
        self.assertEqual(events, ["oracle 171 8420 8420", "pass 171", "counters 171", "counters 171"])


if __name__ == "__main__":
    unittest.main()
