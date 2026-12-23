"""Run the shared cover smoke against a deterministic offline manager."""

from decimal import Decimal
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
TOOL = ROOT / "scripts/smoke_cover.py"
FIXTURE = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
config=fixture SORASWAP_AUTHORITY=signer SORASWAP_SMOKE_GAS_LIMIT=10000
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=2 SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_DELAY_SECS=0
SORASWAP_ACTIVE_ORACLE_ACCOUNT=oracle SORASWAP_ORACLE_SLOT_LAG=1
cover_policy_manager_contract=manager cover_policy_manager_contract_subject=vault usdt_scale=2 usdt_id=usdt
cover_required_observations=3 cover_policy_required_observations=3 cover_oracle_stale_slots=3
cover_lower_bound=90 cover_upper_bound=110 cover_payout_amount=7 cover_notional=10 cover_premium_paid=1
cover_term_slots=100 cover_breach_duration_slots=10 cover_claimable_observation_max_attempts=5
cover_arm_price=100 cover_trigger_price=120 cover_trigger_hashes='{"cover_trigger_4":null}'
cover_policy_id=900 cover_register_tx_hash="" cover_claim_tx_hash="" cover_reserve_topup_tx_hash=""
exec 3>"$WORK/events"
asset_value_for_account_id() { print 6.99 }
soraswap_current_block_height() { cat "$WORK/height" }
soraswap_wait_for_block_height_at_least() { print "$2" > "$WORK/height" }
view() {
  jq -cn --args '{ok:true,result:$ARGS.positional,normalized_result:($ARGS.positional|map(tonumber? // .))}' "$@"
}
scalar() { jq -cn --arg v "$1" '{ok:true,result:$v,normalized_result:($v|tonumber)}' }
submit_contract_view() {
  local paid=7
  case "$3" in
    manager_config) view usdt vault oracle 0 3 301 3 10 3 ;;
    automation_state) view 1 301 3 10 0 0 0 ;;
    live_policy_count) scalar "${LIVE:-1}" ;;
    product_terms) view 1 500 10 100000 10 2 1 1000 ;;
    next_policy_id)
      [[ "$SCENARIO" != no_counter ]] || return 1
      if [[ -n "$cover_register_tx_hash" ]]; then scalar 903
      elif [[ -n "$cover_reserve_topup_tx_hash" ]]; then scalar 902
      else scalar 901
      fi ;;
    reserve_state)
      if [[ -n "$cover_claim_tx_hash" ]]; then
        view 9007199254740993.28 9007199254740993.28 0 13 24
      elif [[ -n "$cover_register_tx_hash" ]]; then
        view 9007199254741000.28 9007199254741000.28 0 13 17
      elif [[ -n "$cover_reserve_topup_tx_hash" && "$SCENARIO" != stale_funding ]]; then
        view 9007199254740999.28 9007199254740993.28 6 12 17
      else
        view 9007199254740993.29 9007199254740993.28 0.01 12 17
      fi ;;
    policy_schedule|policy_state|policy_observation)
      [[ "$5" == '{"policy_id":"902"}' ]] || return 1
      case "$3" in
        policy_schedule) view 100 100 10 0 2 ;;
        policy_observation)
          local price slot hash start=102
          read -r price slot hash < "$WORK/observation"
          [[ "$slot" != 101 ]] || start=0
          view "$price" "$slot" "$hash" "$start" ;;
        policy_state)
          local state=(1 0 0 0)
          if [[ -n "$cover_claim_tx_hash" ]]; then
            [[ "$SCENARIO" != wrong_payout ]] || paid=6.99
            state=(3 10 5 "$paid")
          elif [[ -f "$WORK/observation" ]]; then
            case "$(<"$WORK/observation")" in
              '100 101 300') ;;
              '120 102 301') state=(1 0 1 0) ;;
              '120 105 302') state=(1 3 2 0) ;;
              '120 108 303') state=(1 6 3 0) ;;
              '120 110 304') state=(1 8 4 0) ;;
              '120 112 305')
                if [[ "$SCENARIO" != stale_policy || -f "$WORK/retried" ]]; then
                  state=(2 10 5 0)
                else
                  state=(1 8 4 0)
                  touch "$WORK/retried"
                fi ;;
              *) return 1 ;;
            esac
          fi
          view 1 90 110 7 10 3 10 1 "${state[@]}" ;;
      esac ;;
    *) return 1 ;;
  esac
}
call_contract_and_wait() {
  print -r -- "$3 $4" >&3
  case "$3" in
    fund_reserve) printf '%064x\n' 1 ;;
    register_policy) printf '%064x\n' 2 ;;
    route_claim) printf '%064x\n' 3 ;;
    *) return 1 ;;
  esac
}
soraswap_call_contract_as_oracle_and_wait() {
  print -r -- "$3 $4" >&3
  jq -er 'select(.policy_id == "902" and .status_flags == "0") |
    [.observed_price,.oracle_slot,.attestation_hash] | join(" ")' <<<"$4" > "$WORK/observation"
  printf '%064x\n' "$(jq -r '.attestation_hash' <<<"$4")"
}
case "$SCENARIO" in
  full) LIVE=64 ;;
  insufficient) asset_value_for_account_id() { print 6.9899999999999999999999999999 } ;;
  attempts) cover_claimable_observation_max_attempts=4 ;;
  precision) cover_premium_paid=1.001 ;;
  lag) SORASWAP_ORACLE_SLOT_LAG=3 ;;
esac
source scripts/smoke_cover.sh
jq -cn --argjson schedule "$cover_schedule_json" --argjson triggers "$cover_trigger_hashes" \
  --argjson before "$cover_reserve_before_result" --argjson after "$(soraswap_numeric_tuple_json "$cover_reserve_view_json")" \
  --argjson policy "$(soraswap_numeric_tuple_json "$cover_policy_view_json")" \
  --arg arm "$cover_arm_tx_hash" --arg claim "$cover_claim_tx_hash" \
  --arg register "$cover_register_tx_hash" --arg fund "$cover_reserve_topup_tx_hash" \
  --argjson expected "$cover_reserve_expected_json" \
  '{expectations:{expected_cover_claim_payout:7,expected_cover_reserve:$expected},
    tx_hashes:($triggers + {cover_arm:$arm,cover_register_policy:$register,cover_fund_reserve:$fund,cover_route_claim:$claim}),
    view_results:{cover_policy_state:$policy,cover_schedule:$schedule,cover_manager_config:["usdt","vault","oracle",0,3,301,3,10,3],
                  cover_reserve_before:($before|map(tonumber)),cover_reserve:$after}}'
'''


class CoverSmoke(unittest.TestCase):
    def exercise(self, scenario, success=False):
        with tempfile.TemporaryDirectory() as work:
            result = subprocess.run(["zsh", "-f", "-c", FIXTURE], cwd=ROOT, text=True, capture_output=True,
                                    timeout=60, env={"PATH": os.environ["PATH"], "PYTHONDONTWRITEBYTECODE": "1",
                                                     "WORK": work, "SCENARIO": scenario})
            lines = (Path(work) / "events").read_text().splitlines()
            events = [(k, json.loads(v)) for k, v in (line.split(" ", 1) for line in lines)]
            if success:
                self.assertTrue((Path(work) / "retried").exists(), result.stderr)
        self.assertEqual(result.returncode == 0, success, result.stderr + str(events))
        return events, result.stdout

    def test_fractional_funding_and_five_breaches_with_stale_readback(self):
        events, report = self.exercise("stale_policy", success=True)
        self.assertEqual([name for name, _ in events],
                         ["fund_reserve", "register_policy"] + ["record_observation"] * 6 + ["route_claim"])
        self.assertEqual(events[0][1], {"amount": "5.99"})
        self.assertEqual(events[-1][1], {"policy_id": "902"})
        views = json.loads(report, parse_float=Decimal)["view_results"]
        self.assertEqual(views["cover_schedule"]["oracle_slots"], [101, 102, 105, 108, 110, 112])
        self.assertEqual(views["cover_reserve"][0], Decimal("9007199254740993.28"))
        for edit in [".", "del(.tx_hashes.cover_trigger_5)", "del(.tx_hashes.cover_fund_reserve)",
                     ".view_results.cover_reserve[0]=9007199254740993.29",
                     ".view_results.cover_schedule.stale=4", ".view_results.cover_policy_state[11]=0",
                     ".view_results.cover_manager_config[3]=1", ".view_results.cover_manager_config[2]=null",
                     ".expectations.expected_cover_reserve[4]=99"]:
            with self.subTest(edit=edit):
                data = subprocess.check_output(["jq", "-c", edit], input=report, text=True)
                result = subprocess.run(["python3", "-B", TOOL, "evidence"], input=data, text=True, capture_output=True)
                self.assertEqual(result.returncode == 0, edit == ".", result.stderr)

    def test_preflight_failures_precede_any_deposit(self):
        for scenario in ["full", "no_counter", "insufficient", "attempts", "precision", "lag"]:
            with self.subTest(scenario=scenario):
                self.assertEqual(self.exercise(scenario)[0], [])

    def test_failed_readback_stops_writes(self):
        for scenario, last in [("stale_funding", "fund_reserve"), ("wrong_payout", "route_claim")]:
            with self.subTest(scenario=scenario):
                events, _ = self.exercise(scenario)
                self.assertEqual(events[-1][0], last)

    def test_minimum_premium_is_compared_without_rounding(self):
        policy = dict(lower_bound="90", upper_bound="110", payout_amount="10", covered_notional="100",
                      term_slots="100", breach_duration_slots="10", required_observations="3")
        for premium in ("1", "0.9999999999999999999999999999"):
            policy["premium_paid"] = premium
            result = subprocess.run(["python3", "-B", TOOL, "plan", "--policy", json.dumps(policy),
                                     "--terms", '["1","1000","2","500","1","2","1","100"]',
                                     "--reserve", '["9","0","9","0","0"]', "--scale", "28",
                                     "--window", "120", "0", "3", "--prices", "90", "111"],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode == 0, premium == "1", result.stderr)
            if premium == "1":
                self.assertEqual(json.loads(result.stdout)["topup"], "0")

    def test_long_breach_has_enough_block_polls_for_each_gap(self):
        policy = dict(lower_bound="90", upper_bound="110", payout_amount="10", covered_notional="100",
                      term_slots="500", breach_duration_slots="400", required_observations="3", premium_paid="1")
        result = subprocess.check_output(["python3", "-B", TOOL, "plan", "--policy", json.dumps(policy),
                                          "--terms", '["1","1000","2","500","1","2","1","100"]',
                                          "--reserve", '["9","0","9","0","0"]', "--scale", "2",
                                          "--window", "240", "0", "8", "--prices", "90", "111"], text=True)
        attempts = json.loads(result)["wait_attempts"]
        slots = ["101", "102"]
        for _ in range(2):
            progress = subprocess.check_output(["python3", "-B", TOOL, "progress", "--schedule",
                                                "100", "500", "400", "240", "8", "--slots", *slots], text=True)
            due = progress.split()[-1]
            self.assertGreater(attempts, int(due) - int(slots[-1]))
            slots.append(due)
        self.assertEqual(slots[-1], "502")

    def test_spare_attempts_allow_a_block_of_sampling_delay(self):
        slots = ["101", "102"]
        for _ in range(5):
            progress = subprocess.check_output(["python3", "-B", TOOL, "progress", "--schedule",
                                                "100", "300", "240", "120", "5", "--slots", *slots], text=True)
            start, count, elapsed, phase, due = map(int, progress.split())
            self.assertEqual(start, 102)
            if phase == 2:
                break
            self.assertLess(due - int(slots[-1]), 120)
            slots.append(str(due + 1))
        self.assertEqual((phase, count), (2, 4))
        self.assertGreaterEqual(elapsed, 240)

    def test_gap_restarts_only_inside_term_and_may_finish_after_it(self):
        for slots, accepted in [([101, 102, 106, 109, 111], True), ([101, 102, 107, 110, 112], False),
                                ([101, 102, 106, 109, 111, 112], False)]:
            result = subprocess.run(["python3", "-B", TOOL, "progress", "--schedule", "100", "6", "5", "3", "5",
                                     "--slots", *map(str, slots)], text=True, capture_output=True)
            self.assertEqual(result.returncode == 0, accepted, result.stderr)
            if accepted:
                self.assertEqual(result.stdout.strip(), "106 3 5 2 0")


if __name__ == "__main__":
    unittest.main()
