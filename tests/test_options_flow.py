"""Exercise both smoke option trades against an offline, advancing factory."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
FIXTURE = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
config=fixture smoke_scope=full SORASWAP_AUTHORITY=signer SORASWAP_SMOKE_GAS_LIMIT=10000
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1 SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_DELAY_SECS=0
SORASWAP_ACTIVE_ORACLE_ACCOUNT=oracle SORASWAP_ORACLE_SLOT_LAG=0
options_factory_contract=factory options_factory_contract_subject=custody usdt_scale=6 usdt_id=usdt
options_shout_tenor_slots=40 options_outperformance_tenor_slots=40
options_shout_strike_bps=10200 options_outperformance_strike_bps=10000
options_shout_base_premium_bps=450 options_outperformance_base_premium_bps=600
options_shout_max_notional=30000 options_outperformance_max_notional=20000
options_shout_notional=200 options_outperformance_notional=50
options_collateral_multiplier_bps=10000
options_factory_bump_activate_bps=8000 options_factory_bump_deactivate_bps=6000
options_factory_pause_threshold_bps=9500 options_factory_bump_percent_bps=1500
options_shout_record_mark_bps=10800 options_shout_exercise_mark_bps=10600
options_outperformance_final_mark_bps=1200 options_outperformance_final_quote_mark_bps=200
# Values sampled earlier in the runner are stale by the time options start.
options_shout_position_id=1 options_outperformance_position_id=2
options_shout_expiry_slot=70 options_outperformance_expiry_slot=80

# Keep state across the shell's command substitutions.
exec 3>"$WORK/events"
print 100 > "$WORK/height"
print 40 > "$WORK/next"
soraswap_current_block_height() { cat "$WORK/height" }
soraswap_wait_for_block_height_at_least() {
  [[ "$1" == fixture && "$3" == 'options outperformance expiry' ]] || return 1
  print -r -- "wait $2" >&3
  print -r -- "$2" > "$WORK/height"
}
view() {
  jq -cn --args '{ok:true,result:$ARGS.positional,
    normalized_result:($ARGS.positional | map(tonumber? // .))}' "$@"
}
submit_contract_view() {
  [[ "$1" == fixture && "$2" == factory && "$4" == 10000 ]] || return 1
  local next="$(<"$WORK/next")" id writer=signer free expiry maximum premium strike
  case "$3" in
    factory_config)
      print -r -- "config $next" >&3
      view usdt custody oracle 0 "$next" 213 5 8 0
      return ;;
    treasury_state)
      [[ ! -s "$WORK/expiry1" && ! -s "$WORK/expiry2" ]] || return 1
      view 9007199254741041.28 0 0 0 0
      return ;;
    position_state)
      id="$(jq -er '.position_id' <<<"$5")" || return 1
      print -r -- "position $id" >&3
      if [[ "$id" == 41 && "$next" == 42 ]]; then
        view 1 1 1 200 9 200 1 0 0
      elif [[ "$id" == 49 && "$next" == 50 ]]; then
        premium=3
        if [[ "$SCENARIO" == mismatch ]]; then premium=3.000001; fi
        view 1 2 2 50 "$premium" 50 1 0 0
      else
        return 1
      fi
      return ;;
  esac
  id="$(jq -er '.series_id' <<<"$5")" || return 1
  case "$id" in
    1) maximum=30000 premium=450 strike=10200 expiry=70 free=9007199254740993.29 ;;
    2) maximum=20000 premium=600 strike=10000 expiry=80 free=47.99
       if [[ "$SCENARIO" == foreign ]]; then writer=other; fi ;;
    *) return 1 ;;
  esac
  case "$3" in
    series_state) view 1 "$id" "$maximum" "$premium" 10000 0 0 9500 1500 0 ;;
    series_guard) view 8000 6000 9500 1500 0 ;;
    series_terms)
      if [[ -s "$WORK/expiry$id" ]]; then expiry="$(<"$WORK/expiry$id")"; fi
      view "$expiry" "$strike" ;;
    series_collateral)
      if [[ -s "$WORK/expiry$id" ]]; then view 1 0 custody 0 0
      else view 2 1 "$writer" "$free" 0; fi ;;
    *) return 1 ;;
  esac
}
write_tx() {
  print -r -- "$3 $4" >&3
  [[ "$1" == fixture && "$2" == factory ]] || return 1
  local id height="$(<"$WORK/height")" next="$(<"$WORK/next")"
  case "$3" in
    sync_series)
      id="$(jq -er '.series_id' <<<"$4")" || return 1
      jq -er '.expiry_slot' <<<"$4" > "$WORK/expiry$id" || return 1 ;;
    # Simulate other purchases while the runner waits for each deposit.
    fund_series_collateral)
      if [[ "$next" == 40 ]]; then print 41; else print 49; fi > "$WORK/next" ;;
    buy_*) print $((next+1)) > "$WORK/next" ;;
  esac
  print $((height+1)) > "$WORK/height"
  print -r -- "tx-$height"
}
call_contract_and_wait() {
  [[ "$3" != publish_shout_mark && "$3" != settle_outperformance_series ]] || return 1
  write_tx "$@"
}
soraswap_call_contract_as_oracle_and_wait() {
  [[ "$3" == publish_shout_mark || "$3" == settle_outperformance_series ]] || return 1
  write_tx "$@"
}
soraswap_quote_smoke_options
source scripts/smoke_options.sh
print -r -- "$options_shout_expiry_slot $options_shout_renew_tx_hash $options_shout_free_before_renewal $options_shout_free_after_renewal"
print -r -- "$options_outperformance_expiry_slot $options_outperformance_renew_tx_hash $options_outperformance_free_before_renewal $options_outperformance_free_after_renewal"
soraswap_options_expected_treasury "$options_factory_treasury_before_result" \
  --writer-balances "$options_shout_free_before_renewal" "$options_shout_free_after_renewal" \
  "$options_outperformance_free_before_renewal" "$options_outperformance_free_after_renewal"
'''


class OptionsFlowTests(unittest.TestCase):
    def exercise(self, scenario="normal"):
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                ["zsh", "-f", "-c", FIXTURE], cwd=ROOT, capture_output=True, text=True, timeout=40,
                env={"PATH": os.environ["PATH"], "PYTHONDONTWRITEBYTECODE": "1",
                     "SCENARIO": scenario, "WORK": directory},
            )
            events = [line.split(" ", 1) for line in (Path(directory) / "events").read_text().splitlines()]
        self.assertEqual(result.returncode == 0, scenario == "normal", result.stderr + str(events))
        return [(name, json.loads(payload)) for name, payload in events], result

    def test_both_rounds_renew_before_funding_and_use_live_ids_and_expiry(self):
        events, result = self.exercise()
        shout, outperformance, treasury = result.stdout.splitlines()
        self.assertEqual(shout, "140 tx-100 9007199254740993.29 0")
        self.assertEqual(outperformance, "146 tx-106 47.99 0")
        self.assertEqual(json.loads(treasury), ["245", "0", "0", "12", "17"])
        self.assertEqual([name for name, _ in events], [
            "config", "sync_series", "fund_series_collateral", "config", "buy_shout", "position",
            "publish_shout_mark", "publish_shout_mark", "exercise_shout_position",
            "sync_series", "fund_series_collateral", "config", "buy_outperformance", "position",
            "wait", "settle_outperformance_series", "exercise_outperformance_position",
        ])

        def calls(name):
            return [payload for method, payload in events if name == method]

        self.assertEqual(calls("config"), [40, 41, 49])
        self.assertEqual(calls("fund_series_collateral"), [
            {"series_id": "1", "amount": "200"}, {"series_id": "2", "amount": "50"}])
        self.assertEqual(calls("buy_shout"), [{"series_id": "1", "notional": "200"}])
        self.assertEqual(calls("buy_outperformance"), [{"series_id": "2", "notional": "50"}])
        self.assertEqual(calls("position"), [41, 49])
        self.assertEqual([(p["position_id"], p["mark_price_bps"], p["oracle_slot"])
                          for p in calls("publish_shout_mark")], [("41", "10800", "103"), ("41", "10600", "104")])
        self.assertEqual(calls("exercise_shout_position"), [{"position_id": "41"}])
        self.assertEqual(calls("wait"), [146])
        self.assertEqual(calls("settle_outperformance_series")[0]["oracle_slot"], "146")
        self.assertEqual(calls("exercise_outperformance_position"), [{"position_id": "49"}])

    def test_foreign_second_writer_blocks_even_first_renewal(self):
        events, result = self.exercise("foreign")
        self.assertIn("another writer", result.stderr)
        self.assertEqual([name for name, _ in events if name != "config"], [])

    def test_mismatched_position_blocks_wait_and_settlement(self):
        events, _ = self.exercise("mismatch")
        self.assertEqual(events[-1], ("position", 49))


if __name__ == "__main__":
    unittest.main()
