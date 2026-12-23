"""Exercise the controller and holder path without a network or signer."""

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
config=fixture scenario="$1" SORASWAP_AUTHORITY=signer SORASWAP_SMOKE_GAS_LIMIT=10000
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1
usdt_id=usdt n3x_id=n3x usdt_scale=2 rwa_market_contract=rwa
rwa_market_id=market rwa_redemption_id=redemption
rwa_initial_nav_per_share=1 rwa_report_nav_per_share=1.239
rwa_initial_total_shares=1000 rwa_report_total_shares=9007199254740993.1 rwa_redeem_shares=0.2
case "$scenario" in
  dust) rwa_report_nav_per_share=0.049 ;;
  precision) rwa_redeem_shares=0.201 ;;
  oversubscribed) rwa_report_total_shares=0.1999999999999999999999999999 ;;
  overflow) rwa_report_nav_per_share=1${(l:100::0:):-0} rwa_report_total_shares="$rwa_report_nav_per_share" rwa_redeem_shares="$rwa_report_total_shares" ;;
esac
exec 3>&1
soraswap_asset_scale_for_definition() { [[ "$2" == n3x ]] && print 2 }
asset_value_for_account_id() {
  [[ "$3" == signer ]] || return 1
  case "$2:$scenario" in
    n3x:short_shares) print 0.19 ;;
    usdt:short_payout) print 0.23 ;;
    n3x:*) print 0.2 ;;
    usdt:*) print 0.24 ;;
    *) return 1 ;;
  esac
}
wait_for_asset_balance() {
  [[ "$2" == n3x#soraswap.universal && "$3" == signer && "$4" == 0.2 && "$scenario" != missing_shares ]]
}
view() { jq -cn --args '{ok:true,result:$ARGS.positional,normalized_result:($ARGS.positional|map(tonumber))}' "$@"; }
submit_contract_view() {
  local active="${rwa_settle_redemption_tx_hash:-}"
  case "$3" in
    rwa_market_state)
      [[ "$5" == '{"market_id":"market"}' ]] || return 1
      if [[ "$scenario" == market_used ]]; then view 1 2 3 1
      elif [[ -z "$active" ]]; then view 0 0 0 0
      elif [[ "$scenario" == supply_drift ]]; then view 1 1.239 9007199254740992.91 1
      else view 1 1.239 9007199254740992.9 1; fi ;;
    redemption_state)
      [[ "$5" == '{"redemption_id":"redemption"}' ]] || return 1
      if [[ "$scenario" == request_used ]]; then view 1 1 1 3
      elif [[ -z "$active" ]]; then view 0 0 0 0
      elif [[ "$scenario" == open ]]; then view 1 0.2 0.24 1
      elif [[ "$scenario" == wrong_payout ]]; then view 1 0.2 0.25 2
      else view 1 0.2 0.24 2; fi ;;
    redemption_terms)
      if [[ "$scenario" == wrong_nav ]]; then view 1.238 0.24 9000
      elif [[ "$scenario" == no_deadline ]]; then view 1.239 0.24 0
      else view 1.239 0.24 9000; fi ;;
    *) return 1 ;;
  esac
}
call_contract_and_wait() { print -r -- "$3 $4" >&3; print tx }
expect_contract_call_rejection() {
  [[ "$1" == "RwaMarket::RwaError::MarketAlreadyExists (3)" ]] || return 1
  print -r -- "rejected_$3 $4" >&3
  print -r -- "$1"
}
soraswap_prepare_rwa_smoke
source scripts/smoke_rwa.sh
'''


class RwaSmokeTests(unittest.TestCase):
    def exercise(self, scenario, success=False):
        result = subprocess.run(["zsh", "-f", "-c", FIXTURE, "rwa-smoke", scenario], cwd=ROOT,
                                env={"PATH": os.environ["PATH"]}, text=True, capture_output=True, timeout=20)
        self.assertEqual(result.returncode == 0, success, result.stderr + result.stdout)
        return [line.split(" ", 1) for line in result.stdout.splitlines()]

    def test_preflight_stops_before_lot_issuance(self):
        for case in ("dust", "precision", "oversubscribed", "overflow", "short_shares",
                     "short_payout", "market_used", "request_used"):
            with self.subTest(case=case):
                self.assertEqual(self.exercise(case), [])

    def test_settles_at_floored_payout_and_checks_exact_supply(self):
        calls = self.exercise("ok", True)
        self.assertEqual([name for name, _ in calls], ["issue_lot", "rejected_issue_lot", "report_nav",
                                                        "request_redemption", "settle_redemption"])
        self.assertEqual(calls[0][1], calls[1][1])
        self.assertEqual(json.loads(calls[2][1])["total_shares"], "9007199254740993.1")
        self.assertEqual(json.loads(calls[3][1]), {"market_id": "market", "redemption_id": "redemption",
                                                   "shares": "0.2", "min_payout": "0.24"})
        self.assertEqual(json.loads(calls[4][1]), {"redemption_id": "redemption"})

    def test_market_total_alone_cannot_prove_redemption(self):
        for case in ("open", "wrong_payout", "wrong_nav", "no_deadline", "supply_drift", "missing_shares"):
            with self.subTest(case=case):
                self.assertEqual(self.exercise(case)[-1][0], "settle_redemption")

    def test_release_guard_binds_redemption_to_mode_and_distinct_transactions(self):
        hashes = {key: f"{index:064x}" for index, key in enumerate(
            ("rwa_issue_lot", "rwa_report_nav", "rwa_request_redemption", "rwa_settle_redemption"), 10)}
        views = {"rwa_market_state": [1, 105, 800, 1], "rwa_redemption_state": [1, 100, 10500, 2],
                 "rwa_redemption_terms": [105, 10500, 7300]}

        def accepts(enabled, tx, state):
            result = subprocess.run(["zsh", "-f", "-c", "source scripts/release_phase_guards.sh\n"
                                     'release_smoke_rwa_valid "$1"', "check", json.dumps(enabled)],
                                    input=json.dumps({"tx_hashes": tx, "view_results": state}),
                                    cwd=ROOT, text=True, capture_output=True, timeout=10)
            return result.returncode == 0

        self.assertTrue(accepts(True, hashes, views))
        for key, value in (("rwa_redemption_terms", None), ("rwa_redemption_terms", [105, 10500, 0]),
                           ("rwa_redemption_state", [1, 100, 10500, 1]), ("rwa_redemption_state", [1, 100, 1, 2])):
            self.assertFalse(accepts(True, hashes, {**views, key: value}))
        self.assertFalse(accepts(True, {**hashes, "intent_open": hashes["rwa_settle_redemption"].upper()}, views))
        self.assertFalse(accepts(True, {**hashes, "rwa_issue_lot": hashes["rwa_report_nav"]}, views))
        skipped = {"rwa_market_state": [0, 0, 0, 0]}
        self.assertTrue(accepts(False, {}, skipped))
        self.assertFalse(accepts(False, {"rwa_issue_lot": "bad"}, skipped))
        self.assertFalse(accepts(False, {}, {**views, **skipped}))


if __name__ == "__main__":
    unittest.main()
