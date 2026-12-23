"""Exercise the shared operator smoke without a ledger or signer."""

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
config=fixture scenario="$1" SORASWAP_AUTHORITY=owner SORASWAP_SMOKE_GAS_LIMIT=10000
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1
operators_registry_contract=registry operators_registry_contract_subject=custody
reward_asset_scale=9 xor_id=xor operator_service=solver operator_unregistered_service=missing
operator_min_bond=9007199254740993.000000001 operator_bond_amount=9007199254740993.000000002
operator_heartbeat_slot=11 operator_health_bps=8000
case "$scenario" in
  precision) operator_bond_amount=9007199254740993.0000000021 ;;
  below_minimum) operator_min_bond=9007199254740993.000000003 ;;
  unhealthy) operator_health_bps=4999.9999999999999999999999999999 ;;
  excessive_health) operator_health_bps=10000.0000000000000000000000000001 ;;
  future) operator_heartbeat_slot=101 ;;
  self_transfer) operators_registry_contract_subject=owner ;;
esac

# Keep a trace even when the runner captures stdout in a command substitution.
exec 3>&1
expect_contract_call_rejection() {
  print -r -- "reject_$3 $4" >&3
  [[ "$1" == "OperatorRegistry::OperatorError::OperatorMissing (1)" && "$2" == registry ]] || return 1
  print -r -- "$1"
}
call_contract_and_wait() {
  print -r -- "$3 $4" >&3
  [[ "$1" == fixture && "$2" == registry ]] || return 1
  print "signed_$3"
}
soraswap_current_block_height() { print 100 }
view() {
  jq -cn --args '{ok:true,result:$ARGS.positional,normalized_result:($ARGS.positional | map(tonumber + 0))}' "$@"
}
submit_contract_view() {
  [[ "$1" == fixture && "$2" == registry && "$3" == operator_state && "$4" == 10000 ]] || return 1
  local service bonded="$operator_bond_amount" health="$operator_health_bps" fees=0 jailed=0
  service="$(jq -er '.service' <<<"$5")" || return 1
  if [[ "$service" == solver && -n "${operator_claim_fees_tx_hash:-}" ]]; then
    case "$scenario" in
      bond_drift) bonded=9007199254740993.000000003 ;;
      health_drift) health=8000.0000000000000000000000000001 ;;
      unclaimed) fees=1 ;;
      jailed) jailed=1 ;;
    esac
    view 1 "$operator_min_bond" "$bonded" "$health" "$operator_heartbeat_slot" "$fees" "$jailed"
  elif [[ "$service" == solver && "$scenario" == existing || "$service" == missing && "$scenario" == registered_probe ]]; then
    view 1 100 0 10000 0 0 1
  elif [[ "$service" == solver || "$service" == missing ]]; then
    view 0 0 0 0 0 0 0
  else
    return 1
  fi
}
source scripts/smoke_operator.sh
'''


class OperatorSmokeTests(unittest.TestCase):
    def exercise(self, scenario, success=False):
        result = subprocess.run(["zsh", "-f", "-c", FIXTURE, "operator", scenario], cwd=ROOT,
                                env={"PATH": os.environ["PATH"]}, text=True, capture_output=True, timeout=25)
        self.assertEqual(result.returncode == 0, success, result.stderr + result.stdout)
        return result.stdout.splitlines()

    def test_preflight_stops_before_any_call_including_the_negative_probe(self):
        for scenario in ("existing", "registered_probe", "precision", "below_minimum",
                         "unhealthy", "excessive_health", "future", "self_transfer"):
            with self.subTest(scenario=scenario):
                self.assertEqual(self.exercise(scenario), [])

    def test_missing_service_probe_then_exact_bond_heartbeat_and_fee_claim(self):
        calls = [line.split(" ", 1) for line in self.exercise("ok", True)]
        self.assertEqual([method for method, _ in calls], [
            "reject_heartbeat", "register_operator", "bond", "heartbeat", "accrue_fees", "claim_fees",
        ])
        self.assertEqual([json.loads(payload) for _, payload in calls], [
            # Slot zero keeps the negative probe inert even if a racing registration wins.
            {"service": "missing", "slot": "0", "health_bps": "8000"},
            {"service": "solver", "operator_owner": "owner", "bond_asset": "xor", "fee_asset": "xor",
             "bond_vault": "custody", "fee_vault": "custody", "min_bond": "9007199254740993.000000001"},
            {"service": "solver", "amount": "9007199254740993.000000002"},
            {"service": "solver", "slot": "11", "health_bps": "8000"},
            {"service": "solver", "amount": "1"},
            {"service": "solver"},
        ])

    def test_post_claim_checks_wire_precision_and_cleared_fees(self):
        for scenario in ("bond_drift", "health_drift", "unclaimed", "jailed"):
            with self.subTest(scenario=scenario):
                calls = self.exercise(scenario)
                self.assertTrue(calls and calls[-1].startswith("claim_fees "), calls)


if __name__ == "__main__":
    unittest.main()
