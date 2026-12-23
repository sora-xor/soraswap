"""Exercise portfolio margin deposits, approvals and liquidation without a signer."""

import json
import os
from decimal import Decimal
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
margin_portfolio_margin_contract=margin margin_portfolio_margin_contract_subject=vault
usdt_id=usdt usdt_scale=6 margin_market_id=market margin_account_key=account
margin_collateral_amount=100 margin_exposure_amount=2000 margin_rejected_withdraw_amount=1
margin_risk_weight_bps=8000 margin_liquidation_threshold_bps=1000
health=625
case "$scenario" in
  self_transfer) margin_portfolio_margin_contract_subject=owner ;;
  healthy) margin_exposure_amount=100 ;;
  boundary|approval_drift|health_drift)
    margin_exposure_amount=1250.0000000000000000000000000001
    health=999.9999999999999999999999999999 ;;
esac
fee_asset_definition_id_for_config() {
  if [[ "$scenario" == usdt_fee ]]; then print usdt; else print xor; fi
}
asset_value_for_account() {
  [[ "$1" == fixture && "$2" == usdt#soraswap.universal ]] || return 1
  if [[ "$3" == vault ]]; then
    print 9007199254740993.000001
  elif [[ "$scenario" == short ]]; then
    print 99.999999
  else
    print 100
  fi
}
wait_for_asset_balance() {
  [[ "$1" == fixture && "$2" == usdt#soraswap.universal ]] || return 1
  if [[ -z "${margin_liquidate_account_tx_hash:-}" ]]; then
    [[ "$3" == vault && "$4" == 9007199254741093.000001 && "$scenario" != unfunded ]]
  elif [[ "$3" == vault ]]; then
    [[ "$4" == 9007199254740993.000001 && "$scenario" != retained ]]
  else
    [[ "$3" == owner && "$4" == 100 && "$scenario" != unpaid && "$scenario" != usdt_fee ]]
  fi
}

exec 3>&1
call_contract_and_wait() {
  print -r -- "$3 $4" >&3
  [[ "$1" == fixture && "$2" == margin ]] || return 1
  print "signed_$3"
}
expect_contract_call_rejection() {
  print -r -- "reject_$3 $4" >&3
  [[ "$1" == "PortfolioMargin::MarginError::MarginUnhealthy (13)" && "$2" == margin ]] || return 1
  print -r -- "$1"
}
view() {
  jq -cn --args '{ok:true,result:$ARGS.positional,normalized_result:($ARGS.positional | map(tonumber + 0))}' "$@"
}
submit_contract_view() {
  [[ "$1" == fixture && "$2" == margin && "$4" == 10000 ]] || return 1
  if [[ "$3" == market_state && "$5" == '{"market_id":"market"}' ]]; then
    if [[ -z "${margin_register_market_tx_hash:-}" && "$scenario" != existing_market ]]; then
      view 0 0 0
    elif [[ "$scenario" == wrong_market ]]; then
      view 1 8000 500
    else
      view 1 8000 1000
    fi
    return
  fi
  [[ "$5" == '{"account_key":"account"}' ]] || return 1
  if [[ "$3" == exposure_approval ]]; then
    local approval="$margin_exposure_amount"
    if [[ "$scenario" == approval_drift ]]; then approval=1250; fi
    jq -cn --arg approval "$approval" '{ok:true,result:$approval,normalized_result:($approval|tonumber + 0)}'
  elif [[ "$3" == account_health ]]; then
    if [[ -n "${margin_liquidate_account_tx_hash:-}" || "$scenario" == existing_account ]]; then
      if [[ "$scenario" == not_cleared ]]; then view 1 1 0 10000 1; else view 1 0 0 10000 1; fi
    elif [[ -n "${margin_lock_exposure_tx_hash:-}" ]]; then
      if [[ "$scenario" == health_drift ]]; then health=1000; fi
      view 1 100 "$margin_exposure_amount" "$health" 0
    else
      view 0 0 0 10000 0
    fi
  else
    return 1
  fi
}
'''


class MarginSmokeTests(unittest.TestCase):
    def exercise(self, scenario, success=False, script="source scripts/smoke_margin.sh"):
        result = subprocess.run(
            ["zsh", "-f", "-c", FIXTURE + script, "margin", scenario], cwd=ROOT,
            env={"PATH": os.environ["PATH"], "PYTHONDONTWRITEBYTECODE": "1"},
            capture_output=True, text=True, timeout=30,
        )
        self.assertEqual(result.returncode == 0, success, result.stderr + result.stdout)
        return [line.split(" ", 1) for line in result.stdout.splitlines()]

    def test_public_foundation_checks_health_before_any_mutations(self):
        public = (ROOT / "scripts/smoke_public_mutating.sh").read_text()
        start = public.index('usdt_scale="$(soraswap_asset_scale_for_definition')
        preflight = public[start:public.index("require_unused_dlmm_position() {", start)]
        script = "smoke_scope=foundation\nsoraswap_asset_scale_for_definition() { print 6 }\n" + preflight
        self.exercise("ok", True, script)
        self.exercise("healthy", False, script)

    def test_bad_inputs_and_reused_names_cannot_leave_a_registered_market(self):
        for scenario in ("self_transfer", "healthy", "short", "existing_market", "existing_account"):
            with self.subTest(scenario=scenario):
                self.assertEqual(self.exercise(scenario), [])

    def test_owner_approves_exposure_then_locks_and_liquidates(self):
        calls = self.exercise("ok", True)
        self.assertEqual([method for method, _ in calls], [
            "register_market", "deposit_collateral", "approve_exposure", "lock_exposure",
            "reject_withdraw_collateral", "liquidate_account",
        ])
        self.assertEqual([json.loads(payload) for _, payload in calls], [
            {"market_id": "market", "collateral_asset": "usdt", "collateral_vault": "vault",
             "risk_weight_bps": "8000", "liquidation_threshold_bps": "1000"},
            {"account_key": "account", "market_id": "market", "amount": "100"},
            {"account_key": "account", "market_id": "market", "max_exposure": "2000"},
            {"account_key": "account", "market_id": "market", "exposure_delta": "2000"},
            {"account_key": "account", "amount": "1"}, {"account_key": "account"},
        ])
        self.exercise("usdt_fee", True)

    def test_one_extra_quantum_of_exposure_is_liquidatable_but_drift_stops_the_probe(self):
        script = r'''
source scripts/smoke_margin.sh
proof="$(jq -cn --argjson saved "$margin_proof_json" '
    {view_results:{margin_market_state:$saved.market, margin_exposure_approval:$saved.approval,
                   margin_locked_health:$saved.locked}}')"
python3 scripts/smoke_amounts.py margin-evidence <<<"$proof"
print -r -- "proof $proof"
'''
        evidence = self.exercise("boundary", True, script)[-1][1]
        views = json.loads(evidence, parse_float=Decimal)["view_results"]
        self.assertEqual(views["margin_exposure_approval"], Decimal("1250.0000000000000000000000000001"))
        self.assertEqual(views["margin_locked_health"][3], Decimal("999.9999999999999999999999999999"))
        drift = evidence.replace("999.9999999999999999999999999999", "999.9999999999999999999999999998")
        result = subprocess.run(["python3", "-B", "scripts/smoke_amounts.py", "margin-evidence"],
                                cwd=ROOT, input=drift, text=True, capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("locked margin health", result.stderr)
        for scenario, last_call in (("wrong_market", "register_market"), ("unfunded", "deposit_collateral"),
                                    ("approval_drift", "approve_exposure"), ("health_drift", "lock_exposure"),
                                    ("not_cleared", "liquidate_account"), ("retained", "liquidate_account"),
                                    ("unpaid", "liquidate_account")):
            with self.subTest(scenario=scenario):
                self.assertEqual(self.exercise(scenario)[-1][0], last_call)

    def test_overflow_before_health_and_collateral_cap_is_rejected(self):
        for weight, exposure, label in (("8000", 2**510, "weighted exposure"),
                                        ("0.1", 2**511 - 1, "liquidation amount")):
            result = subprocess.run(
                ["python3", "-B", "scripts/smoke_amounts.py", "margin", "--scale", "0",
                 "--collateral", "100", "--withdraw", "1", "--threshold", "1000",
                 "--risk-weight", weight, "--exposure", str(exposure)],
                cwd=ROOT, capture_output=True, text=True, timeout=10,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(label, result.stderr)


if __name__ == "__main__":
    unittest.main()
