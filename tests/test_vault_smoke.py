"""Run the vault smoke against wire-format views without signing anything."""

from decimal import Decimal, localcontext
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
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1
SORASWAP_AUTHORITY=signer config=fixture public_env=fixture
vaults_manager_contract=manager vaults_manager_contract_subject=custody
vault_smoke_id=launch vault_redeem_request_id=request
vault_rejected_id=duplicate_vault vault_minting_rejected_id=bad_share
n3x_id=n3x vn3x_id=vn3x usdt_id=usdt
vault_deposit_amount="$1" vault_redeem_shares="$2" before="$3" after="$4" scenario="$5"
n3x_scale=28
if [[ "$scenario" == coarse_underlying ]]; then n3x_scale=1; fi
if [[ "$scenario" == self_transfer ]]; then SORASWAP_AUTHORITY=custody; fi
soraswap_asset_scale_for_definition() {
  [[ "$2" == vn3x ]] || return 1
  if [[ "$scenario" == coarse_share ]]; then print 1; else print 28; fi
}
submit_contract_view() {
  local result
  [[ "$2" == manager ]] || return 1
  case "$3" in
    vault_state)
      local value="$before"
      if [[ -n "${vault_claim_redeem_tx_hash:-}" ]]; then
        value="$after"
      elif [[ -n "${vault_request_redeem_tx_hash:-}" ]]; then
        value="$REQUESTED"
        if [[ "$scenario" == wrong_burn ]]; then value="$FUNDED"; fi
      elif [[ -n "${vault_deposit_tx_hash:-}" && "$scenario" != missing_deposit ]]; then
        value="$FUNDED"
      fi
      local shares="$value" async=1
      if [[ "$scenario" == unequal ]]; then shares=7; fi
      if [[ "$scenario" == synchronous ]]; then async=0; fi
      result='["1","1","'"$async"'","'"$value"'","'"$shares"'"]' ;;
    vault_binding)
      result='["n3x","vn3x","custody"]'
      if [[ "$scenario" == wrong_custody ]]; then result='["n3x","vn3x","elsewhere"]'; fi ;;
    vault_pending_assets)
      result="\"$PENDING\""
      if [[ -n "${vault_claim_redeem_tx_hash:-}" ]]; then
        if [[ "$scenario" == drift ]]; then result='"4"'; fi
      elif [[ -n "${vault_request_redeem_tx_hash:-}" && "$scenario" != missing_reserve ]]; then
        result="\"$RESERVED\""
      fi ;;
    request_state)
      [[ "$5" == '{"request_id":"request"}' ]] || return 1
      result='["0","0","0"]'
      if [[ -n "${vault_request_redeem_tx_hash:-}" ]]; then
        result='["1","'"$vault_redeem_shares"'","3"]'
        if [[ "$scenario" == synchronous ]]; then result='["1","'"$vault_redeem_shares"'","1"]'; fi
        if [[ "$scenario" == premature ]]; then result='["1","'"$vault_redeem_shares"'","2"]'; fi
        if [[ "$scenario" == wrong_shares ]]; then result='["1","10.0000000000000000000000000001","1"]'; fi
      fi
      if [[ -n "${vault_claim_redeem_tx_hash:-}" && "$scenario" != unclaimed || "$scenario" == reused ]]; then
        result='["1","'"$vault_redeem_shares"'","2"]'
      fi ;;
    request_claim_slot) result='"19"' ;;
    *) return 1 ;;
  esac
  jq -cn --argjson result "$result" '{ok:true,result:$result,normalized_result:($result|walk((tonumber? | . + 0) // .))}'
}
expect_contract_call_rejection() { [[ "$3" == register_vault ]] && print rejected }
call_contract_and_wait() {
  print -u2 "submit $3"
  case "$3" in
    deposit) [[ "$4" == '{"vault_id":"launch","amount":"'"$vault_deposit_amount"'"}' ]] || return 1 ;;
    request_redeem)
      [[ "$4" == '{"vault_id":"launch","request_id":"request","shares":"'"$vault_redeem_shares"'"}' ]] || return 1
      [[ "$scenario" != reused ]] || return 1 ;;
    claim_redeem) [[ "$4" == '{"request_id":"request"}' ]] || return 1 ;;
    *) return 1 ;;
  esac
  print "hash_$3"
}
soraswap_wait_for_block_height_at_least() { [[ "$2" == 19 ]] && print -u2 "wait $2" }
source scripts/smoke_vault.sh
jq -cn --argjson before "$(soraswap_numeric_tuple_json "$vault_state_before_view_json")" \
  --argjson state "$(soraswap_numeric_tuple_json "$vault_state_view_json")" \
  --argjson pending "$(jq -c '.result|tonumber' <<<"$vault_pending_assets_view_json")" \
  --argjson redemption "$vault_redemption_json" \
  '{view_results:{vault_state_before:$before, vault_state:$state, vault_pending_assets:$pending,
                  vault_redemption:$redemption}, expectations:{expected_vault_state:$state}}'
'''


class VaultSmokeTests(unittest.TestCase):
    def run_vault(self, scenario="ok", deposit="25", shares="10", before="1", after="16"):
        pending = str(2**511 - 1) if scenario == "pending_overflow" else "4.0000000000000000000000000001"
        with localcontext() as context:
            context.prec = 200
            funded = Decimal(before) + Decimal(deposit)
            env = {"PATH": os.environ["PATH"], "PYTHONDONTWRITEBYTECODE": "1",
                   "FUNDED": format(funded.normalize(), "f"),
                   "REQUESTED": format((funded - Decimal(shares)).normalize(), "f"),
                   "PENDING": pending, "RESERVED": format((Decimal(pending) + Decimal(shares)).normalize(), "f")}
        return subprocess.run(["zsh", "-f", "-c", FIXTURE, "vault", deposit, shares, before, after, scenario],
                              cwd=ROOT, env=env, capture_output=True, text=True, timeout=30)

    def test_exact_deposit_and_claim_with_existing_pending_balance(self):
        for amounts in [
            ("0.4", "0.2", "0.1", "0.3"),
            ("25", "10", "9007199254740992.0000000000000000000000000001",
             "9007199254741007.0000000000000000000000000001"),
            ("1", "1", "0", "0"),
        ]:
            with self.subTest(amounts=amounts):
                result = self.run_vault("ok", *amounts)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stderr.splitlines(),
                                 ["submit deposit", "submit request_redeem", "wait 19", "submit claim_redeem"])

    def test_invalid_redemption_stops_before_deposit(self):
        for scenario, deposit, shares, error in [
            ("reused", "25", "10", "request"),
            ("wrong_custody", "25", "10", "custody"),
            ("coarse_underlying", "1", "0.01", "scale"),
            ("coarse_share", "1.01", "1", "scale"),
            ("ok", "1", "1.0000000000000000000000000001", "shares"),
            ("unequal", "25", "10", "one-for-one"),
            ("pending_overflow", "25", "10", "pending"),
            ("self_transfer", "25", "10", "custody"),
        ]:
            with self.subTest(scenario=scenario):
                result = self.run_vault(scenario, deposit, shares)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(error, result.stderr)
                self.assertNotIn("submit deposit", result.stderr)

    def test_missing_deposit_or_invalid_request_stops_before_the_next_call(self):
        for scenario in ("missing_deposit", "wrong_burn", "wrong_shares", "premature", "missing_reserve"):
            with self.subTest(scenario=scenario):
                result = self.run_vault(scenario)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("submit deposit", result.stderr)
                self.assertNotIn("submit claim_redeem", result.stderr)
                if scenario == "missing_deposit":
                    self.assertNotIn("submit request_redeem", result.stderr)

    def test_exact_state_pending_assets_and_claim_status_are_all_checked(self):
        for scenario, after in [("ok", "16.0000000000000000000000000001"), ("drift", "16"), ("unclaimed", "16")]:
            with self.subTest(scenario=scenario):
                result = self.run_vault(scenario, after=after)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("submit claim_redeem", result.stderr)

    def test_release_checks_the_exact_burn_reserve_and_claim(self):
        def check(report):
            return subprocess.run([sys.executable, "-B", "scripts/smoke_vault.py", "evidence"], cwd=ROOT,
                                  input=report, capture_output=True, text=True, timeout=15)

        # Both an open request and one marked ready by a trigger are claimable.
        for scenario, deposit, shares in [
            ("synchronous", "25", "10"),
            ("ok", "25.0000000000000000000000000001", "10.0000000000000000000000000001"),
        ]:
            result = self.run_vault(scenario, deposit, shares)
            self.assertEqual(result.returncode, 0, result.stderr)
            report = result.stdout
            valid = check(report)
            self.assertEqual(valid.returncode, 0, valid.stderr)
            redemption = json.loads(report)["view_results"]["vault_redemption"]
            self.assertEqual(redemption["request"], ["1", shares, "1" if scenario == "synchronous" else "3"])
            self.assertEqual(redemption["claimed_request"], ["1", shares, "2"])
        for change in [
            'del(.view_results.vault_redemption)',
            '.view_results.vault_redemption.funded_state[4] = "26"',
            '.view_results.vault_redemption.requested_state[3] = "17"',
            '.view_results.vault_redemption.pending_requested = "14.0000000000000000000000000001"',
            '.view_results.vault_redemption.request[2] = "2"',
            '.view_results.vault_redemption.claimed_request[1] = "10"',
            '.view_results.vault_redemption.claim_slot = "18446744073709551616"',
            '.view_results.vault_pending_assets = 4',
            '.view_results.vault_state_before[4] = true',
            '.view_results.vault_state[3] = 16.0000000000000000000000000001',
            '.expectations.expected_vault_state[4] = 17',
        ]:
            with self.subTest(change=change):
                invalid = subprocess.check_output(["jq", "-c", change], text=True, input=report)
                self.assertNotEqual(check(invalid).returncode, 0)


if __name__ == "__main__":
    unittest.main()
