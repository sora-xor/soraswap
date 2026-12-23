"""Check referral registration, payouts and the two smoke report builders offline."""

from decimal import Decimal
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]
RUNNERS = ("smoke_local.sh", "smoke_public_mutating.sh")
FIXTURE = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
config=fixture smoke_scope=full SORASWAP_AUTHORITY=signer SORASWAP_SMOKE_GAS_LIMIT=10000
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1 SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_DELAY_SECS=0
referral_registry_contract=registry vault_account=treasury xor_id=xor
referral_member=child referral_parent_member=parent referral_claim_threshold=3
referral_direct_share_bps=7000 referral_parent_share_bps=3000
referral_accrual_amount=10000000000000001
referral_config_tx_hash="" referral_tiers_tx_hash="" referral_accrue_tx_hash=""
referral_claim_tx_hash="" referral_parent_claim_tx_hash=""
if [[ "$CASE" == same ]]; then referral_member=parent; fi
exec 3>&1
soraswap_prepare_launchpad_smoke() { : }
soraswap_validate_automation_smoke() { : }
soraswap_asset_scale_for_definition() { print 9 }
asset_value_for_account_id() {
  if [[ "$CASE" == short ]]; then print 10000000000000000.999999999
  else print "$referral_accrual_amount"; fi
}
view() {
  # Simulate the lossy normalized numbers returned alongside exact wire text.
  jq -cn --args '{ok:true,result:$ARGS.positional,normalized_result:($ARGS.positional|map(tonumber + 0))}' "$@"
}
submit_contract_view() {
  [[ "$1" == fixture && "$2" == registry && "$4" == 10000 ]] || return 1
  if [[ "$3" == registry_config ]]; then
    print '{"ok":true,"result":["xor","treasury","3","7000","3000"]}'
    return
  fi
  [[ "$3" == mirror_member ]] || return 1
  local name="$(jq -er '.member' <<<"$5")" bound=0
  if [[ -z "$referral_accrue_tx_hash" ]]; then
    if [[ "$name" == "$CASE" || ( "$name" == child && "$CASE" == taken_later && "$STAGE" == bind ) ]]; then
      bound=1
    fi
    view "$bound" 3 7000 3000 0 0 0 0 0 0 0 0 0
    return
  fi
  [[ "$name" == child ]] || return 1
  local direct=7000000000000000.7 remainder=3000000000000000.3
  if [[ "$CASE" == wrong_credit ]]; then direct=7000000000000000.700000001; fi
  local child_fields=("$direct" "$direct" 0 0) parent_fields=("$remainder" "$remainder" 0 0)
  if [[ -n "$referral_claim_tx_hash" ]]; then
    child_fields=(0 "$direct" "$direct" 1)
    if [[ "$CASE" == wrong_claim ]]; then child_fields[3]=7000000000000000.699999999; fi
  fi
  if [[ -n "$referral_parent_claim_tx_hash" ]]; then parent_fields=(0 "$remainder" "$remainder" 1); fi
  view 1 3 7000 3000 "${child_fields[@]}" 1 "${parent_fields[@]}"
}
call_contract_and_wait() {
  [[ "$1" == fixture && "$2" == registry ]] || return 1
  print -ru3 -- "$3 $4"
  case "$3" in
    bind_member) printf '%064x\n' 11 ;;
    bind_member_with_parent) printf '%064x\n' 12 ;;
    accrue) printf '%064x\n' 13 ;;
    claim) if [[ "$4" == '{"member":"child"}' ]]; then printf '%064x\n' 14; else printf '%064x\n' 15; fi ;;
    *) return 1 ;;
  esac
}
STAGE=preflight
'''


def runner_fragment(name):
    source = (ROOT / "scripts" / name).read_text()
    start = source.index('reward_asset_scale="$(soraswap_asset_scale_for_definition')
    end = source.index("\nfi\n", source.index("soraswap_check_referral_members", start))
    preflight = source[start:end + 4]
    flow = source[source.index("soraswap_run_referral_smoke\n"):source.index('source "$SORASWAP_ROOT/scripts/smoke_farm.sh"')]
    # Execute only the referral arguments and expressions of each report.
    report = source[source.index("  --argjson expected_launchpad_activation_value "):].splitlines()
    args = "\n".join(line for line in report if line.startswith(
        ("  --argjson expected_referral_", "  --arg referral_", "  --argjson referral_mirror_result ")))
    expectations = "\n".join(line for line in report if line.startswith("      expected_referral_")).rstrip(",")
    hashes = "\n".join(line for line in report if line.startswith("      referral_") and "nullable_tx" in line).rstrip(",")
    view, = [line.rstrip(",") for line in report if line.startswith("      referral_mirror_member:")]
    return (FIXTURE + preflight + "STAGE=bind\n" + flow + "soraswap_assert_referral_settlement\n"
            + 'jq -cn --argjson decoded "$referral_decoded_json" ' + args + "\n"
            + "'def nullable_tx: if . == \"\" then null else . end; "
            + "{expectations:{" + expectations + "},tx_hashes:{" + hashes
            + "},view_results:{" + view + "},decoded_state_ints:$decoded}'")


def validate(raw):
    return subprocess.run([sys.executable, "-B", ROOT / "scripts/smoke_referral.py"],
                          input=raw, text=True, capture_output=True, timeout=20)


class ReferralSmokeTests(unittest.TestCase):
    def exercise(self, runner, case, *, success=False):
        result = subprocess.run(["zsh", "-f", "-c", runner_fragment(runner)], cwd=ROOT, text=True,
                                capture_output=True, timeout=30,
                                env={"PATH": os.environ["PATH"], "CASE": case, "PYTHONDONTWRITEBYTECODE": "1"})
        self.assertEqual(result.returncode == 0, success, result.stderr + result.stdout)
        lines = result.stdout.splitlines()
        report = lines.pop() if success else None
        return [(key, json.loads(body)) for key, body in (line.split(" ", 1) for line in lines)], report

    def test_both_runners_retain_exact_rewards_in_claims_and_reports(self):
        for runner in RUNNERS:
            with self.subTest(runner=runner):
                events, raw = self.exercise(runner, "normal", success=True)
                self.assertEqual(events, [
                    ("bind_member", {"member": "parent"}),
                    ("bind_member_with_parent", {"member": "child", "parent_member": "parent"}),
                    ("accrue", {"member": "child", "amount": "10000000000000001"}),
                    ("claim", {"member": "child"}), ("claim", {"member": "parent"}),
                ])
                report = json.loads(raw, parse_float=Decimal)
                child, parent = Decimal("7000000000000000.7"), Decimal("3000000000000000.3")
                self.assertEqual(report["view_results"]["referral_mirror_member"],
                                 [1, 3, 7000, 3000, 0, child, child, 1, 1, 0, parent, parent, 1])
                self.assertEqual(report["decoded_state_ints"]["soraswap_referral_total_claimed"], child)
                self.assertEqual(report["decoded_state_ints"]["soraswap_referral_parent_total_claimed"], parent)
                check = validate(raw)
                self.assertEqual(check.returncode, 0, check.stderr)

    def test_same_occupied_or_unfunded_members_never_consume_a_name(self):
        for case in ("same", "parent", "child", "taken_later", "short"):
            with self.subTest(case=case):
                self.assertEqual(self.exercise(RUNNERS[0], case)[0], [])

    def test_one_unit_credit_or_claim_mismatch_stops_further_claims(self):
        for case, last in (("wrong_credit", "accrue"), ("wrong_claim", "claim")):
            events, _ = self.exercise(RUNNERS[1], case)
            self.assertEqual(events[-1][0], last)
            self.assertEqual(events[-1][1]["member"], "child")

    def test_report_recomputes_the_split_and_requires_distinct_claims(self):
        _, raw = self.exercise(RUNNERS[0], "normal", success=True)
        for edit in (".expectations.expected_referral_asset_scale=0",
                     ".expectations.expected_referral_accrual+=1", ".view_results.referral_mirror_member[1]=4000000000000000",
                     ".view_results.referral_mirror_member[11]=3000000000000000.300000001",
                     ".view_results.referral_mirror_member[7]=true", ".tx_hashes.referral_claim=null",
                     ".tx_hashes.referral_parent_claim=(.tx_hashes.referral_claim | ascii_upcase)"):
            with self.subTest(edit=edit):
                altered = subprocess.check_output(["jq", "-c", edit], text=True, input=raw)
                self.assertNotEqual(validate(altered).returncode, 0)


if __name__ == "__main__":
    unittest.main()
