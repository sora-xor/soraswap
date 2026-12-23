"""Exercise the conditional escrow trigger path without a ledger or signer."""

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
config=fixture scenario="$1" SORASWAP_AUTHORITY=owner SORASWAP_SMOKE_GAS_LIMIT=10000
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1 SORASWAP_TRIGGER_COMPLETION_CAPTURE_WARMUP_SECONDS=0
escrow_conditional_escrow_contract=escrow usdt_id=usdt usdt_scale=6
conditional_escrow_id=escrow_1 conditional_escrow_amount=9007199254740993.000001
conditional_escrow_condition_code=7 conditional_escrow_expiry_offset_slots=2
case "$scenario" in
  too_short) conditional_escrow_expiry_offset_slots=1 ;;
  precision) conditional_escrow_amount=5.0000001 ;;
  drift) conditional_escrow_amount=9007199254740992 ;;
  invalid_code) conditional_escrow_condition_code=0 ;;
  invalid_timeout) SORASWAP_TRIGGER_COMPLETION_TIMEOUT_MS=bad ;;
  invalid_poll) SORASWAP_TRIGGER_EXECUTE_POLL_INTERVAL_MS=0 ;;
  self_transfer) SORASWAP_AUTHORITY=custody ;;
esac

exec 3>&1
contract_subject_account_for_literal() { print custody }
soraswap_current_block_height() {
  [[ "$scenario" == missing_height ]] && print 0 || print 100
}
ensure_can_execute_trigger_permission() {
  [[ "$1" == fixture && "$2" == "$SORASWAP_AUTHORITY" && "$3" == soraswap_escrow_settle ]]
}
asset_value_for_account() {
  [[ "$1" == fixture && "$2" == usdt#soraswap.universal && "$3" == custody ]] || return 1
  print 2.500000
}
wait_for_asset_balance() {
  print -r -- "balance $4" >&3
  [[ "$1" == fixture && "$2" == usdt#soraswap.universal && "$3" == custody ]] || return 1
  if [[ -z "${conditional_escrow_execute_tx_hash:-}" ]]; then
    local funded=9007199254740995.500001
    if [[ "$scenario" == drift ]]; then funded=9007199254740994.5; fi
    [[ "$scenario" != unfunded && "$4" == "$funded" ]]
  else
    [[ "$scenario" != unpaid && "$4" == 2.500000 ]]
  fi
}
call_contract_and_wait() {
  print -r -- "$3 $4" >&3
  [[ "$1" == fixture && "$2" == escrow && "$3" == open_escrow ]] || return 1
  print open_hash
}
iroha_cli_json() {
  [[ "$*" == "--config fixture trigger completed watch --id soraswap_escrow_settle "* ]] || return 1
  print '"YQ=="'
}
soraswap_execute_trigger() {
  print -r -- "$2 $3" >&3
  [[ "$1" == fixture && "$2" == soraswap_escrow_settle ]] || return 1
  print execute_hash
}
view() {
  jq -cn --args '{ok:true,result:$ARGS.positional,normalized_result:($ARGS.positional | map(tonumber + 0))}' "$@"
}
submit_contract_view() {
  [[ "$1" == fixture && "$2" == escrow && "$4" == 10000 ]] || return 1
  if [[ "$3" == escrow_config ]]; then
    [[ "$scenario" == misbound ]] && print '{"ok":true,"result":"other"}' || print '{"ok":true,"result":"custody"}'
    return
  fi
  [[ "$3" == escrow_state && "$5" == '{"escrow_id":"escrow_1"}' ]] || return 1
  local amount="$conditional_escrow_amount" expiry=102 code=7 state=2 slot=102
  if [[ -z "${conditional_escrow_open_tx_hash:-}" && "$scenario" != existing ]]; then
    view 0 0 0 0 0 0
    return
  fi
  case "$scenario" in
    open) state=1 slot=0 ;;
    cancelled) state=3 ;;
    refunded) state=4 slot=103 ;;
    early) slot=101 ;;
    late) slot=103 ;;
    # A single micro-USDT over the integer input disappears in the numeric projection.
    drift) amount=9007199254740992.000001 ;;
    wrong_code) code=8 ;;
    wrong_expiry) expiry=103 ;;
  esac
  view 1 "$amount" "$expiry" "$code" "$state" "$slot"
}
source scripts/smoke_escrow.sh
print -r -- "completion $conditional_escrow_completion_json"
'''


class EscrowSmokeTests(unittest.TestCase):
    def test_trigger_receipt_identifies_one_finalized_execution(self):
        script = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
receipt="$1"
iroha_cli_with_authority_fee() {
  [[ "$1 $2 $3 $4" == "fixture trigger execute soraswap_escrow_settle" ]] || return 1
  print -r -- "$receipt"
}
soraswap_execute_trigger fixture soraswap_escrow_settle '{"escrow_id":"one","condition_code":"7"}'
'''
        valid = {"trigger_id": "soraswap_escrow_settle", "hash": "a" * 63 + "1",
                 "finalized": True, "terminal_kind": "Applied"}
        invalid = [
            {"trigger_id": "soraswap_twamm_tick"}, {"finalized": False}, {"terminal_kind": "Rejected"},
            {"hash": "0" * 64}, {"hash": "pending"}, {"hash": valid["hash"] + "\n"},
        ]
        good = json.dumps(valid)
        for row in [good, good + "\n" + good, *[json.dumps({**valid, **patch}) for patch in invalid]]:
            with self.subTest(receipt=row):
                result = subprocess.run(["zsh", "-f", "-c", script, "receipt", row], cwd=ROOT, text=True,
                                        env={"PATH": os.environ["PATH"]}, capture_output=True, timeout=10)
                self.assertEqual(result.returncode == 0, row == good, result.stderr)
                self.assertEqual(result.stdout.strip(), valid["hash"] if row == good else "")

    def exercise(self, scenario, success=False):
        with tempfile.TemporaryDirectory() as temp:
            result = subprocess.run(
                ["zsh", "-f", "-c", FIXTURE, "escrow", scenario], cwd=ROOT, text=True,
                env={"PATH": os.environ["PATH"], "TMPDIR": temp, "PYTHONDONTWRITEBYTECODE": "1"},
                capture_output=True, timeout=25,
            )
        self.assertEqual(result.returncode == 0, success, result.stderr + result.stdout)
        return result.stdout.splitlines()

    def test_settlement_at_inclusive_expiry_restores_existing_custody(self):
        calls = [line.split(" ", 1) for line in self.exercise("ok", True)]
        self.assertEqual([action for action, _ in calls], [
            "open_escrow", "balance", "soraswap_escrow_settle", "balance", "completion",
        ])
        self.assertEqual(json.loads(calls[0][1]), {
            "escrow_id": "escrow_1", "taker": "owner", "asset": "usdt", "amount": "9007199254740993.000001",
            "expiry_slot": "102", "condition_code": "7",
        })
        self.assertEqual(json.loads(calls[2][1]), {"escrow_id": "escrow_1", "condition_code": "7"})
        self.assertEqual(json.loads(calls[-1][1])["events"], ["YQ=="])

    def test_bad_inputs_binding_or_reused_id_fail_before_open(self):
        for scenario in ("too_short", "precision", "invalid_code", "invalid_timeout", "invalid_poll",
                         "missing_height", "misbound", "self_transfer", "existing"):
            with self.subTest(scenario=scenario):
                self.assertEqual(self.exercise(scenario), [])

    def test_trigger_hash_is_insufficient_without_matching_live_acceptance(self):
        for scenario in ("open", "cancelled", "refunded", "early", "late", "drift", "wrong_code", "wrong_expiry"):
            with self.subTest(scenario=scenario):
                calls = self.exercise(scenario)
                self.assertTrue(calls and calls[-1].startswith("soraswap_escrow_settle "), calls)

    def test_open_and_payout_must_move_usdt(self):
        for scenario, balance in (("unfunded", "9007199254740995.500001"), ("unpaid", "2.500000")):
            with self.subTest(scenario=scenario):
                self.assertEqual(self.exercise(scenario)[-1], f"balance {balance}")


if __name__ == "__main__":
    unittest.main()
