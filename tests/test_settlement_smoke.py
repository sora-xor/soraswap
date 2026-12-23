"""Exercise the intent, hook and negative smoke paths without a live ledger."""

import json
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
COMMON = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
config=fixture scenario="$1" SORASWAP_AUTHORITY=trader SORASWAP_SMOKE_GAS_LIMIT=10000
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1
exec 3>&1
call_contract_and_wait() { print -r -- "$3 $4" >&3; print signed; }
expect_contract_call_rejection() { print -r -- "rejected $3 $4" >&3; print "$1"; }
view() { jq -cn --args '{ok:true,result:$ARGS.positional,normalized_result:($ARGS.positional|map(tonumber))}' "$@"; }
'''

INTENT = COMMON + r'''
intents_settlement_router_contract=router vault_account=fees xor_id=xor usdt_id=usdt
intent_smoke_id=order intent_min_out=9 intent_amount_out=10 intent_amount_in=10.000000001
intent_nonce=9007199254740993 intent_solver_fee_bps=30 intent_deadline_slot=""
intent_deadline_offset_slots=100 reward_asset_scale=9 usdt_scale=2
height=191
case "$scenario" in
  input_precision) intent_amount_in=10.0000000001 ;;
  output_precision) intent_amount_out=10.001 ;;
  below_minimum) intent_min_out=10.0000000000000000000000000001 ;;
  threshold) intent_min_out=9.999 ;;
  bad_fee) intent_solver_fee_bps=10001 ;;
  bad_nonce) intent_nonce=-1 ;;
  short) intent_deadline_offset_slots=1 ;;
  late) intent_deadline_slot=192 ;;
  missing) height=0 ;;
  huge) height=9223372036854775807 ;;
esac
contract_subject_account_for_literal() { print custody; }
asset_value_for_account() { print 9007199254740993.000000001; }
soraswap_current_block_height() { print "$height"; }
wait_for_asset_balance() {
  [[ "$3" == custody && "$2" == "xor#universal" ]] || return 1
  print "balance $4" >&3
  [[ -z "${intent_fill_tx_hash:-}" || "$scenario" != custody_drift ]]
}
submit_contract_view() {
  local fee=0.03 nonce="$intent_nonce" out="$intent_amount_out"
  case "$3" in
    router_config)
      if [[ "$scenario" == binding ]]; then print '{"ok":true,"result":["other","fees"]}'
      else print '{"ok":true,"result":["custody","fees"]}'; fi ;;
    intent_state)
      if [[ -z "${intent_fill_tx_hash:-}" ]]; then
        if [[ "$scenario" == taken ]]; then view 1 3 10 9 30 291 1 0 0 0
        else view 0 0 0 0 0 0 0 0 0 0; fi
      else
        case "$scenario" in
          wrong_fee) fee=0.0300000000000000000000000001 ;;
          wrong_nonce) nonce=9007199254740992 ;;
          wrong_output) out=10.0000000000000000000000000001 ;;
        esac
        view 1 2 "$intent_amount_in" "$intent_min_out" 30 "$intent_deadline_slot" "$nonce" 1 "$out" "$fee"
      fi ;;
    *) return 1 ;;
  esac
}
soraswap_intent_amounts
source scripts/smoke_intent.sh
'''

HOOK = COMMON + r'''
dlmm_hooks_manager_contract=manager dlmm_disabled_hook_id=disabled dlmm_limit_order_id=order
dlmm_hook_phase=2 dlmm_hook_max_fee_pips=500 dlmm_hook_amount_in=10 dlmm_hook_min_out=8
submit_contract_view() {
  [[ "$3" == hook_policy ]] || return 1
  if [[ "$scenario" == enabled ]]; then view 1 2 500 1
  elif [[ "$scenario" == disabled || ( -n "$dlmm_disable_hook_tx_hash" && "$scenario" != stale ) ]]; then view 1 2 500 0
  else view 0 0 0 0; fi
}
dlmm_disable_hook_tx_hash=""
source scripts/smoke_disabled_hook.sh
print "$dlmm_disabled_hook_rejection"
'''

# Keep the real submission/wait logic and rejection projection. Stub transport
# and native decoding, whose binary formats are covered in contract_rejection.rs.
REJECTION = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
config=fixture scenario="$1" SORASWAP_CONTRACT_CALL_STATUS_RETRY_COUNT=0
soraswap_contract_call_tx_committed_wait_secs() { print 1; }
soraswap_public_tx_wait_queued_stall_max_ms_for_config() { print 0; }
soraswap_require_public_submit_health_ready_for_config() { [[ "$scenario" != health ]] || return 75; }
soraswap_record_contract_call_trace() { :; }
submit_contract_call() {
  if [[ "$scenario" == submit ]]; then print "timeout" >&2; return 1; fi
  jq -cn '{ok:true,submitted:true,tx_hash_hex:("a"*64),entrypoint_hash_hex:("b"*64)}'
}
wait_for_transaction_terminal_or_committed() {
  case "$scenario" in
    timed_out) return 1 ;;
    stalled) return 75 ;;
    expired) print '{"source":"pipeline","status":{"status":{"kind":"Expired"}}}' ;;
    success) print '{"source":"committed","transaction_result":{"Ok":[]}}' ;;
    direct) print '{"source":"committed","transaction_result":{"Err":"native"}}' ;;
    *) print '{"source":"pipeline","status":{"status":{"kind":"Rejected"}}}' ;;
  esac
}
committed_transaction_lookup_json() {
  [[ "$2" == (b)## ]] || return 1
  if [[ "$scenario" == lost ]]; then return 1; fi
  jq -cn --arg scenario "$scenario" '
    {output:{kind:"network",detail:{input_index:0,result:{
      Err:(if $scenario=="invalid" then null else "native" end),
      batch_transfer_outcomes:[],contract_events:[],nexus_fee_receipt:null}}}}'
}
ensure_soraswap_contract_deploy_bin() { SORASWAP_ACTIVE_CONTRACT_DEPLOY_BIN=decode; }
decode() {
  [[ "$1 $2 $3" == "contract-rejection --config fixture" ]] || return 1
  jq -e '. == {kind:"network",reason:"native"}' >/dev/null || return 1
  if [[ "$scenario" == unrelated ]]; then return 1; fi
  jq -cn --arg scenario "$scenario" '
    {contract:"IntentSettlementRouter",error_type:"IntentSettlementRouter::IntentError",
     name:"IntentAlreadyExists",code:(if $scenario=="wrong" then 4 else 3 end)}'
}
setopt extendedglob
expect_contract_call_rejection "IntentSettlementRouter::IntentError::IntentAlreadyExists (3)" router open_intent '{}'
'''


class SettlementSmokeTests(unittest.TestCase):
    def exercise(self, script, scenario, success=False):
        result = subprocess.run(["zsh", "-c", script, "smoke", scenario], cwd=ROOT, text=True,
                                capture_output=True, timeout=25)
        self.assertEqual(result.returncode == 0, success, result.stderr + result.stdout)
        return result

    def test_intent_validates_both_assets_and_deadline_before_escrow(self):
        for scenario in ("input_precision", "output_precision", "below_minimum", "bad_fee", "bad_nonce",
                         "short", "late", "missing", "binding", "taken"):
            with self.subTest(scenario=scenario):
                self.assertEqual(self.exercise(INTENT, scenario).stdout, "")

    def test_intent_preserves_exact_escrow_and_replays_only_after_settlement(self):
        for scenario, deadline in (("threshold", "291"), ("huge", "9223372036854775907")):
            lines = self.exercise(INTENT, scenario, True).stdout.splitlines()
            payload = json.loads(lines[0].split(" ", 1)[1])
            self.assertEqual(payload["deadline_slot"], deadline)
            self.assertEqual(payload["nonce"], "9007199254740993")
            self.assertEqual(lines[1], "balance 9007199254741003.000000002")
            self.assertTrue(lines[2].startswith("fill_intent "))
            self.assertEqual(lines[3], "balance 9007199254740993.000000001")
            self.assertEqual(lines[4], "rejected " + lines[0])

    def test_intent_catches_drift_even_if_numeric_projection_is_equal(self):
        for scenario in ("wrong_fee", "wrong_output", "wrong_nonce", "custody_drift"):
            with self.subTest(scenario=scenario):
                result = self.exercise(INTENT, scenario)
                self.assertIn("fill_intent", result.stdout)
                self.assertNotIn("rejected", result.stdout)

    def test_disabled_hook_probe_never_uses_a_missing_or_enabled_policy(self):
        missing = self.exercise(HOOK, "missing", True).stdout.splitlines()
        self.assertEqual(json.loads(missing[0].split(" ", 1)[1])["enabled"], "0")
        self.assertIn("rejected place_limit_order", missing[1])
        self.assertEqual(json.loads(missing[1].split(" ", 2)[2])["amount_in"], "0")
        self.assertIn("HookDisabled (15)", missing[2])
        self.assertNotIn("configure_hook_policy", self.exercise(HOOK, "disabled", True).stdout)
        self.assertEqual(self.exercise(HOOK, "enabled").stdout, "")
        self.assertNotIn("place_limit_order", self.exercise(HOOK, "stale").stdout)

    def test_only_the_expected_committed_contract_rejection_passes(self):
        for scenario in ("direct", "pipeline"):
            result = self.exercise(REJECTION, scenario, True)
            self.assertEqual(result.stdout.strip(), "IntentSettlementRouter::IntentError::IntentAlreadyExists (3) tx=" + "b" * 64)
        for scenario in ("health", "submit", "timed_out", "stalled", "expired", "success", "lost", "invalid",
                         "unrelated", "wrong"):
            with self.subTest(scenario=scenario):
                failure = self.exercise(REJECTION, scenario)
                self.assertEqual(failure.stdout, "")
                if scenario in ("health", "stalled"):
                    self.assertEqual(failure.returncode, 75)

    def test_release_checks_require_distinct_committed_errors_and_the_selected_rwa_mode(self):
        variants = {
            "intent_replay": "IntentSettlementRouter::IntentError::IntentAlreadyExists (3)",
            "unregistered_operator": "OperatorRegistry::OperatorError::OperatorMissing (1)",
            "unhealthy_margin_withdraw": "PortfolioMargin::MarginError::MarginUnhealthy (13)",
            "vault_share_asset_already_bound": "VaultManager::VaultError::ShareAssetAlreadyBound (22)",
            "vault_share_asset_is_underlying": "VaultManager::VaultError::ShareAssetIsUnderlying (26)",
            "disabled_dlmm_hook": "DlmmHookManager::DlmmHookManagerError::HookDisabled (15)",
        }
        evidence = {key: f"{expected} tx={2*i+1:064x}" for i, (key, expected) in enumerate(variants.items())}
        evidence["duplicate_rwa_issue"] = ""
        def accepts(**changes):
            body = {"tx_hashes": {"intent_open": "A" * 64}, "rejection_evidence": {**evidence, **changes}}
            script = 'source scripts/release_phase_guards.sh\nrelease_smoke_rejections_valid "$1"'
            result = subprocess.run(["zsh", "-c", script, "smoke", str(rwa).lower()], cwd=ROOT,
                                    input=json.dumps(body), text=True, capture_output=True, timeout=15)
            return result.returncode == 0
        rwa = False
        self.assertTrue(accepts())
        for suffix in ["0" * 64, "a" * 64, "b" * 63, "b" * 64 + "\n", f"{3:064x}"]:
            with self.subTest(suffix=suffix):
                self.assertFalse(accepts(intent_replay=variants["intent_replay"] + " tx=" + suffix))
        self.assertFalse(accepts(intent_replay="status lookup timed out"))
        self.assertFalse(accepts(disabled_dlmm_hook="DlmmHookManager::DlmmHookManagerError::HookMissing (14) tx=" + "b" * 64))
        self.assertFalse(accepts(duplicate_rwa_issue=[]))
        duplicate = "RwaMarket::RwaError::MarketAlreadyExists (3) tx=" + "d" * 64
        self.assertFalse(accepts(duplicate_rwa_issue=duplicate))
        rwa = True
        self.assertFalse(accepts())
        self.assertTrue(accepts(duplicate_rwa_issue=duplicate))
