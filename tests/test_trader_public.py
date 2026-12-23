"""Offline public trader probes and their release evidence."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


# The mocked transport receives HTTP 200 headers and then times out on the body.
# A marker records whether the mutating script reached the swap.
FIXTURE_COMMON = r'''
SORASWAP_ROOT="$PWD"
SORASWAP_AUTHORITY=fixture
SORASWAP_BASE_ASSET_ALIAS=xor
require_public_mutation_consent() { : }
soraswap_require_positive_integer_setting() { : }
soraswap_require_nonnegative_number_setting() { : }
soraswap_validate_torii_read_max_time() { : }
client_config_or_default() { echo fixture }
ensure_client() { : }
ensure_authority() { : }
prepare_env_chain_state() { : }
chain_fingerprint_json_or_null() { echo '{}' }
ensure_deployment_records_current() { : }
torii_base_from_config() { echo https://fixture.invalid }
utc_timestamp() { echo 20261212T000000Z }
deployments_dir_for_env() { echo "$PWD" }
contracts_snapshot_latest_path_for_env() { echo snapshot.json }
deploy_report_latest_path_for_env() { echo snapshot.json }
public_current_deploy_snapshot_check_json() { echo '{"status":"completed"}' }
deployed_contract_id_for_env() { echo "$2" }
asset_definition_id_for_alias() { echo "$2" }
uri_encode() { echo "$1" }
soraswap_display_path() { echo "$1" }
soraswap_redact_sensitive_text() { if (( $# )); then print -r -- "$1"; else cat; fi }
soraswap_write_json_report_pair() { : }
soraswap_public_chain_health_snapshot_json() { echo null }
ensure_public_signer_ready() { : }
asset_value_for_account_id() { echo 100 }
call_contract_and_wait() { touch swapped; echo fixture }
soraswap_curl_for_config() {
  print -rn -- 200
  if [[ "${@[-1]}" == */swaps/fills\?* ]]; then
    case "$FAILURE" in
      before) [[ -e swapped ]] || return 28 ;;
      after) [[ ! -e swapped ]] || return 28 ;;
      retry) if [[ ! -e retried ]]; then touch retried; return 28; fi ;;
    esac
  fi
  return 0
}
'''


class TraderPublicTests(unittest.TestCase):
    def run_probe(self, mode, failure):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            scripts = root / "scripts"
            scripts.mkdir()
            shutil.copyfile(ROOT / "scripts/trader_public.sh", scripts / "trader_public.sh")
            (scripts / "common.sh").write_text(FIXTURE_COMMON)
            (scripts / "current_torii_contract.py").write_text("import sys\nsys.stdin.read()\nprint('{}')\n")
            (root / "snapshot.json").write_text("{}")
            result = subprocess.run(
                ["zsh", "scripts/trader_public.sh", mode], cwd=root,
                text=True, capture_output=True, env={
                    "PATH": os.environ["PATH"], "FAILURE": failure,
                    "SORASWAP_TRADER_PUBLIC_ROUTE_PROBE_ATTEMPTS": "2",
                    "SORASWAP_TRADER_PUBLIC_ROUTE_PROBE_RETRY_DELAY_SECS": "0",
                },
            )
            self.assertTrue(result.stdout, result.stderr)
            self.assertEqual(result.returncode, 0 if failure == "retry" else 1, result.stderr)
            self.assertEqual((root / "swapped").exists(), mode == "mutating" and failure != "before")
            return json.loads(result.stdout)

    def test_incomplete_response_blocks_before_swap_and_fails_after_swap(self):
        for mode, phase in [("readonly", "before"), ("mutating", "before"), ("mutating", "after")]:
            with self.subTest(mode=mode, phase=phase):
                report = self.run_probe(mode, phase)
                self.assertEqual(report["status"], "blocked" if phase == "before" else "failed")
                self.assertIn("failed transport", report["blocked_reason"])
                probes = report["route_probes"]
                missing = "required_missing" if phase == "before" else "required_after_missing"
                self.assertEqual(probes[missing], ["swaps_fills"])
                route = probes[f"required_{phase}"]["swaps_fills"]
                self.assertEqual(route["attempts"], 2)
                self.assertEqual(route["http_code"], 200)
                self.assertEqual(route["curl_status"], 28)
                self.assertTrue(route["transport_error"])
                self.assertFalse(route["ok"])

    def test_successful_retry_and_release_evidence(self):
        report = self.run_probe("mutating", "retry")
        self.assertEqual(report["status"], "completed")
        self.assertEqual(report["route_probes"]["required_before"]["swaps_fills"]["attempts"], 2)
        for mode, phase in [("readonly", "before"), ("mutating", "before"), ("mutating", "after")]:
            route = report["route_probes"][f"required_{phase}"]["swaps_fills"]
            for key, value in [("curl_status", 0), ("curl_status", 28), ("transport_error", True)]:
                with self.subTest(mode=mode, phase=phase, key=key, value=value):
                    original, route[key] = route[key], value
                    result = subprocess.run(
                        ["zsh", "-c", 'source scripts/release_phase_guards.sh; release_trader_routes_ok "$1"', "zsh", mode],
                        cwd=ROOT, text=True, capture_output=True, input=json.dumps(report),
                    )
                    self.assertEqual(result.returncode, 0 if value == 0 else 1, result.stderr)
                    route[key] = original


if __name__ == "__main__":
    unittest.main()
