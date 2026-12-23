"""Offline tests for the options series setup in contract-state bootstrap."""

import json
import os
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/bootstrap_contract_state.sh"
SOURCE = SCRIPT.read_text()
# Execute only the input checks, shell helpers and both series setup blocks.
PREFLIGHT = SOURCE[:SOURCE.index('config="$(client_config_or_default')]
HELPERS = SOURCE[SOURCE.index("view_result_json() {"):SOURCE.index("apply_step_and_expect() {")]
SERIES_START = SOURCE.index('if [[ -z "${SORASWAP_OPTIONS_SHOUT_EXPIRY_SLOT:-}"')
SERIES = SOURCE[SERIES_START:SOURCE.index("product_trigger_lifecycle_expected_json=", SERIES_START)]
MOCK_FACTORY = r'''
config=fixture
options_factory_contract=factory
exec 3>&1
submit_contract_view() {
  local result
  [[ "$1" == fixture && "$2" == factory ]] || return 1
  case "$3:$5" in
    'series_state:{"series_id":"1"}') result="$SHOUT_STATE" ;;
    'series_state:{"series_id":"2"}') result='[1,2,20000,600,10000,0,0,9500,1500,0]' ;;
    'series_guard:{"series_id":"1"}') result="$SHOUT_GUARD" ;;
    'series_guard:{"series_id":"2"}') result="$OUTPERFORMANCE_GUARD" ;;
    *) return 1 ;;
  esac
  printf '{"ok":true,"normalized_result":%s}\n' "$result"
}
call_contract_and_wait() {
  [[ "$1" == fixture && "$2" == factory && "$3" == configure_utilisation_guard ]] || return 1
  print -r -- "$4" >&3
  case "$(jq -r '.series_id' <<<"$4")" in
    1) SHOUT_GUARD="$POST_GUARD" ;;
    2) OUTPERFORMANCE_GUARD="$POST_GUARD" ;;
    *) return 1 ;;
  esac
}
'''
DEFAULT_GUARD = [8000, 6000, 9500, 1500, 0]
FRESH_SHOUT = [1, 1, 30000, 450, 10000, 0, 0, 9500, 1500, 0]


class OptionsBootstrapTests(unittest.TestCase):
    def run_bootstrap(self, *, preflight_only=False, guard=DEFAULT_GUARD,
                      state=FRESH_SHOUT, post=DEFAULT_GUARD, **settings):
        env = {key: value for key, value in os.environ.items() if not key.startswith("SORASWAP_")}
        env.update(
            SORASWAP_IROHA_ROOT=str(ROOT),
            SORASWAP_OPTIONS_SHOUT_EXPIRY_SLOT="40",
            SORASWAP_OPTIONS_OUTPERFORMANCE_EXPIRY_SLOT="40",
            SHOUT_STATE=json.dumps(state),
            SHOUT_GUARD=json.dumps(guard),
            OUTPERFORMANCE_GUARD=json.dumps(guard),
            POST_GUARD=json.dumps(post),
        )
        env.update({"SORASWAP_OPTIONS_" + name: str(value) for name, value in settings.items()})
        script = PREFLIGHT if preflight_only else PREFLIGHT + HELPERS + MOCK_FACTORY + SERIES
        result = subprocess.run(["zsh", "-c", script, str(SCRIPT)], cwd=ROOT, env=env,
                                capture_output=True, text=True)
        calls = [json.loads(line) for line in result.stdout.splitlines() if line.startswith("{")]
        return result, calls

    def test_threshold_only_change_configures_and_verifies_both_fresh_series(self):
        for activate, deactivate in [(7750, 6000), (8000, 6500), (0, 0)]:
            with self.subTest(activate=activate, deactivate=deactivate):
                result, calls = self.run_bootstrap(
                    GUARD_BUMP_ACTIVATE_BPS=activate, GUARD_BUMP_DEACTIVATE_BPS=deactivate,
                    post=[activate, deactivate, 9500, 1500, 0])
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(calls, [
                    {"series_id": series, "bump_activate_bps": str(activate),
                     "bump_deactivate_bps": str(deactivate), "pause_threshold_bps": "9500",
                     "bump_percent_bps": "1500"} for series in ("1", "2")
                ])

    def test_matching_guard_skips_even_on_a_live_series_with_either_active_flag(self):
        for active in (0, 1):
            result, calls = self.run_bootstrap(
                GUARD_BUMP_ACTIVATE_BPS=7750, guard=[7750, 6000, 9500, 1500, active],
                state=[1, 1, 30000, 450, 10000, 21000, 7000, 9500, 1500, 10])
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(calls, [])

    def test_unexpected_guard_is_never_overwritten(self):
        for index, value in [(0, 8200), (1, 5500), (2, 9900), (3, 1700), (4, 1), (4, 2)]:
            guard = DEFAULT_GUARD.copy()
            guard[index] = value
            with self.subTest(guard=guard):
                # A valid but active default guard cannot be reconfigured.
                activate = 7750 if index == 4 and value == 1 else 8000
                result, calls = self.run_bootstrap(guard=guard, GUARD_BUMP_ACTIVATE_BPS=activate)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("bootstrap state mismatch for options factory shout guard", result.stderr)
                self.assertEqual(calls, [])

    def test_default_guard_on_an_advanced_series_is_never_overwritten(self):
        for index in (5, 6, 9):  # open notional, utilisation, settlement
            state = FRESH_SHOUT.copy()
            state[index] = 1
            with self.subTest(state=state):
                result, calls = self.run_bootstrap(state=state, GUARD_BUMP_ACTIVATE_BPS=7750)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("bootstrap state mismatch for options factory shout guard", result.stderr)
                self.assertEqual(calls, [])

    def test_unchanged_threshold_after_write_fails_readback(self):
        result, calls = self.run_bootstrap(GUARD_BUMP_ACTIVATE_BPS=7750)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("bootstrap state mismatch for options factory shout guard", result.stderr)
        self.assertEqual(len(calls), 1)

    def test_invalid_settings_fail_before_client_setup(self):
        for name, value in [
            ("GUARD_BUMP_DEACTIVATE_BPS", -1), ("GUARD_BUMP_DEACTIVATE_BPS", 8001),
            ("GUARD_BUMP_ACTIVATE_BPS", 9501), ("GUARD_PAUSE_THRESHOLD_BPS", 10001),
            ("GUARD_BUMP_PERCENT_BPS", 10001), ("GUARD_BUMP_PERCENT_BPS", -1),
            ("COLLATERAL_MULTIPLIER_BPS", 9999), ("SHOUT_BASE_PREMIUM_BPS", 10001),
            ("OUTPERFORMANCE_BASE_PREMIUM_BPS", 10001), ("SHOUT_BASE_PREMIUM_BPS", 0),
        ]:
            with self.subTest(name=name, value=value):
                result, _ = self.run_bootstrap(preflight_only=True, **{name: value})
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("SORASWAP_OPTIONS_" + name, result.stderr)

    def test_inclusive_bounds_are_valid(self):
        result, _ = self.run_bootstrap(
            preflight_only=True, GUARD_BUMP_ACTIVATE_BPS=10000, GUARD_BUMP_DEACTIVATE_BPS=10000,
            GUARD_PAUSE_THRESHOLD_BPS=10000, GUARD_BUMP_PERCENT_BPS=10000,
            COLLATERAL_MULTIPLIER_BPS=10000, SHOUT_BASE_PREMIUM_BPS=1,
            OUTPERFORMANCE_BASE_PREMIUM_BPS=10000)
        self.assertEqual(result.returncode, 0, result.stderr)


if __name__ == "__main__":
    unittest.main()
