"""Exercise smoke pause, readback and failure cleanup without a running chain."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
LOCAL = (ROOT / "scripts/smoke_local.sh").read_text()
PUBLIC = (ROOT / "scripts/smoke_public_mutating.sh").read_text()
GOVERNOR, TWAMM, PERPS = ("soraswap_" + name for name in ("range_governor_tick", "twamm_tick", "perps_lifecycle_tick"))


def section(script, start, end):
    offset = script.index(start)
    return script[offset:script.index(end, offset)]


SETUP = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
config=fixture smoke_scope=full local_smoke_pause_periodic_triggers=1
SORASWAP_TRIGGER_LIST_RETRY_ATTEMPTS=2 SORASWAP_TRIGGER_LIST_RETRY_DELAY_SECS=0
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=2 SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_DELAY_SECS=0
exec 3>"$WORK/log"
soraswap_cleanup_oracle_client_config() { print -u3 cleaned }
soraswap_iroha_trigger_list_array_json() {
  [[ "$2" == 1 && "$MODE" != unreadable ]] || return 1
  if [[ -f "$WORK/stale" ]]; then
    cat "$WORK/stale"
    rm "$WORK/stale"
    return
  fi
  cat "$WORK/active"
}
fail_step() { return 43 }
'''

LOCAL_RUN = (
    SETUP
    + section(LOCAL, "local_smoke_triggers_to_restore=()", 'if [[ "$smoke_scope"')
    + r'''
soraswap_disable_trigger() {
  print -u3 "disable $2"
  if [[ "$2" == *twamm* && "$MODE" == rejected ]]; then return 34; fi
  if [[ "$2" == *twamm* && "$MODE" == stale ]]; then cp "$WORK/active" "$WORK/stale"; fi
  if [[ "$MODE" != noop ]]; then
    jq --arg id "$2" '. - [$id]' "$WORK/active" > "$WORK/updated"
    mv "$WORK/updated" "$WORK/active"
  fi
  if [[ "$2" == *twamm* && ( "$MODE" == ambiguous || "$MODE" == stale ) ]]; then return 35; fi
}
soraswap_enable_trigger() {
  print -u3 "enable $2"
  if [[ "$2" == *range* && "$MODE" == failed_restore ]]; then return 36; fi
  jq --arg id "$2" '. + [$id]' "$WORK/active" > "$WORK/updated"
  mv "$WORK/updated" "$WORK/active"
}
case "$MODE" in
  opted_out) smoke_scope=foundation local_smoke_pause_periodic_triggers=0 ;;
  foundation) smoke_scope=foundation ;;
  early_failure) fail_step ;;
esac
'''
    + section(LOCAL, "local_smoke_periodic_triggers=(", 'reward_asset_scale="$(soraswap_asset_scale_for_definition')
    + r'''
case "$MODE" in
  sourced_failure) source "$WORK/fail.sh" ;;
  INT|TERM|HUP) kill -s "$MODE" "$$" ;;
  substitution) result="$(fail_step)" ;;
  explicit) exit 42 ;;
  handled) set +e; fail_step; set -e ;;
esac
print -u3 work
restore_local_smoke_periodic_triggers
'''
)


PUBLIC_RUN = (
    SETUP
    + section(PUBLIC, 'perps_manual_lifecycle_paused=0', 'write_mutating_smoke_failure_report()')
    + r'''
public_env=fixture perps_engine_contract=perps SORASWAP_SMOKE_GAS_LIMIT=10000
print 1 >"$WORK/enabled"
if [[ "$MODE" == disabled ]]; then print 0 >"$WORK/enabled"; fi
submit_contract_view() {
  local enabled="$(<"$WORK/enabled")" cadence=4
  [[ ! -f "$WORK/drift" ]] || cadence=6
  if [[ ( "$MODE" == lag || "$MODE" == stale ) && "$enabled" == 0 && ! -f "$WORK/lag" ]]; then
    touch "$WORK/lag"
    enabled=1
  fi
  jq -cn --arg enabled "$enabled" --arg cadence "$cadence" '
    {ok:true,result:[$enabled,$cadence,"3","123","1","114","0"]} | .normalized_result=(.result|map(tonumber))'
}
call_contract_and_wait() {
  local enabled
  [[ "$2" == perps && "$3" == configure_trigger_lifecycle ]] || return 91
  enabled="$(jq -er 'select(.cadence_slots == "4" and .max_items_per_tick == "3") | .enabled' <<<"$4")" || return 92
  print -u3 "write $enabled"
  if [[ "$MODE" == rejected ]]; then return 34; fi
  print -r -- "$enabled" > "$WORK/enabled"
  if [[ "$enabled" == 0 ]]; then
    print '["unrelated"]' >"$WORK/active"
    if [[ "$MODE" == ambiguous || "$MODE" == stale ]]; then return 35; fi
  else
    print '["soraswap_perps_lifecycle_tick","unrelated"]' >"$WORK/active"
    if [[ "$MODE" == lost_restore ]]; then return 36; fi
  fi
  printf '%064x\n' "$((100+enabled))"
}
write_mutating_smoke_failure_report() { print -u3 "report $1" }
'''
    + section(PUBLIC, 'perps_lifecycle_settings() {', 'SORASWAP_SMOKE_LATEST_REPORT=')
    + r'''
pause_perps_lifecycle_for_manual_liquidation
print -u3 work
case "$MODE" in
  failure) source "$WORK/fail.sh" ;;
  drift) touch "$WORK/drift" ;;
  INT|TERM|HUP) kill -s "$MODE" "$$" ;;
  resumed)
    print 1 >"$WORK/enabled"
    print '["soraswap_perps_lifecycle_tick","unrelated"]' >"$WORK/active" ;;
esac
'''
    + section(PUBLIC, '\nrestore_paused_perps_lifecycle\n', 'source "$SORASWAP_ROOT/scripts/smoke_options.sh"')
)


class TriggerCleanupTests(unittest.TestCase):
    def run_script(self, script, mode, active=(GOVERNOR, TWAMM, PERPS), code=0):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            (work / "active").write_text(json.dumps([*active, "unrelated"]))
            (work / "fail.sh").write_text("fail_step\n")
            runner = work / "runner.sh"
            runner.write_text(script)
            result = subprocess.run(["zsh", "-f", runner], cwd=ROOT, capture_output=True, text=True, timeout=30,
                                    env={"PATH": os.environ["PATH"], "WORK": directory,
                                         "MODE": mode, "PYTHONDONTWRITEBYTECODE": "1"})
            events = (work / "log").read_text().splitlines()
            self.assertEqual(result.returncode, code, (mode, result.stderr, events))
            self.assertEqual(events.count("cleaned"), 1, (mode, result.stderr, events))
            self.assertEqual(events[-1], "cleaned")
            if mode not in ("failed_restore", "drift"):
                self.assertCountEqual(json.loads((work / "active").read_text()), [*active, "unrelated"])
            return events, result.stderr

    def test_only_initially_active_selected_triggers_are_restored(self):
        for mode in ("normal", "foundation", "handled"):
            events, _ = self.run_script(LOCAL_RUN, mode, (GOVERNOR,))
            self.assertEqual(events, ["disable " + GOVERNOR, "work", "enable " + GOVERNOR, "cleaned"])
        self.assertEqual(self.run_script(LOCAL_RUN, "opted_out")[0], ["work", "cleaned"])

    def test_partial_pause_rolls_back_even_after_a_lost_receipt(self):
        for mode, code in (("rejected", 34), ("ambiguous", 35), ("stale", 35)):
            with self.subTest(mode=mode):
                events, _ = self.run_script(LOCAL_RUN, mode, code=code)
                self.assertNotIn("work", events)
                self.assertEqual(events.count("enable " + TWAMM), int(mode != "rejected"))
                self.assertNotIn("disable " + PERPS, events)

    def test_unconfirmed_pause_does_not_start_the_smoke(self):
        for mode in ("unreadable", "noop"):
            events, _ = self.run_script(LOCAL_RUN, mode, code=1)
            self.assertNotIn("work", events)
            self.assertFalse(any(event.startswith("enable") for event in events))

    def test_sourced_function_failure_and_substitution_cleanup_once(self):
        for mode, code in (("sourced_failure", 43), ("substitution", 43), ("explicit", 42), ("early_failure", 43)):
            with self.subTest(mode=mode):
                events, _ = self.run_script(LOCAL_RUN, mode, code=code)
                self.assertNotIn("work", events)
                self.assertEqual(events.count("enable " + GOVERNOR), int(mode != "early_failure"))

    def test_restore_error_does_not_skip_other_triggers(self):
        events, error = self.run_script(LOCAL_RUN, "failed_restore", code=1)
        self.assertEqual(events.count("enable " + TWAMM), 1)
        self.assertEqual(events.count("enable " + PERPS), 1)
        self.assertIn("could not restore all paused triggers", error)

    def test_interrupted_runners_restore_triggers(self):
        for signal, code in (("INT", 130), ("TERM", 143), ("HUP", 129)):
            with self.subTest(signal=signal):
                events, _ = self.run_script(LOCAL_RUN, signal, (PERPS,), code)
                self.assertEqual(events, ["disable " + PERPS, "enable " + PERPS, "cleaned"])
                events, _ = self.run_script(PUBLIC_RUN, signal, (PERPS,), code)
                self.assertEqual(events, ["write 0", "work", "write 1", f"report {code}", "cleaned"])

    def test_unexpected_resume_is_not_a_successful_signed_restore(self):
        events, error = self.run_script(PUBLIC_RUN, "resumed", active=(PERPS,), code=1)
        self.assertEqual(events, ["write 0", "work", "report 1", "cleaned"])
        self.assertIn("missing restore receipt", error)

    def test_public_lifecycle_is_restored_before_reporting_failed_runs(self):
        for mode, code, writes in [
            ("rejected", 34, ["write 0"]),
            ("ambiguous", 35, ["write 0", "write 1"]),
            ("stale", 35, ["write 0", "write 1"]),
            ("failure", 43, ["write 0", "work", "write 1"]),
            ("lost_restore", 36, ["write 0", "work", "write 1"]),
        ]:
            with self.subTest(mode=mode):
                events, _ = self.run_script(PUBLIC_RUN, mode, active=(PERPS,), code=code)
                self.assertEqual(events, writes + [f"report {code}", "cleaned"])

    def test_public_lifecycle_respects_disabled_and_reconfigured_triggers(self):
        events, _ = self.run_script(PUBLIC_RUN, "disabled", active=())
        self.assertEqual(events, ["work", "cleaned"])
        events, _ = self.run_script(PUBLIC_RUN, "lag", active=(PERPS,))
        self.assertEqual(events, ["write 0", "work", "write 1", "cleaned"])
        events, error = self.run_script(PUBLIC_RUN, "drift", active=(PERPS,), code=1)
        self.assertEqual(events, ["write 0", "work", "report 1", "cleaned"])
        self.assertIn("refusing to overwrite", error)
