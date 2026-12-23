"""Run the shared job queue smoke with offline wire responses and no signer."""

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
config=fixture smoke_scope=full SORASWAP_AUTHORITY=owner SORASWAP_SMOKE_GAS_LIMIT=10000
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT="$1" SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_DELAY_SECS=0
automation_executor="$2" job_name=smoke_job automation_job_queue_contract=queue
automation_wait_args=()
if [[ "$3" == public ]]; then automation_wait_args=(120 1); fi
read -r automation_next_slot automation_resume_slot automation_retry_delay_slots automation_max_retries automation_cron_interval_slots <<<"$SETTINGS"
# Command substitutions share the input stream and preserve the call trace.
exec 3>&1 4<<<"$VIEWS"
sleep() { : }
submit_contract_view() {
  [[ "$1" == fixture && "$2" == queue && "$3" == mirror_job && "$4" == 10000 &&
     "$5" == '{"job":"smoke_job"}' ]] || return 1
  local response
  IFS= read -r -u4 response || return 1
  print -r -- "$response"
}
call_contract_and_wait() {
  [[ "$1" == fixture && "$2" == queue ]] || return 1
  print -r -- "$3 $4" >&3
  print "signed_$3"
}
soraswap_wait_for_block_height_at_least() {
  [[ "$1" == fixture ]] || return 1
  shift
  print -r -- "wait $(jq -cn --args '$ARGS.positional' "$@")" >&3
}

soraswap_validate_automation_smoke
source scripts/smoke_automation.sh
print -r -- "schedule $automation_schedule_json"
print -r -- "final $job_mirror_result_json"
'''


def timeline(initial=5, resume=6, delay=3, retries=2, interval=4, base=0):
    """Each successful mutation is in its own block and a dispatch can land after its due slot."""
    first = base + 10
    resumed = first + 2
    ready = resumed + 1 + delay
    last = ready + 1
    following = last + 1 + interval

    def job(state, attempts, due, run, count):
        return [1, 1, 123456, state, attempts, due, interval, retries, delay, run, count]

    settings = (initial, resume, delay, retries, interval)
    views = [
        [0] * 11,
        job(1, 0, initial, 0, 0),
        job(2, 0, initial, first, 1),
        job(4, 0, initial, first, 1),
        job(1, 0, resumed, first, 1),
        job(1, 1, ready, first, 1),
        job(2, 1, ready, last, 2),
        job(1, 0, following, last, 2),
    ]
    return settings, views


class AutomationSmokeTests(unittest.TestCase):
    def exercise(self, settings, views, *, success=False, public=False, executor="owner", attempts=1):
        wire = "\n".join(json.dumps({"ok": True, "result": list(map(str, row)), "normalized_result": row})
                         for row in views)
        env = {"PATH": os.environ["PATH"], "PYTHONDONTWRITEBYTECODE": "1",
               "SETTINGS": " ".join(map(str, settings)), "VIEWS": wire}
        result = subprocess.run(
            ["zsh", "-f", "-c", FIXTURE, "automation", str(attempts), executor, "public" if public else "local"],
            cwd=ROOT, text=True, env=env, capture_output=True, timeout=30,
        )
        self.assertEqual(result.returncode == 0, success, result.stderr + result.stdout)
        return [(method, json.loads(payload)) for method, payload in
                (line.split(" ", 1) for line in result.stdout.splitlines())]

    def test_orders_both_dispatches_and_waits_for_the_on_chain_retry_slot(self):
        for public in (False, True):
            with self.subTest(public=public):
                calls = self.exercise(*timeline(), public=public, success=True)
                job = {"job": "smoke_job"}
                extra = ["120", "1"] if public else []
                self.assertEqual(calls, [
                    ("enqueue", {**job, "payload_hash": "123456"}),
                    ("configure_job", {**job, "next_slot": "5", "max_retries": "2", "retry_delay_slots": "3"}),
                    ("assign_executor", {**job, "executor": "owner"}),
                    ("configure_cron", {**job, "interval_slots": "4"}),
                    ("wait", ["5", "automation initial dispatch", *extra]),
                    ("dispatch_job", job), ("pause_job", job),
                    ("wait", ["6", "automation resume", *extra]),
                    ("resume_job", job), ("retry", job),
                    ("wait", ["16", "automation retry dispatch", *extra]),
                    ("dispatch_job", job), ("complete_run", job),
                    ("schedule", {"next_slot": 5, "resume_slot": 6, "retry_delay": 3, "max_retries": 2,
                                  "initial_run": 10, "resumed": 12, "retry_ready": 16}),
                    ("final", [1, 1, 123456, 1, 0, 22, 4, 2, 3, 17, 2]),
                ])

    def test_invalid_inputs_and_occupied_names_stop_before_enqueue(self):
        self.assertEqual(self.exercise(*timeline(), executor="other"), [])
        settings, views = timeline()
        views[0] = views[-1]
        self.assertEqual(self.exercise(settings, views), [])
        for invalid in ({"interval": 0}, {"delay": -1}, {"initial": 2**64 - 1}, {"resume": 2**64},
                        {"initial": 2**64 - 8}, {"resume": 2**64 - 10}):
            with self.subTest(invalid=invalid):
                self.assertEqual(self.exercise(*timeline(**invalid)), [])

    def test_zero_slot_delay_and_unlimited_retries_are_valid(self):
        settings, views = timeline(initial=0, resume=0, delay=0, retries=0)
        calls = self.exercise(settings, views, success=True)
        self.assertEqual([args[0] for method, args in calls if method == "wait"], ["0", "0", "13"])
        self.assertEqual(calls[-1], ("final", [1, 1, 123456, 1, 0, 19, 4, 0, 0, 14, 2]))

    def test_uint64_block_heights_survive_views_waits_and_reporting(self):
        base = 2**64 - 23
        settings, views = timeline(initial=base + 5, resume=base + 6, base=base)
        calls = self.exercise(settings, views, public=True, success=True)
        self.assertEqual([args[0] for method, args in calls if method == "wait"],
                         [str(base + delta) for delta in (5, 6, 16)])
        self.assertEqual(calls[-2][1]["retry_ready"], base + 16)
        self.assertEqual(calls[-1][1][5], 2**64 - 1)
        self.assertEqual(calls[-1], ("final", views[-1]))

    def test_stale_retry_view_must_refresh_before_dispatch(self):
        settings, views = timeline()
        views.insert(5, views[4])
        self.assertEqual(self.exercise(settings, views)[-1][0], "retry")
        calls = self.exercise(settings, views, attempts=2, success=True)
        self.assertEqual([args[0] for method, args in calls if method == "wait"], ["5", "6", "16"])

    def test_wrong_state_or_timing_cannot_advance_the_job(self):
        for stage, field, value, last_call in (
            (1, 1, 0, "configure_cron"), (2, 9, 5, "dispatch_job"), (4, 5, 11, "resume_job"),
            (5, 5, 15, "retry"), (5, 9, 11, "retry"), (6, 9, 16, "dispatch_job"),
            (7, 3, 3, "complete_run"), (7, 4, 1, "complete_run"), (7, 5, 21, "complete_run"), (7, 10, 1, "complete_run"),
            (7, 5, 2**64, "complete_run"),
        ):
            with self.subTest(stage=stage, field=field, value=value):
                settings, views = timeline()
                views[stage][field] = value
                self.assertEqual(self.exercise(settings, views)[-1][0], last_call)


if __name__ == "__main__":
    unittest.main()
