"""Offline block-height sampling and wait tests using the real zsh helpers."""

import json
import os
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
MAX_HEIGHT = 2**64 - 1
FIXTURE = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
exec 3>&1 4<<<"$SAMPLES"
if [[ "$OPERATOR" == yes ]]; then SORASWAP_OPERATOR_PRIVATE_KEY_FILE=mock; fi

# Nested command substitutions share the sample stream. A failed connection
# may have already written a complete, plausible height to stdout.
sample() {
  local response
  print -r -- "$1" >&3
  IFS= read -r -u4 response || return 1
  if [[ "$response" == failed:* ]]; then
    print -r -- "${response#failed:}"
    return 28
  fi
  print -r -- "$response"
}
torii_base_from_config() { print -r -- "$BASE" }
soraswap_curl_for_config() {
  [[ "$1" == fixture ]] || return 1
  case "${argv[-1]}" in
    "$BASE/status/blocks") sample blocks ;;
    "$BASE/status") sample status ;;
    *) return 1 ;;
  esac
}
soraswap_operator_cli_json() {
  [[ "$*" == "fixture ops sumeragi status" ]] || return 1
  sample operator
}
soraswap_submit_block_height_tick() { print -r -- "tick $*" >&3 }
sleep() { : }
soraswap_public_chain_health_snapshot_json() { print -r -- '{"stalled":true}' }
soraswap_public_chain_queued_stall_detected() { [[ "$2" == 100 ]] }
soraswap_public_chain_health_summary_text_from_json() { print 'mock chain' }
'''


class BlockHeightTests(unittest.TestCase):
    def shell(self, script, *args, samples=(), operator=False, public=False, expected=0):
        env = {
            "PATH": os.environ["PATH"], "PYTHONDONTWRITEBYTECODE": "1",
            "BASE": "https://fixture.invalid" if public else "http://127.0.0.1:8080",
            "OPERATOR": "yes" if operator else "no", "SAMPLES": "\n".join(map(str, samples)),
        }
        result = subprocess.run(["zsh", "-f", "-c", FIXTURE + script, "height", *map(str, args)],
                                cwd=ROOT, text=True, env=env, capture_output=True, timeout=20)
        self.assertEqual(result.returncode, expected, result.stderr + result.stdout)
        return result.stdout.splitlines(), result.stderr

    def test_exact_comparison_and_unsigned_range(self):
        pairs = [
            (0, 0), (0, 1), (10, 9), (9, 10), ("000009", "09"),
            (2**53, 2**53 + 1), (2**63, 2**63 - 1),
            (MAX_HEIGHT, MAX_HEIGHT), (MAX_HEIGHT - 1, MAX_HEIGHT),
            (MAX_HEIGHT, MAX_HEIGHT - 1), (MAX_HEIGHT, MAX_HEIGHT + 1),
            ("", "0"), ("-1", "0"), ("0", "1.5"), ("2e3", "1"), ("invalid", "1"),
        ]
        script = r'''
while (( $# )); do
  if soraswap_block_height_gte "$1" "$2"; then print yes; else print no; fi
  shift 2
done
'''
        rows, _ = self.shell(script, *(item for pair in pairs for item in pair))
        self.assertEqual(rows, ["yes" if str(left).isdigit() and str(right).isdigit() and
                                int(left) >= int(right) else "no" for left, right in pairs])

    def test_public_sampling_keeps_the_maximum_of_three_attempts(self):
        samples = [
            5, '{"blocks":6}', '{"committed_height":7}',
            MAX_HEIGHT - 2, '{"blocks":12}', f'{{"committed_height":{MAX_HEIGHT}}}',
            MAX_HEIGHT - 1, '{"blocks":11}', '{"committed_height":8}',
        ]
        rows, _ = self.shell("soraswap_current_block_height fixture", samples=samples, operator=True, public=True)
        self.assertEqual(rows, ["blocks", "status", "operator"] * 3 + [str(MAX_HEIGHT)])
        rows, _ = self.shell("soraswap_current_block_height fixture", public=True,
                             samples=[9, '{"blocks":10}', 11, '{"blocks":17}', 16, '{"blocks":4}'])
        self.assertEqual(rows, ["blocks", "status"] * 3 + ["17"])

    def test_samples_require_one_valid_unsigned_integer_per_response(self):
        for name, samples in (
            ("malformed", ("0018", '{"blocks":01}', "missing")),
            ("ambiguous", ("13 14", '{"blocks":2} {"blocks":5}', '{"committed_height":9} {}')),
            ("duplicate", ("null", '{"blocks":8,"blocks":17}', '{"committed_height":1,"committed_height":2}')),
            ("fraction", ("0.5", '{"blocks":1.0}', '{"committed_height":1e0}')),
            ("wrong_type", ('"17"', '{"blocks":true}', '{"committed_height":"19"}')),
            ("range", (MAX_HEIGHT + 1, '{"blocks":-4}', f'{{"committed_height":{MAX_HEIGHT + 2}}}')),
            ("zero", (0, '{"blocks":0}', '{"committed_height":0}')),
            ("failed", ("failed:900", 'failed:{"blocks":901}', 'failed:{"committed_height":902}')),
        ):
            with self.subTest(name=name):
                rows, _ = self.shell("soraswap_current_block_height fixture", samples=samples, operator=True)
                self.assertEqual(rows, ["blocks", "status", "operator", "0"])

    def test_successful_samples_are_not_lost_to_later_errors(self):
        rows, _ = self.shell("SORASWAP_BLOCK_HEIGHT_SAMPLE_ATTEMPTS=2\nsoraswap_current_block_height fixture",
                             samples=[41, '{"blocks":42}', "failed:800", '{"blocks":9} {}'])
        self.assertEqual(rows, ["blocks", "status"] * 2 + ["42"])
        rows, _ = self.shell("SORASWAP_BLOCK_HEIGHT_SAMPLE_ATTEMPTS=0\nsoraswap_current_block_height fixture",
                             expected=1)
        self.assertEqual(rows, [])

    def test_wait_stops_at_target_and_ticks_once_per_unchanged_height(self):
        script = 'soraswap_wait_for_block_height_at_least fixture "$1" dispatch 5 1'
        rows, _ = self.shell(script, MAX_HEIGHT, samples=[
            MAX_HEIGHT - 1, "{}", MAX_HEIGHT - 1, "{}", MAX_HEIGHT, "{}", 0, "{}",
        ])
        self.assertEqual(rows, ["blocks", "status", "tick fixture dispatch", "blocks", "status", "blocks", "status"])
        rows, _ = self.shell(script, 0, samples=[0, "{}"])
        self.assertEqual(rows, ["blocks", "status"])

    def test_wait_rejects_bad_targets_before_sampling_and_never_rounds_up(self):
        script = 'soraswap_wait_for_block_height_at_least fixture "$1" dispatch 1 0'
        for target in (MAX_HEIGHT + 1, -1, "1.0", "invalid"):
            with self.subTest(target=target):
                rows, error = self.shell(script, target, expected=1)
                self.assertEqual(rows, [])
                self.assertIn("invalid target block height", error)
        rows, error = self.shell(script, MAX_HEIGHT, samples=[MAX_HEIGHT - 1, "{}"], expected=1)
        self.assertEqual(rows, ["blocks", "status"])
        self.assertIn(f"last height={MAX_HEIGHT - 1}", error)

    def test_wait_returns_early_on_a_queued_write_stall(self):
        script = r'''
soraswap_current_block_height() { print poll >&3; print 5 }
soraswap_wait_for_block_height_at_least fixture 6 dispatch 30 0 100
'''
        rows, error = self.shell(script, expected=75)
        self.assertEqual(rows, ["poll"] * 15)
        self.assertIn("queued-write finality stall", error)

    def test_oracle_observations_keep_the_largest_adjacent_slot(self):
        script = r'''
soraswap_observe_oracle_slot "$1"
soraswap_observe_oracle_slot "$2"
soraswap_observe_oracle_slot "$1"
print -r -- "$SORASWAP_LAST_ORACLE_SLOT"
'''
        rows, _ = self.shell(script, MAX_HEIGHT - 1, MAX_HEIGHT)
        self.assertEqual(rows, [str(MAX_HEIGHT)])

    def test_oracle_lag_is_exact_and_waits_for_a_new_slot(self):
        script = r'''
SORASWAP_ORACLE_SLOT_LAG=2
SORASWAP_LAST_ORACLE_SLOT="$1"
soraswap_next_oracle_slot fixture my_slot
print -r -- "$my_slot"
'''
        rows, _ = self.shell(script, MAX_HEIGHT - 3, samples=[MAX_HEIGHT - 1, "{}", MAX_HEIGHT, "{}"])
        self.assertEqual(rows, ["blocks", "status"] * 2 + [str(MAX_HEIGHT - 2)])
        rows, _ = self.shell(script, 0, samples=[1, "{}"])
        self.assertEqual(rows, ["blocks", "status", "1"])

    def test_successive_oracle_calls_skip_empty_and_stale_samples(self):
        script = r'''
SORASWAP_ORACLE_SLOT_LAG=2
publish() {
  local oracle_slot
  soraswap_next_oracle_slot fixture oracle_slot
  print -r -- "published $oracle_slot"
}
publish
publish
print -r -- "last $SORASWAP_LAST_ORACLE_SLOT"
'''
        rows, _ = self.shell(script, samples=[100, "{}", "", "", 100, "{}", 101, "{}"])
        self.assertEqual(rows, ["blocks", "status", "published 98"] +
                         ["blocks", "status"] * 3 + ["published 99", "last 99"])

    def test_trigger_history_uses_the_exact_inclusive_window(self):
        script = r'''
soraswap_operator_cli_json() {
  print -r -- "$*" >&3
  print -r -- "$page"
}
page="$2"
soraswap_collect_trigger_completions fixture job "$1" 5
'''
        for height, scan in ((MAX_HEIGHT, 1000), (MAX_HEIGHT, 1), (2**63 + 1, 3), (2, 1000)):
            with self.subTest(height=height, scan=scan):
                first = max(1, height - scan + 1)
                page = {"items": [{"block_height": first, "output_index": 1, "completion_index": 0,
                                   "entrypoint_index": None, "step_index": 0, "trigger_id": "job",
                                   "trigger_execution_hash": "hash", "outcome": "Success", "message": None}],
                        "next_cursor": None}
                rows, _ = self.shell(script, scan, json.dumps(page), samples=[height, "{}"])
                self.assertEqual(rows[:3], ["blocks", "status",
                    f"fixture trigger completed list --from-height {first} --to-height {height} --limit 5 --id job"])
                self.assertEqual(json.loads(rows[3]), page)


if __name__ == "__main__":
    unittest.main()
