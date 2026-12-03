"""Trigger evidence accepts exactly one native JSON response."""
import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]


class NativeTriggerEvidenceTests(unittest.TestCase):
    def evidence(self, output):
        result = subprocess.run(['zsh', '-c', '''
source "$SORASWAP_ROOT/scripts/common.sh"
iroha_cli_json() { print -ru2 -- "diagnostic"; print -r -- "$NATIVE_OUTPUT"; }
soraswap_trigger_detail_summary_json selected.toml trigger-id
'''], cwd=ROOT, text=True, capture_output=True,
            env={**os.environ, 'SORASWAP_ROOT': str(ROOT), 'NATIVE_OUTPUT': output})
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)

    def test_current_native_trigger_response_is_recorded(self):
        self.assertTrue(self.evidence('{"id":"trigger-id","repeats":1}')['registered'])

    def test_diagnostic_wrapped_or_multiple_json_is_not_registration_evidence(self):
        for output in ['diagnostic\n{"id":"trigger-id"}',
                       '{"id":"trigger-id"}\n{"id":"another-trigger"}', '[]', 'null', '{}', '{"id":"other"}']:
            with self.subTest(output=output):
                self.assertFalse(self.evidence(output)['registered'])

    def test_trigger_list_uses_account_queries_and_rejects_unreadable_evidence(self):
        for output, code, ok in [('["test"]', 0, True), ('[]', 0, True),
                                 ('[]', 1, False), ('{}', 0, False), ('[]\n[]', 0, False)]:
            with self.subTest(output=output, code=code):
                result = subprocess.run(['zsh', '-c', '''
source "$SORASWAP_ROOT/scripts/common.sh"
unset SORASWAP_OPERATOR_PRIVATE_KEY_FILE
iroha_cli_json() {
  [[ "$*" == "--config selected.toml trigger list all --active" ]] || return 99
  print -r -- "$NATIVE_OUTPUT"
  return "$QUERY_STATUS"
}
soraswap_iroha_trigger_list_array_json selected.toml 1
'''], cwd=ROOT, text=True, capture_output=True,
                    env={**os.environ, 'SORASWAP_ROOT': str(ROOT), 'NATIVE_OUTPUT': output,
                         'QUERY_STATUS': str(code)})
                self.assertEqual(result.returncode == 0, ok, result.stderr)
                self.assertEqual(result.stdout.strip(), output if ok else '')

    def test_watch_preserves_native_event_frames_and_rejects_wrapped_output(self):
        for output, count, failed in [('"AQIDBA=="', 1, False), ('', 0, False),
                                      ('{"events":[]}', 0, True), ('"bad!"', 0, True)]:
            with self.subTest(output=output):
                result = subprocess.run(['zsh', '-c', '''
source "$SORASWAP_ROOT/scripts/common.sh"
out="$(mktemp)"
err="$(mktemp)"
print -rn -- "$NATIVE_OUTPUT" > "$out"
true &
soraswap_finish_trigger_completion_capture "$!" watched 1000 1 "$out" "$err"
'''], cwd=ROOT, text=True, capture_output=True,
                    env={**os.environ, 'SORASWAP_ROOT': str(ROOT), 'NATIVE_OUTPUT': output})
                self.assertEqual(result.returncode, 0, result.stderr)
                capture = json.loads(result.stdout)
                self.assertEqual(capture['count'], count)
                self.assertEqual('error' in capture, failed)

    def completions(self, output, status=0, scan_limit=32, *, height=40, first=9):
        result = subprocess.run(['zsh', '-c', '''
source "$SORASWAP_ROOT/scripts/common.sh"
soraswap_current_block_height() { print -r -- "$HEIGHT"; }
iroha_cli_json() {
  [[ "$*" == "--config selected.toml --operator-private-key-file /fixture/operator.key trigger completed list --from-height $FIRST --to-height $HEIGHT --limit 5 --id trigger-id" ]] || return 90
  print -ru2 -- "operator diagnostic"
  print -r -- "$NATIVE_OUTPUT"
  return "$QUERY_STATUS"
}
soraswap_collect_trigger_completions selected.toml trigger-id "$SCAN_LIMIT" 5
'''], cwd=ROOT, text=True, capture_output=True,
            env={**os.environ, 'SORASWAP_ROOT': str(ROOT), 'NATIVE_OUTPUT': output,
                 'QUERY_STATUS': str(status), 'SCAN_LIMIT': str(scan_limit),
                 'HEIGHT': str(height), 'FIRST': str(first),
                 'SORASWAP_OPERATOR_PRIVATE_KEY_FILE': '/fixture/operator.key'})
        return result

    def test_completion_history_uses_block_bound_and_preserves_native_response(self):
        row = {'block_height': 40, 'output_index': 1, 'completion_index': 0,
               'trigger_id': 'trigger-id', 'trigger_execution_hash': 'hash',
               'entrypoint_index': None, 'step_index': 0,
               'outcome': 'Success', 'message': None}
        for native, height, first in [
                ({'items': [row], 'next_cursor': None}, 40, 9),
                ({'items': [], 'next_cursor': 'opaque'}, 2, 1)]:
            result = self.completions(json.dumps(native), height=height, first=first)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(result.stdout), native)

    def test_invalid_completion_history_cannot_be_reported_as_native_evidence(self):
        for output in ['not-json', '{}', 'null', '[]', '{}\n{}',
                       '{"items":[]}', '{"items":[],"next_cursor":0}',
                       '{"items":[null],"next_cursor":null}',
                       '{"latest_height":40,"from_height":9,"to_height":40,'
                       '"scanned_blocks":32,"limit":5,"completions":[]}']:
            with self.subTest(output=output):
                result = self.completions(output)
                evidence = json.loads(result.stdout)
                self.assertIn('error', evidence)
                self.assertEqual(evidence['scan_limit_blocks'], 32)
                self.assertEqual(evidence['completions'], [])

    def test_unknown_tip_does_not_claim_an_empty_page(self):
        result = self.completions('{"items":[],"next_cursor":null}', height=0)
        self.assertIn('no committed height', json.loads(result.stdout)['error'])

    def test_history_cli_failure_retains_nonzero_status_and_limits_are_validated(self):
        result = self.completions('query failed', status=17)
        self.assertEqual(json.loads(result.stdout)['exit_status'], 17)
        self.assertIn('operator diagnostic', json.loads(result.stdout)['error'])
        for invalid in (0, -1, 'invalid'):
            with self.subTest(limit=invalid):
                result = self.completions('{}', scan_limit=invalid)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('must be a positive integer', result.stderr)


if __name__ == '__main__':
    unittest.main()
