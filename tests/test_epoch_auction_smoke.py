"""Exercise epoch scheduling and native close proof with offline zsh fixtures."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/bootstrap_contract_state.sh"
SOURCE = SCRIPT.read_text()
PREFLIGHT = SOURCE[:SOURCE.index('config="$(client_config_or_default')]
HELPERS = SOURCE[SOURCE.index("view_result_json() {"):SOURCE.index("ensure_init_or_skip() {")]
SCHEDULE = SOURCE[SOURCE.index("ensure_epoch_auction_schedule() {"):]
SCHEDULE = SCHEDULE[:SCHEDULE.index("\n\n", SCHEDULE.index("\nensure_epoch_auction_schedule\n"))]
MAX_HEIGHT = 2**64 - 1
EMPTY = [0] * 11
ACTIVE = [1, 1, 20, 32, 900000, 1100000, 10000, 0, 0, 0, 0]
CLOSED = [1, 2, 20, 32, 900000, 1100000, 10000, 0, 0, 0, 32]
MOCK = r'''
config=fixture batch_epoch_auction_contract=auction
exec 3>&1
submit_contract_view() {
  [[ "$1" == fixture && "$2" == auction && "$3" == epoch_state ]] || return 1
  local state="$INITIAL"
  if [[ -s "$WORK/after" ]]; then state="$(<"$WORK/after")"; fi
  jq -cn --argjson state "$state" '{ok:true,normalized_result:$state,result:($state|map(tostring))}'
}
soraswap_current_block_height() { print -r -- "$HEIGHT" }
call_contract_and_wait() {
  [[ "$1" == fixture && "$2" == auction && "$3" == configure_epoch ]] || return 1
  print -r -- "write $4" >&3
  if [[ "$SCENARIO" == retry && "$HEIGHT" == 100 ]]; then HEIGHT=110; return 1; fi
  if [[ "$SCENARIO" == fail ]]; then return 1; fi
  jq -c '[.epoch_id, "1", .start_slot, .end_slot, .lower_tick, .upper_tick, .tick_step,
          "0", "0", "0", "0"] | map(tonumber)' <<<"$4" > "$WORK/after"
  if [[ "$SCENARIO" == drift ]]; then print "$FINAL" > "$WORK/after"; fi
  if [[ "$SCENARIO" == ambiguous ]]; then return 1; fi
}
'''
PROOF = r'''
exec 3>&1
submit_contract_view() {
  [[ "$1" == fixture && "$2" == auction && "$3" == epoch_state ]] || return 1
  local state="$INITIAL" waits=0
  if [[ -f "$WORK/waits" ]]; then waits="$(wc -l < "$WORK/waits")"; fi
  if [[ -f "$WORK/seen" && "$waits" -ge "$CLOSING_BLOCKS" ]]; then state="$FINAL"; fi
  print seen > "$WORK/seen"
  if [[ "$SCENARIO" == view_failure && "$waits" -gt 0 ]]; then return 1; fi
  jq -cn --argjson state "$state" --arg scenario "$SCENARIO" '
    {ok:true, normalized_result:$state, result:($state|map(tostring))}
    | if $scenario == "fractional" and $state[1] == 2 then .result[9] = "0.250000000000000001" else . end'
}
soraswap_wait_for_block_height_at_least() {
  print -ru3 -- "wait $2"
  print -r -- "$2" >> "$WORK/waits"
  [[ "$SCENARIO" != timeout ]]
}
soraswap_current_block_height() {
  case "$SCENARIO" in
    # Other transactions can commit blocks between two reads.
    busy) print -r -- "$(( $(tail -n 1 "$WORK/waits") + 2 ))" ;;
    lagging) print -r -- 20 ;;
    unknown) return 1 ;;
    *) tail -n 1 "$WORK/waits" ;;
  esac
}
soraswap_trigger_detail_summary_json() {
  if [[ "$SCENARIO" == missing ]]; then
    print '{"id":"soraswap_epoch_auction_close","registered":false,"error":"lookup failed"}'
    return
  fi
  print '{"id":"soraswap_epoch_auction_close","registered":true,"trigger":{"id":"soraswap_epoch_auction_close"}}'
}
soraswap_iroha_trigger_list_array_json() {
  if [[ "$SCENARIO" == enabled ]]; then print '["soraswap_epoch_auction_close"]'; else print '[]'; fi
}
if ! soraswap_prove_epoch_auction_native_close fixture auction 1000; then exit 1; fi
'''


def report(proof, final):
    trigger = "soraswap_epoch_auction_close"
    return {
        "view_results": {"epoch_auction_state": final.copy()},
        "trigger_evidence": {
            "expected_trigger_ids": [trigger], "registered_trigger_ids": [trigger],
            "missing_expected_trigger_ids": [], "active_trigger_ids": [trigger],
            "epoch_auction_native_close": proof,
        },
    }


def check_report(raw):
    return subprocess.run([sys.executable, "-B", ROOT / "scripts/smoke_epoch_auction.py"],
                          input=raw, text=True, capture_output=True, timeout=15)


class EpochAuctionTests(unittest.TestCase):
    def run_fixture(self, fragment, initial=EMPTY, final=CLOSED, *, height=100, scenario="", closing_blocks=0,
                    **settings):
        with tempfile.TemporaryDirectory() as directory:
            env = dict(PATH=os.environ["PATH"], PYTHONDONTWRITEBYTECODE="1", WORK=directory,
                       SORASWAP_IROHA_ROOT=str(ROOT), SORASWAP_BOOTSTRAP_APPLY_RETRY_ATTEMPTS="2",
                       SORASWAP_BOOTSTRAP_APPLY_RETRY_SLEEP_SECS="0", HEIGHT=str(height),
                       CLOSING_BLOCKS=str(closing_blocks),
                       INITIAL=json.dumps(initial), FINAL=json.dumps(final), SCENARIO=scenario)
            env.update({"SORASWAP_EPOCH_AUCTION_" + key: str(value) for key, value in settings.items()})
            return subprocess.run(["zsh", "-f", "-c", PREFLIGHT + fragment, str(SCRIPT)],
                                  cwd=ROOT, env=env, text=True, capture_output=True, timeout=20)

    def schedule(self, initial=EMPTY, *, success=True, **kwargs):
        result = self.run_fixture(HELPERS + MOCK + SCHEDULE, initial, **kwargs)
        self.assertEqual(result.returncode == 0, success, result.stdout + result.stderr)
        return [json.loads(line[6:]) for line in result.stdout.splitlines() if line.startswith("write ")]

    def test_invalid_grids_and_intervals_fail_before_client_setup(self):
        for invalid in ({"UPPER_TICK": 1100001}, {"UPPER_TICK": 1540000},
                        {"START_SLOT": 150, "END_SLOT": 150}, {"END_SLOT": MAX_HEIGHT + 1}):
            with self.subTest(invalid=invalid):
                self.assertNotEqual(self.run_fixture("", **invalid).returncode, 0)
        for upper in (900000, 1530000):  # One or 64 ticks, inclusive.
            self.assertEqual(self.run_fixture("", UPPER_TICK=upper).returncode, 0)

    def test_explicit_slots_must_match_but_dynamic_reruns_are_idempotent(self):
        for initial in (ACTIVE, CLOSED):
            self.assertEqual(self.schedule(initial), [])
            self.assertEqual(self.schedule(initial, START_SLOT=20, END_SLOT=32), [])
            self.assertEqual(self.schedule(initial, END_SLOT=32), [])
            self.assertEqual(self.schedule(initial, START_SLOT=21, success=False), [])
            self.assertEqual(self.schedule(initial, END_SLOT=33, success=False), [])
        self.assertEqual(self.schedule([2, *CLOSED[1:]]), [])

    def test_attempts_use_live_heights_and_stay_bounded(self):
        self.assertEqual([call["start_slot"] for call in self.schedule(scenario="retry")], ["104", "114"])
        self.assertEqual(len(self.schedule(scenario="fail", success=False)), 2)
        self.assertEqual(self.schedule(START_SLOT=100, success=False), [])
        self.assertEqual(self.schedule(START_SLOT=101, END_SLOT=102)[0]["end_slot"], "102")
        calls = self.schedule(START_SLOT=104, scenario="retry", success=False)
        self.assertEqual([call["start_slot"] for call in calls], ["104"])

    def test_readback_confirms_exact_interval_after_ambiguous_or_successful_submission(self):
        self.assertEqual(len(self.schedule(scenario="ambiguous")), 1)
        self.assertEqual(len(self.schedule(scenario="drift", success=False)), 1)

    def test_dynamic_schedule_preserves_adjacent_uint64_slots_and_rejects_overflow(self):
        call, = self.schedule(height=MAX_HEIGHT - 5, DURATION_SLOTS=1)
        self.assertEqual((call["start_slot"], call["end_slot"]), (str(MAX_HEIGHT - 1), str(MAX_HEIGHT)))
        self.assertEqual(self.schedule(height=MAX_HEIGHT - 4, DURATION_SLOTS=1, success=False), [])

    def proof(self, initial=ACTIVE, final=CLOSED, *, success=True, **kwargs):
        result = self.run_fixture(PROOF, initial, final, **kwargs)
        self.assertEqual(result.returncode == 0, success, result.stdout + result.stderr)
        lines = result.stdout.splitlines()
        if not success:
            return lines, None
        proof = json.loads(lines[-1])
        validation = check_report(json.dumps(report(proof, final)))
        self.assertEqual(validation.returncode, 0, validation.stderr)
        return lines[:-1], proof

    def test_an_empty_or_small_epoch_closes_in_the_first_due_block(self):
        calls, proof = self.proof()
        self.assertEqual(calls, ["wait 32"])
        self.assertEqual((proof["waited_for_due_slot"], proof["close_rounds"]), (True, 1))
        calls, proof = self.proof(CLOSED)
        self.assertEqual(calls, [])
        self.assertEqual((proof["waited_for_due_slot"], proof["close_rounds"]), (False, 0))
        self.assertEqual(self.proof(scenario="timeout", success=False)[0], ["wait 32"])

    def test_a_larger_book_is_followed_until_its_last_price(self):
        active = [*ACTIVE[:7], 64, *ACTIVE[8:]]
        for rounds in (2, 5, 65):
            with self.subTest(rounds=rounds):
                closed = [*CLOSED[:7], 64, 1000000, 3, 31 + rounds]
                calls, proof = self.proof(active, closed, closing_blocks=rounds)
                self.assertEqual(calls, [f"wait {32 + i}" for i in range(rounds)])
                self.assertEqual(proof["close_rounds"], rounds)
        # Each read must follow a block committed after the previous read.
        self.assertEqual(self.proof(scenario="busy", closing_blocks=3)[0], ["wait 32", "wait 35", "wait 38"])
        self.assertEqual(self.proof(scenario="lagging", closing_blocks=3)[0], ["wait 32", "wait 33", "wait 34"])

    def test_an_epoch_that_stays_open_fails_after_65_blocks(self):
        result = self.run_fixture(PROOF, ACTIVE, CLOSED, closing_blocks=66)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout.splitlines(), [f"wait {32 + i}" for i in range(65)])
        self.assertIn("epoch auction is still open after 65 native close blocks from end slot 32", result.stderr)

    def test_failed_reads_between_close_blocks_stop_the_proof(self):
        for scenario in ("unknown", "view_failure"):
            with self.subTest(scenario=scenario):
                self.assertEqual(self.proof(scenario=scenario, closing_blocks=3, success=False)[0], ["wait 32"])

    def test_only_the_same_configured_epoch_can_prove_closure(self):
        for initial, final in ((EMPTY, CLOSED), (ACTIVE, [2, *CLOSED[1:]]),
                               (ACTIVE, [1, 2, 20, 33, *CLOSED[4:]]), (ACTIVE, ACTIVE)):
            with self.subTest(initial=initial, final=final):
                self.proof(initial, final, success=False)
        self.proof(scenario="enabled", success=False)
        self.proof(scenario="missing", success=False)
        self.proof(CLOSED, [*CLOSED[:7], 2, 1000000, 0.25, 32], success=False)

    def test_native_close_preserves_the_exact_wire_quantity(self):
        result = self.run_fixture(PROOF, ACTIVE, [*CLOSED[:7], 2, 1000000, 0.25, 32], scenario="fractional")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("0.250000000000000001", result.stdout)

    def test_close_at_uint64_deadline_is_valid_but_one_slot_early_fails(self):
        active = [1, 1, MAX_HEIGHT - 2, MAX_HEIGHT, *ACTIVE[4:]]
        closed = [1, 2, MAX_HEIGHT - 2, MAX_HEIGHT, *CLOSED[4:-1], MAX_HEIGHT]
        calls, proof = self.proof(active, closed)
        self.assertEqual(calls[0], f"wait {MAX_HEIGHT}")
        self.assertEqual(proof["end_slot"], MAX_HEIGHT)
        self.proof(active, [*closed[:-1], MAX_HEIGHT - 1], success=False)


class EpochAuctionEvidenceTests(unittest.TestCase):
    def fixture(self):
        trigger = "soraswap_epoch_auction_close"
        return report({
            "ok": True, "before_state": ACTIVE.copy(), "after_state": CLOSED.copy(),
            "end_slot": 32, "waited_for_due_slot": True, "close_rounds": 1,
            "trigger": {"id": trigger, "registered": True, "trigger": {"id": trigger}},
            "active_trigger_ids_after_close": ["soraswap_escrow_settle"],
        }, CLOSED)

    def test_clearing_quantity_is_compared_without_float_rounding(self):
        fixture = self.fixture()
        proof = fixture["trigger_evidence"]["epoch_auction_native_close"]
        for state in (fixture["view_results"]["epoch_auction_state"], proof["after_state"]):
            state[7:10] = [2, 1000000, 0.25]
        raw = json.dumps(fixture)
        self.assertEqual(check_report(raw).returncode, 0)
        self.assertNotEqual(check_report(raw.replace("0.25", "0.250000000000000001", 1)).returncode, 0)
        self.assertNotEqual(check_report(raw.replace("0.25", "1e-29")).returncode, 0)

    def test_mismatched_or_impossible_terminal_states_are_rejected(self):
        for index, bad in ((0, 0), (0, True), (1, 1), (2, 32), (3, 32.0), (4, 0), (5, 1100001),
                           (5, 1540000), (6, 0), (7, 65), (8, 1000000), (9, 1), (10, 31)):
            with self.subTest(index=index, bad=bad):
                fixture = self.fixture()
                proof = fixture["trigger_evidence"]["epoch_auction_native_close"]
                proof["after_state"][index] = bad
                fixture["view_results"]["epoch_auction_state"][index] = bad
                self.assertNotEqual(check_report(json.dumps(fixture)).returncode, 0)
        invalid = self.fixture()
        invalid["view_results"]["epoch_auction_state"][10] = 33
        self.assertNotEqual(check_report(json.dumps(invalid)).returncode, 0)

    def test_inconsistent_waits_registration_and_active_trigger_are_rejected(self):
        for key, bad in (("ok", 1), ("waited_for_due_slot", False), ("close_rounds", 0),
                         ("close_rounds", 66), ("close_rounds", True), ("close_rounds", 1.0),
                         ("before_state", [2, *ACTIVE[1:]]), ("end_slot", 31),
                         ("active_trigger_ids_after_close", ["soraswap_epoch_auction_close"]),
                         ("active_trigger_ids_after_close", [False])):
            with self.subTest(key=key):
                fixture = self.fixture()
                fixture["trigger_evidence"]["epoch_auction_native_close"][key] = bad
                self.assertNotEqual(check_report(json.dumps(fixture)).returncode, 0)
        fixture = self.fixture()
        proof = fixture["trigger_evidence"]["epoch_auction_native_close"]
        proof["close_rounds"] = 65
        self.assertEqual(check_report(json.dumps(fixture)).returncode, 0)
        proof.update(before_state=CLOSED.copy(), waited_for_due_slot=False)
        self.assertNotEqual(check_report(json.dumps(fixture)).returncode, 0)
        proof["close_rounds"] = 0
        self.assertEqual(check_report(json.dumps(fixture)).returncode, 0)
        for key in ("expected_trigger_ids", "registered_trigger_ids", "missing_expected_trigger_ids"):
            fixture = self.fixture()
            del fixture["trigger_evidence"][key]
            self.assertNotEqual(check_report(json.dumps(fixture)).returncode, 0)
        for key, bad in (("registered", False), ("id", "other"), ("trigger", {"id": "other"})):
            fixture = self.fixture()
            fixture["trigger_evidence"]["epoch_auction_native_close"]["trigger"][key] = bad
            self.assertNotEqual(check_report(json.dumps(fixture)).returncode, 0)


if __name__ == "__main__":
    unittest.main()
