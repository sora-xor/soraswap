"""Check option renewal, writer protection and the pre-funding window offline."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
FREE = "9007199254740993.29"
FIXTURE = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
config=fixture smoke_scope=full SORASWAP_AUTHORITY=signer SORASWAP_SMOKE_GAS_LIMIT=10000
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1 SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_DELAY_SECS=0
options_factory_contract=factory options_factory_contract_subject=custody usdt_scale=6
options_shout_tenor_slots=40 options_outperformance_tenor_slots=40
options_shout_strike_bps=10200 options_outperformance_strike_bps=10000
options_shout_base_premium_bps=450 options_outperformance_base_premium_bps=600
options_shout_max_notional=30000 options_outperformance_max_notional=20000
options_shout_notional=200 options_outperformance_notional=50
options_collateral_multiplier_bps=10000
options_factory_bump_activate_bps=8000 options_factory_bump_deactivate_bps=6000
options_factory_pause_threshold_bps=9500 options_factory_bump_percent_bps=1500
if [[ "$SCENARIO" == capacity ]]; then options_shout_notional=28501; fi
if [[ "$SCENARIO" == short_tenor ]]; then options_shout_tenor_slots=6; fi

exec 3>&1
soraswap_current_block_height() { print -r -- "$HEIGHT" }
sleep() { : }
view() {
  jq -cn --args '{ok:true,result:$ARGS.positional,
    normalized_result:($ARGS.positional | map(if contains(".") then tonumber + 0
      elif test("^[0-9]") then tonumber else . end))}' "$@"
}
submit_contract_view() {
  [[ "$1" == fixture && "$2" == factory && "$4" == 10000 ]] || return 1
  [[ "$5" == "{\"series_id\":\"$ID\"}" ]] || return 1
  local observed_expiry="$EXPIRY" phase="$PHASE" writer="$WRITER" free="$FREE" last="$SETTLED"
  if [[ -s "$SYNC" && "$SCENARIO" != stale ]]; then
    observed_expiry="$(<"$SYNC")"
    phase=1 last=0
    if [[ "$SCENARIO" != retained ]]; then writer=custody free=0; fi
  fi
  case "$3" in
    series_state) view 1 "$ID" "$CAP" "$PREMIUM" 10000 "$OPEN" "$UTILISATION" 9500 1500 "$last" ;;
    series_guard) view 8000 "$DEACTIVATE" 9500 1500 0 ;;
    series_terms) view "$observed_expiry" "$STRIKE" ;;
    series_collateral)
      if [[ "$writer" == custody ]]; then view "$phase" 0 custody 0 0
      else view "$phase" 1 "$writer" "$free" 0; fi ;;
    *) return 1 ;;
  esac
}
call_contract_and_wait() {
  print -r -- "write $4" >&3
  [[ "$1" == fixture && "$2" == factory && "$3" == sync_series ]] || return 1
  # A command substitution runs in a subshell. Persist its expiry for readback.
  jq -er '.expiry_slot' <<<"$4" > "$SYNC" || return 1
  print renewed
}
soraswap_prepare_smoke_series "$ID" "$MODE"
if [[ "$MODE" == prepare ]]; then
  if [[ "$ID" == 1 ]]; then
    print -r -- "result $options_shout_expiry_slot $options_shout_free_before_renewal $options_shout_free_after_renewal $options_shout_renew_tx_hash"
  else
    print -r -- "result $options_outperformance_expiry_slot $options_outperformance_free_before_renewal $options_outperformance_free_after_renewal $options_outperformance_renew_tx_hash"
  fi
fi
'''


class OptionsSeriesSmokeTests(unittest.TestCase):
    def exercise(self, series=1, *, mode="prepare", height=100, expiry=150, phase=1,
                 writer="custody", fixed=None, scenario="", success=True):
        shout = series == 1
        with tempfile.TemporaryDirectory() as directory:
            env = {
                "PATH": os.environ["PATH"], "PYTHONDONTWRITEBYTECODE": "1",
                "SYNC": str(Path(directory) / "expiry"), "ID": str(series), "MODE": mode,
                "HEIGHT": str(height), "EXPIRY": str(expiry), "PHASE": str(phase), "WRITER": writer,
                "FREE": "0" if writer == "custody" else FREE, "SETTLED": "90" if phase == 3 else "0",
                "STRIKE": "9999" if scenario == "strike" else ("10200" if shout else "10000"),
                "CAP": "30000" if shout else "20000", "PREMIUM": "450" if shout else "600",
                "DEACTIVATE": "6100" if scenario == "guard" else "6000",
                "OPEN": "30" if scenario == "live" else "0", "UTILISATION": "10" if scenario == "live" else "0",
                "SCENARIO": scenario,
            }
            if fixed is not None:
                kind = "SHOUT" if shout else "OUTPERFORMANCE"
                env[f"SORASWAP_OPTIONS_{kind}_EXPIRY_SLOT"] = str(fixed)
            result = subprocess.run(["zsh", "-f", "-c", FIXTURE], cwd=ROOT, env=env, text=True,
                                    capture_output=True, timeout=30)
        self.assertEqual(result.returncode == 0, success, result.stderr + result.stdout)
        lines = result.stdout.splitlines()
        writes = [json.loads(line[6:]) for line in lines if line.startswith("write ")]
        outputs = [line[7:].split(" ") for line in lines if line.startswith("result ")]
        if not success or mode == "check":
            self.assertEqual(outputs, [])
        else:
            self.assertEqual(len(outputs), 1)
        return writes, outputs[0] if outputs else None

    def test_both_live_rounds_keep_their_terms_and_writer_balance(self):
        for series in (1, 2):
            with self.subTest(series=series):
                self.assertEqual(self.exercise(series, writer="signer", fixed=150),
                                 ([], ["150", FREE, FREE, ""]))

    def test_funding_and_buying_must_finish_strictly_before_expiry(self):
        # Shout also needs two oracle writes and exercise before expiry.
        for series, boundary in ((1, 105), (2, 102)):
            with self.subTest(series=series):
                self.assertEqual(self.exercise(series, expiry=boundary + 1),
                                 ([], [str(boundary + 1), "0", "0", ""]))
                self.assertEqual(self.exercise(series, expiry=boundary, mode="check"), ([], None))
                writes, after = self.exercise(series, expiry=boundary)
                self.assertEqual(writes, [{
                    "series_id": str(series), "option_kind": str(series), "expiry_slot": "140",
                    "max_notional": "30000" if series == 1 else "20000",
                    "premium_bps": "450" if series == 1 else "600", "collateral_multiplier_bps": "10000",
                    "strike_bps": "10200" if series == 1 else "10000",
                }])
                self.assertEqual(after, ["140", "0", "0", "renewed"])

    def test_renewal_records_the_signers_exact_refund_and_reopens_closed_series(self):
        for phase, writer in ((0, "custody"), (2, "signer"), (3, "signer")):
            with self.subTest(phase=phase):
                writes, after = self.exercise(2, expiry=80, phase=phase, writer=writer)
                self.assertEqual(len(writes), 1)
                self.assertEqual(after, ["140", "0" if phase == 0 else FREE, "0", "renewed"])

    def test_rejects_unsafe_or_changed_series_before_any_write(self):
        for case in ({"scenario": "live", "writer": "signer"}, {"writer": "other"},
                     {"expiry": 80, "phase": 2, "writer": "other"},
                     {"expiry": 80, "scenario": "live", "writer": "signer"},
                     {"expiry": 80, "scenario": "strike"}, {"expiry": 80, "scenario": "guard"},
                     {"expiry": 105, "fixed": 105}, {"expiry": 150, "fixed": 151},
                     {"expiry": 105, "scenario": "short_tenor"}, {"scenario": "capacity"}):
            for mode in ("check", "prepare"):
                with self.subTest(mode=mode, case=case):
                    self.assertEqual(self.exercise(**case, mode=mode, success=False), ([], None))

    def test_renewal_uses_exact_uint64_heights(self):
        height = 2**64 - 41
        writes, after = self.exercise(height=height, expiry=height + 5)
        self.assertEqual(writes[0]["expiry_slot"], str(2**64 - 1))
        self.assertEqual(after[0], str(2**64 - 1))
        self.assertEqual(self.exercise(height=height + 1, expiry=height, phase=2, success=False), ([], None))

    def test_transaction_requires_readback_of_the_new_expiry_and_vacated_writer(self):
        for scenario in ("stale", "retained"):
            with self.subTest(scenario=scenario):
                writes, after = self.exercise(expiry=80, phase=2, writer="signer", scenario=scenario, success=False)
                self.assertEqual(len(writes), 1)
                self.assertIsNone(after)


if __name__ == "__main__":
    unittest.main()
