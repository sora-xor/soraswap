import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "smoke_amounts.py"


class SmokeAmountTests(unittest.TestCase):
    def test_reward_splits_and_farm_claims_match_the_ledger_scale(self):
        referral = [sys.executable, SCRIPT, "split", "--amount", "1.01", "--bps", "7000", "--scale", "2"]
        self.assertEqual(subprocess.check_output(referral, text=True).split(), ["0.7", "0.31"])
        farm = [sys.executable, SCRIPT, "farm", "--budget", "5",
                "--total-stake", "4", "--stake", "3", "--unstake", "1", "--distributed", "1",
                "--rate", "1", "--index-remainder", "0",
                "--claim-elapsed", "2", "--unstake-elapsed", "1", "--reward-scale", "0"]
        self.assertEqual(subprocess.check_output(farm, text=True).split(), ["1", "2", "1.25", "3", "2", "2"])

    def test_farm_claim_delay_waits_for_one_transferable_reward_unit(self):
        args = [sys.executable, SCRIPT, "farm-claim-delay", "--budget", "10", "--total-stake", "10",
                "--stake", "2", "--rate", "2", "--index-remainder", "0", "--reward-scale", "0"]
        self.assertEqual(subprocess.check_output(args, text=True).strip(), "3")

    def test_farm_smoke_forecasts_from_committed_heights(self):
        # Another position already owns one quarter of the stake. Commits land
        # after the requested minimum heights, with seven slots after the claim.
        script = r'''set -eu
SORASWAP_ROOT="$PWD"
source scripts/common.sh
config=fixture
farms_farm_contract=farm
SORASWAP_SMOKE_GAS_LIMIT=10000
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1
farm_position=new
farm_reward_fund_amount=20
farm_stake_amount=3
farm_unstake_amount=1
reward_asset_scale=0
farm_claim_slot=4
farm_unstake_slot=6
statefile="$1/state"
print before > "$statefile"
call_contract_and_wait() {
  if [[ "$3" == sync_slot ]]; then [[ "$4" == null ]] || return 1; fi
  print "$3" > "$statefile"
  print "tx-$3"
}
soraswap_wait_for_block_height_at_least() { :; }
submit_contract_view() {
  case "$(cat "$statefile"):$3" in
    before:mirror_position) print '{"ok":true,"result":["0"],"normalized_result":[0]}' ;;
    fund_rewards:mirror_position)
      print '{"ok":true,"result":["1","3","0","0","4","20","1","1"],"normalized_result":[1,3,0,0,4,20,1,1]}' ;;
    fund_rewards:farm_state) print '{"ok":true,"result":["100","100","0","0"]}' ;;
    claim:farm_state) print '{"ok":true,"result":["112","112","3000000000","0"]}' ;;
    unstake:farm_state) print '{"ok":true,"result":["119","119","4750000000","0"]}' ;;
    unstake:mirror_position)
      print '{"ok":true,"result":["1","2","5.25","9","3","1","10","1"],"normalized_result":[1,2,5.25,9,3,1,10,1]}' ;;
    *) return 1 ;;
  esac
}
source scripts/smoke_farm.sh
print "$farm_expected_claim $farm_expected_accrued $farm_expected_reward_budget"
'''
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(["zsh", "-c", script, "farm-smoke", directory],
                                    cwd=SCRIPT.parents[1], text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "9 5.25 1")

    def test_public_topup_uses_the_smallest_transferable_quote_unit(self):
        args = [sys.executable, SCRIPT, "topup", "--active", "1", "--step", "1",
                "--amount", "2", "--fee", "3000", "--min-quote", "1",
                "--cap", "0", "--reserves", "50", "1", "--quote-scale"]
        self.assertEqual(subprocess.check_output(args + ["0"], text=True).split(), ["2", "2"])
        self.assertEqual(subprocess.check_output(args + ["3"], text=True).split(), ["1.995", "1.995"])

    def test_adjacent_bin_seed_shares_use_the_bin_price(self):
        result = subprocess.check_output([
            sys.executable, SCRIPT, "seed", "--active", "0", "--step", "1",
            "--initial", "1000", "1000", "--position", "500", "500",
            "--next", "1000", "1000", "--far", "1000", "1000",
        ], text=True)
        self.assertEqual(result.split(), ["3000", "1000", "2000.001", "2000.002"])

    def test_router_and_remove_round_each_outgoing_asset_to_its_ledger_scale(self):
        args = [sys.executable, SCRIPT, "swap", "--active", "0", "--step", "1",
                "--max-bins", "8", "--position-bin", "0", "--impact-cap", "100",
                "--amount", "1500", "--min-quote", "1", "--min-base", "1",
                "--fee", "3000", "--cap", "0", "--removed", "500",
                "--collected", "1.5", "0", "--launchpad", "0", "0", "0", "0",
                "--base-scale", "9", "--quote-scale", "0"]
        result = subprocess.check_output(args, text=True, input='[{"bin_id":0,"result":["1500","1500","3000","0","0"]}]')
        self.assertEqual(result.split(), ["0", "1495", "2498.75", "5", "2500", "2503.75"])

    def test_integer_and_mixed_scale_baskets(self):
        args = [sys.executable, SCRIPT, "basket", "--deposits", "100", "200", "300",
                "--basket", "0", "0", "0", "--fees", "0", "0", "--supply", "0",
                "--mint-bps", "100", "--redeem-bps", "100", "--scales"]
        integer = subprocess.check_output(args + ["0", "0", "0", "0"], text=True)
        mixed = subprocess.check_output(args + ["2", "0", "2", "0"], text=True)
        self.assertEqual(integer.split(), ["594", "6", "3", "0", "0", "0", "6", "3"])
        self.assertEqual(mixed.split(), ["594", "6", "4.96", "0", "0", "0", "6", "4.96"])
