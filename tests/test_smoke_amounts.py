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
                "--cap", "0", "--reserves", "50", "1", "--supply", "51", "--base-scale", "2", "--quote-scale"]
        self.assertEqual(subprocess.check_output(args + ["0"], text=True).split(), ["2", "3"])
        self.assertEqual(subprocess.check_output(args + ["3"], text=True).split(), ["1.995", "2.001"])

    def test_exact_proportional_mint_at_fractional_quote_tick(self):
        from decimal import Decimal
        tick = Decimal("1e-28")
        result = subprocess.check_output([
            sys.executable, SCRIPT, "seed", "--active", "1", "--step", "100000",
            "--initial", str(tick), "0", "--position", str(100 * tick), "0",
            "--next", "0", "1", "--far", "1", "0", "--fee", "0",
            "--base-scale", "28", "--quote-scale", "28",
        ], text=True)
        self.assertEqual(Decimal(result.split()[1]), 100 * tick)

    def test_adjacent_bin_seed_shares_use_the_bin_price(self):
        result = subprocess.check_output([
            sys.executable, SCRIPT, "seed", "--active", "0", "--step", "1",
            "--initial", "1000", "1000", "--position", "500", "500",
            "--next", "0", "1000", "--far", "1000", "0",
            "--fee", "3000", "--base-scale", "2", "--quote-scale", "2",
        ], text=True)
        self.assertEqual(result.split(), ["3000", "1000", "1000", "1000.001", "1500", "1500", "0", "0", "0", "0"])

    def test_router_and_remove_round_each_outgoing_asset_to_its_ledger_scale(self):
        args = [sys.executable, SCRIPT, "swap", "--active", "0", "--step", "1",
                "--max-bins", "8", "--position-bin", "0", "--impact-cap", "100",
                "--amount", "1500", "--min-quote", "1",
                "--fee", "3000", "--cap", "0", "--removed", "500",
                "--launchpad", "0", "0", "0", "0",
                "--base-scale", "9", "--quote-scale", "0"]
        result = subprocess.check_output(args, text=True, input='[{"bin_id":0,"result":["1500","1500","3000","0","0","0","0"]}]')
        self.assertEqual(result.split(), ["0", "1495", "2496.25", "5", "2500", "2501.25"])

    def basket(self, deposits, basket=("0", "0", "0"), tolerance="10", scales=("0", "0", "0", "0")):
        return subprocess.run(
            [sys.executable, SCRIPT, "basket", "--deposits", *deposits, "--basket", *basket,
             "--fees", "0", "0", "--supply", "0", "--mint-bps", "100", "--redeem-bps", "100",
             "--targets", "3334", "3333", "3333", "--tolerance", tolerance, "--scales", *scales],
            text=True, capture_output=True)

    def test_integer_and_mixed_scale_baskets(self):
        integer = self.basket(["300", "300", "300"])
        mixed = self.basket(["300", "300", "300"], scales=["2", "0", "2", "0"])
        self.assertEqual(integer.returncode, 0, integer.stderr)
        self.assertEqual(mixed.returncode, 0, mixed.stderr)
        self.assertEqual(integer.stdout.split(), ["891", "9", "6", "0", "0", "0", "9", "6"])
        self.assertEqual(mixed.stdout.split(), ["891", "9", "7.94", "0", "0", "0", "9", "7.94"])

    def test_basket_refuses_deposits_the_hub_refuses_as_off_target(self):
        # 99/198/297 after fees is 33 points of the basket off its 33.34% USDT target.
        skewed = self.basket(["100", "200", "300"])
        self.assertNotEqual(skewed.returncode, 0)
        self.assertIn("n3x deposit is off the basket target", skewed.stderr)
        # Equal coins sit 594 / 891 of a basis point off the 3334 target: within 10 bps, not 0.
        self.assertNotEqual(self.basket(["300", "300", "300"], tolerance="0").returncode, 0)
        # On target after the 1% fee: 330066/329967/329967 is exactly 3334/3333/3333.
        exact = self.basket(["333400", "333300", "333300"], tolerance="0")
        self.assertEqual(exact.returncode, 0, exact.stderr)
        # A deposit that narrows an existing deviation passes without the tolerance.
        narrowing = self.basket(["0", "0", "100"], basket=["100", "100", "0"], tolerance="0")
        self.assertEqual(narrowing.returncode, 0, narrowing.stderr)

    def test_basket_refuses_deposits_past_the_hub_cap(self):
        # The hub holds at most 10^46 whole units in all; the cap applies to the net deposit.
        # 9.01 * 10^45 in the basket plus 0.99 * 10^45 after the 1% fee is exactly the cap.
        at_cap = self.basket(["3334" + "0" * 41, "3333" + "0" * 41, "3333" + "0" * 41],
                             basket=[str(3334 * 901 * 10**39), str(3333 * 901 * 10**39), str(3333 * 901 * 10**39)],
                             tolerance="0")
        self.assertEqual(at_cap.returncode, 0, at_cap.stderr)
        past = self.basket(["1", "0", "0"], basket=["3334" + "0" * 42, "3333" + "0" * 42, "3333" + "0" * 42],
                           tolerance="10000")
        self.assertNotEqual(past.returncode, 0)
        self.assertIn("n3x deposit takes the basket past its cap", past.stderr)

    def test_price_matches_floor28_geometric_bin(self):
        import importlib.util
        from decimal import Decimal
        spec = importlib.util.spec_from_file_location("smoke_amounts", SCRIPT)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        self.assertEqual(module.bin_price(2, 100000), Decimal("1.21"))
        self.assertEqual(module.bin_price(-2, 100000), Decimal("0.8264462809917355371900826446"))
        with self.assertRaises(ValueError):
            module.bin_price(104, 100000)

    def test_reserved_liquidity_and_sparse_descending_walk(self):
        args = [sys.executable, SCRIPT, "swap", "--active", "0", "--step", "1000",
                "--max-bins", "3", "--position-bin", "0", "--impact-cap", "0",
                "--amount", "12", "--min-quote", "0.005", "--fee", "0",
                "--cap", "0", "--removed", "0", "--launchpad", "0", "0", "0", "0",
                "--base-scale", "2", "--quote-scale", "2"]
        import json
        rows = [{"bin_id": i, "result": values} for i, values in [
            (-4, [0, 10, 10]), (0, [0, 10, 10]), (-2, [0, 0, 0])]]
        result = subprocess.run(args, text=True, capture_output=True, input=json.dumps(rows))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.split(), ["-4", "11.99", "2.01", "8", "10", "10.01"])
        args[args.index("--max-bins") + 1] = "2"
        result = subprocess.run(args, text=True, capture_output=True, input=json.dumps(rows))
        self.assertNotEqual(result.returncode, 0)

    def test_composition_updates_reserves_growth_pots_and_shares(self):
        cmd = [sys.executable, SCRIPT, "seed", "--active", "0", "--step", "100000",
               "--initial", "100", "100", "--position", "100", "0", "--next", "0", "10",
               "--far", "10", "0", "--fee", "100000", "--base-scale", "0", "--quote-scale", "0"]
        self.assertEqual(subprocess.check_output(cmd, text=True).split(),
                         ["296", "96", "10", "11", "196", "100", "0.02", "0", "4", "0"])
        self.assertEqual(subprocess.run(cmd + ["--cap", "196"], capture_output=True).returncode, 0)
        self.assertNotEqual(subprocess.run(cmd + ["--cap", "195"], capture_output=True).returncode, 0)
        self.assertNotEqual(subprocess.run(cmd + ["--min-shares", "97"], capture_output=True).returncode, 0)
        cmd[cmd.index("--next") + 1] = "1"
        self.assertNotEqual(subprocess.run(cmd, capture_output=True).returncode, 0)

    def test_custody_sums_reserve_and_pot_once_per_bin(self):
        cmd = [sys.executable, SCRIPT, "custody-shortfall", "--balances", "1", "2"]
        rows = '[{"result":["1.997","0","2","0","0","0.003","0"]},' \
               '{"result":["0","2.995","3","0","0","0","0.005"]}]'
        self.assertEqual(subprocess.check_output(cmd, text=True, input=rows).split(), ["1", "1"])

    def test_snapshot_visits_sparse_empty_bins_from_index_links(self):
        script = r'''set -eu
SORASWAP_ROOT="$PWD"
source scripts/common.sh
submit_contract_view() {
  local id="$(jq -r '.bin_id' <<<"$5")"
  if [[ "$3" == mirror_bin ]]; then
    print '{"result":["0","0","0","0","0","0","0"]}'
    return
  fi
  case "$id" in
    0) print '{"result":["0","0","0","3"]}' ;;
    -4) print '{"result":["1","-12","7","3"]}' ;;
    -12) print '{"result":["1","-12","-4","3"]}' ;;
    7) print '{"result":["1","-4","7","3"]}' ;;
    *) return 1 ;;
  esac
}
soraswap_dlmm_book_snapshot fixture pool 100 0 -4 | jq -c '[.[].bin_id] | sort'
'''
        result = subprocess.run(["zsh", "-c", script], cwd=SCRIPT.parents[1], capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "[-12,-4,7]")

    def test_input_cap_does_not_skip_to_lower_quote_bin(self):
        cmd = [sys.executable, SCRIPT, "swap", "--active", "0", "--step", "1",
               "--max-bins", "4", "--position-bin", "0", "--impact-cap", "100",
               "--amount", "3", "--min-quote", "0", "--fee", "0", "--cap", "10",
               "--removed", "0", "--launchpad", "0", "0", "0", "0", "--base-scale", "0", "--quote-scale", "0"]
        rows = '[{"bin_id":0,"result":["10","10","20"]},{"bin_id":-1,"result":["0","10","10"]}]'
        result = subprocess.run(cmd, text=True, input=rows, capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("cannot fully execute", result.stderr)

    def test_launchpad_activation_accounts_for_composition_fees_after_the_trade(self):
        cmd = [sys.executable, SCRIPT, "swap", "--active", "0", "--step", "1",
               "--max-bins", "1", "--position-bin", "0", "--impact-cap", "0",
               "--amount", "10", "--min-quote", "0", "--fee", "100000", "--cap", "0",
               "--removed", "0", "--launchpad", "0", "100", "0", "96",
               "--base-scale", "0", "--quote-scale", "0"]
        rows = '[{"bin_id":0,"result":["100","100","200","0","0","0","0"]}]'
        self.assertEqual(subprocess.check_output(cmd, text=True, input=rows).split(),
                         ["0", "9", "205", "91", "296", "296"])
