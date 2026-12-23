"""Exercise the public LP lifecycle with offline pool and router views."""

import json
import os
from decimal import Decimal
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
SOURCE = (ROOT / "scripts/smoke_public_mutating.sh").read_text()


def section(start, end):
    offset = SOURCE.index(start)
    return SOURCE[offset:SOURCE.index(end, offset)]


# Include the runner's actual defaults and validation, excluding client
# setup, consent, live reads, and submissions.
INPUTS = (
    'set -euo pipefail\nSORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"\nsource scripts/common.sh\n'
    'require_public_mutation_consent() { : }\nSORASWAP_PUBLIC_RUN_SUFFIX=fixture\n'
    + section('public_env="${SORASWAP_PUBLIC_ENV', 'config="$(client_config_or_default')
)


FIXTURE = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD"
source scripts/common.sh
unset SORASWAP_NESTED_CALL_GAS_CEILING
config=fixture public_env=fixture smoke_scope=foundation run_suffix=fixture scenario="$1"
SORASWAP_SMOKE_GAS_LIMIT=10000 SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT=1
dlmm_pool_contract=pool dlmm_router_contract=router xor_id=xor reward_asset_scale=0 usdt_scale=0
pool_runtime_position_id=runtime_lp launchpad_initialization_bin=0
pool_bin_step=1 pool_fee_pips=0 pool_max_bins_per_swap=2 pool_impact_cap_bps=0
pool_min_reserve_base=0 pool_min_reserve_quote=0 pool_bin_liquidity_cap=0
pool_position_base=2 pool_position_quote=2 pool_position_min_shares_out=1
swap_amount_in=5 router_bin_quote_in=2
dlmm_runtime_position_add_tx_hash="" dlmm_swap_tx_hash="" dlmm_collect_position_fees_tx_hash=""
case "$scenario" in
  reserved) pool_runtime_position_id=route_topup_fixture ;;
  cap) pool_bin_liquidity_cap=6 ;;
  minimum) pool_position_min_shares_out=5 ;;
  wrong_bin) smoke_scope=full launchpad_initialization_bin=-1 ;;
  seed_cap) smoke_scope=full pool_bin_liquidity_cap=10 launchpad_seed_payment_amount=4 launchpad_seed_sale_amount=6 ;;
  dust) pool_position_base=1 pool_position_quote=0 ;;
  fractional) pool_position_quote=0 usdt_scale=1 swap_amount_in=1 pool_min_reserve_quote=0.1 router_bin_quote_in=1 ;;
esac

soraswap_asset_scale_for_definition() { print 0; }
soraswap_dlmm_book_snapshot() {
  jq -c '[{bin_id:0, result:[.result[4], .result[5], .result[7]]}]' <<<"$pool_before_swap_view_json"
}
view() {
  jq -cn --args '{ok:true,result:$ARGS.positional,normalized_result:($ARGS.positional | map(tonumber))}' "$@"
}
submit_contract_view() {
  local shares=4 bin=0 base=0 quote=0
  case "$3" in
    mirror_position)
      if [[ -z "$dlmm_runtime_position_add_tx_hash" ]]; then
        if [[ "$scenario" == existing || ( "$scenario" == existing_topup && "$5" == *route_topup* ) ]]; then
          view 1 0 7 0 0 0 0
        elif [[ "$scenario" == closed ]]; then
          view 1 0 0 0 0 0 1
        else
          view 0 0 0 0 0 0 0
        fi
        return
      fi
      if [[ "$scenario" == changed_at_add || ( "$scenario" == changed_at_swap && -n "$dlmm_swap_tx_hash" ) ||
            ( "$scenario" == changed_at_close && -n "$dlmm_collect_position_fees_tx_hash" ) ]]; then
        shares=4.0000000000000000000000000001
      fi
      if [[ "$scenario" == moved && -n "$dlmm_collect_position_fees_tx_hash" ]]; then bin=1; fi
      if [[ "$scenario" == fractional ]]; then shares=2; fi
      view 1 "$bin" "$shares" 0 0 0 0 ;;
    mirror_state)
      if [[ "$scenario" == fractional ]]; then
        if [[ -z "$dlmm_runtime_position_add_tx_hash" ]]; then
          view 1 0 0 1 0 0 0 0 0 0 0.1 2 0
        else
          view 1 0 0 1 2 1.2 3.2 3.2 0 0 0.1 2 0
        fi
        return
      fi
      if [[ "$scenario" == funded || "$scenario" == dust || ( "$scenario" == increased && -z "$budgeted" ) ]]; then base=10 quote=10; fi
      if [[ -n "$dlmm_runtime_position_add_tx_hash" ]]; then
        if [[ "$scenario" == stale_supply ]]; then
          view 1 0 0 1 2 6 8 8.0000000000000000000000000001 0 0 0 2 0
          return
        fi
        base=$((base + 2))
        quote=$((quote + 2 + dlmm_route_topup_quote))
      fi
      view 1 0 0 1 "$base" "$quote" "$((base+quote))" "$((base+quote))" 0 0 0 2 "$pool_bin_liquidity_cap" ;;
    quote_bin) jq -cn --arg out "$router_bin_quote_in" '{ok:true,result:$out}' ;;
    quote_direct) [[ "$4" == 50000000 ]] || return 1; jq -cn --arg out "$swap_amount_in" '{ok:true,result:$out}' ;;
    quote_position_fees) view 1 0 ;;
    *) return 1 ;;
  esac
}
call_contract_and_wait() { print -r -- "$3 $4" >&3; print tx; }
exec 3>&1
budgeted=""
'''

RUN = (
    FIXTURE
    + section("require_unused_dlmm_position() {", "assert_view_result_equals() {")
    + 'plan_public_dlmm_liquidity\nbudgeted=1\n'
    + section('plan_public_dlmm_liquidity "$dlmm_route_topup_quote"', "launchpad_token_creation_json=")
    + section('dlmm_runtime_position_payload_json="$(', 'source "$SORASWAP_ROOT/scripts/smoke_intent.sh"')
)


class PublicDlmmSmokeTests(unittest.TestCase):
    def test_readonly_bootstrap_preserves_large_reserves_and_fractional_liquidity(self):
        source = (ROOT / "scripts/smoke_public.sh").read_text()
        script = r'''
set -euo pipefail
SORASWAP_ROOT="$PWD" SORASWAP_IROHA_ROOT="$PWD"
source scripts/common.sh
config=fixture xor_id=xor usdt_id=usdt assert_bootstrap_state=1
soraswap_asset_scale_for_definition() { print 28 }
asset_definition_id_for_alias() { print -r -- "$2" }
SORASWAP_N3X_OPERATOR_BALANCE=9900
SORASWAP_POOL_ACTIVE_BIN=1 SORASWAP_POOL_SEED_BASE=18446744073709551617 SORASWAP_POOL_SEED_QUOTE=0
pool_position_base=1 pool_position_quote=0.0000000000000000000000000001
pool_fee_pips=0 pool_bin_step=100000 pool_impact_cap_bps=0
pool_min_reserve_base=0 pool_min_reserve_quote=0 pool_max_bins_per_swap=8 pool_bin_liquidity_cap=0
n3x_quote_view_json='{"ok":false,"error":"fixture diagnostic"}'
n3x_assert_view_json='{"ok":true,"result":"0","normalized_result":0}'
n3x_mirror_view_json="$2"
router_mirror_view_json='{"ok":true,"result":["1","0","0"],"normalized_result":[1,0,0]}'
pool_mirror_view_json="$1"
''' + source[source.index('n3x_quote_view_json="$(soraswap_exact_numeric_view'):
             source.index('# Preserve application-level view failures')] + r'''
jq -cn --argjson state "$decoded_state_ints" --argjson quote "$n3x_quote_view_json" '{$state,$quote}'
'''
        # Base is worth 1.1 quote in bin 1. At zero fees these differ by
        # exactly 0.1 times the base reserve, even with a single quote tick.
        pool = ["1", "1", "0", "100000", "18446744073709551618", "0.0000000000000000000000000001",
                "18446744073709551618.0000000000000000000000000001",
                "20291418481080506779.8000000000000000000000000001", "0", "0", "0", "8", "0"]
        # At a 1% fee the operator's 9900 n3x take 10000 of the three coins.
        funded = ["1", "3300.66", "3299.67", "3299.67", "9900", "100", "100", "100", "0", "3334", "3333", "3333"]
        for index, hub in [*((index, funded) for index in (None, 4, 6, 7, 12)),
                           ("hub", ["1", "0", "0", "0", "0", "100", "100", "0", "0", "3334", "3333", "3333"]),
                           ("hub", [*funded[:4], "9900.0000000000000000000000000001", *funded[5:]]),
                           ("hub", ["0", *funded[1:]])]:
            with self.subTest(index=index, hub=hub):
                wire = pool.copy()
                if index not in (None, "hub"):
                    wire[index] = {4: "18446744073709551617", 6: "18446744073709551618",
                                   7: "20291418481080506779.8", 12: "1"}[index]
                view = {"ok": True, "result": wire, "normalized_result": list(map(float, wire))}
                hub_view = {"ok": True, "result": hub, "normalized_result": list(map(float, hub))}
                result = subprocess.run(["zsh", "-f", "-c", script, "bootstrap", json.dumps(view), json.dumps(hub_view)],
                                        cwd=ROOT, env={"PATH": os.environ["PATH"]}, text=True, capture_output=True)
                if index is None:
                    self.assertEqual(result.returncode, 0, result.stderr)
                    data = json.loads(result.stdout, parse_float=Decimal)
                    self.assertEqual(data["state"]["soraswap_dlmm_pool_active_liquidity"], Decimal(pool[6]))
                    self.assertEqual(data["state"]["soraswap_dlmm_pool_active_share_supply"], Decimal(pool[7]))
                    self.assertEqual(data["quote"]["error"], "fixture diagnostic")
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("expected bootstrap values", result.stderr)

    def test_default_public_inputs_allow_zero_sided_seeds_and_nonnegative_amounts(self):
        for settings in [
            {},
            {"SORASWAP_POOL_SEED_NEXT_BASE": "0", "SORASWAP_POOL_SEED_FAR_QUOTE": "0",
             "SORASWAP_POOL_POSITION_QUOTE": "0", "SORASWAP_POOL_POSITION_MIN_SHARES_OUT": "0",
             "SORASWAP_COVER_SMOKE_LOWER_BOUND": "0", "SORASWAP_COVER_SMOKE_ARM_PRICE": "0"},
            {"SORASWAP_POOL_POSITION_BASE": "0", "SORASWAP_COVER_SMOKE_TRIGGER_PRICE": "0"},
            {"SORASWAP_POOL_POSITION_BASE": "-1"},
            {"SORASWAP_COVER_SMOKE_LOWER_BOUND": "-1"},
        ]:
            with self.subTest(settings=settings):
                result = subprocess.run(["zsh", "-f", "-c", INPUTS], cwd=ROOT, text=True, capture_output=True,
                                        timeout=30, env={"PATH": os.environ["PATH"], **settings})
                if "-1" in settings.values():
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(next(iter(settings)), result.stderr)
                else:
                    self.assertEqual(result.returncode, 0, result.stderr)

    def run_case(self, scenario, failure=None):
        result = subprocess.run(["zsh", "-c", RUN, "public-dlmm", scenario], cwd=ROOT,
                                text=True, capture_output=True, timeout=20)
        if failure is None:
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn(failure, result.stderr)
        return {name: json.loads(payload) for name, payload in
                (line.split(" ", 1) for line in result.stdout.splitlines())}

    def test_only_seeds_the_shortfall_after_the_runtime_deposit(self):
        funded = self.run_case("funded")
        self.assertEqual(list(funded), ["add_position_liquidity", "route_swap", "collect_position_fees",
                                        "remove_position_liquidity"])
        self.assertEqual(funded["add_position_liquidity"]["min_shares_out"], "4")
        self.assertEqual(funded["route_swap"]["min_out"], "5")
        self.assertEqual(funded["remove_position_liquidity"], {"position_id": "runtime_lp", "shares": "4"})
        empty = self.run_case("empty")
        self.assertEqual(list(empty)[:3], ["add_position_liquidity", "seed_bin", "route_swap"])
        self.assertEqual(empty["seed_bin"], {"position_id": "route_topup_fixture", "bin_id": "0",
                                            "base_amount": "0", "quote_amount": "4"})

    def test_invalid_plans_stop_before_the_first_deposit(self):
        for scenario, message in [
            ("existing", "unused DLMM position"), ("closed", "unused DLMM position"),
            ("existing_topup", "unused DLMM position"), ("reserved", "reserved DLMM"),
            ("cap", "insufficient input headroom"), ("minimum", "required shares"),
            ("increased", "preflight budget"), ("wrong_bin", "two-sided launchpad seed"),
            ("dust", "removal rounds to zero"), ("seed_cap", "launchpad seed exceeds the bin cap"),
        ]:
            with self.subTest(scenario=scenario):
                self.assertEqual(self.run_case(scenario, message), {})

    def test_pool_readiness_compares_exact_post_deposit_reserves_and_supply(self):
        calls = self.run_case("fractional")
        self.assertEqual(calls["seed_bin"]["quote_amount"], "1.2")
        self.assertEqual(calls["route_swap"]["min_out"], "1")
        stale = self.run_case("stale_supply", "DLMM route reserves")
        self.assertNotIn("route_swap", stale)

    def test_changed_position_stops_before_the_next_mutation(self):
        for scenario, forbidden in [
            ("changed_at_add", "seed_bin"), ("changed_at_swap", "collect_position_fees"),
            ("changed_at_close", "remove_position_liquidity"), ("moved", "remove_position_liquidity"),
        ]:
            with self.subTest(scenario=scenario):
                calls = self.run_case(scenario, "expected 4 shares in bin 0")
                self.assertIn("add_position_liquidity", calls)
                self.assertNotIn(forbidden, calls)
                self.assertNotIn("remove_position_liquidity", calls)
