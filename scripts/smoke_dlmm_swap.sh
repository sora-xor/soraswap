#!/bin/zsh

# Capture the exact pre-swap book once. The local lane removes LP shares before
# inspecting the pool. The public lane closes its position after that inspection.
router_bin_quote_payload="$(soraswap_dlmm_base_bin_quote_payload "$pool_before_swap_view_json" "$router_bin_quote_in")"
pool_live_active_bin="$(jq -er '.bin_id' <<<"$router_bin_quote_payload")"
pool_live_swap_bins_before_json="$(soraswap_dlmm_book_snapshot "$config" "$dlmm_pool_contract" "$SORASWAP_SMOKE_GAS_LIMIT" "$pool_live_active_bin" "$launchpad_initialization_bin")"
pool_position_before_swap_view_json="$(submit_contract_view_expect \
  "$config" "$dlmm_pool_contract" mirror_position "$SORASWAP_SMOKE_GAS_LIMIT" \
  "$(jq -cn --arg position_id "$pool_position_id" '{position_id: $position_id}')" \
  '.ok == true and .result[0] == 1 and .result[2] > 0' "funded DLMM position $pool_position_id")"
pool_position_bin_before_swap="$(jq -er '.result[1]' <<<"$pool_position_before_swap_view_json")"
pool_position_shares_before_swap="$(jq -er '.result[2]' <<<"$pool_position_before_swap_view_json")"
if [[ -n "${dlmm_runtime_expected_shares:-}" ]]; then
  soraswap_require_dlmm_position "$pool_position_before_swap_view_json" "$pool_position_id" "$dlmm_runtime_bin" "$dlmm_runtime_expected_shares"
fi
base_scale="$(soraswap_asset_scale_for_definition "$config" "$xor_id")"

dlmm_smoke_forecast() {
  local seed_base="$1" seed_quote="$2" seed_shares="$3"
  shift 3
  python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" swap \
    --base-scale "$base_scale" --quote-scale "$usdt_scale" \
    --active "$pool_live_active_bin" --step "$pool_bin_step" --max-bins "$pool_max_bins_per_swap" \
    --impact-cap "$pool_impact_cap_bps" --cap "$pool_bin_liquidity_cap" --fee "$pool_fee_pips" \
    --min-quote "$pool_min_reserve_quote" --amount "$swap_amount_in" \
    --position-bin "$pool_position_bin_before_swap" --position-shares "$pool_position_shares_before_swap" \
    --removed "$dlmm_remove_before_mirror" \
    --launchpad "$launchpad_initialization_bin" "$seed_base" "$seed_quote" "$seed_shares" "$@" \
    <<<"$pool_live_swap_bins_before_json"
}

# Also preview the two-sided seed before signing. Only the later activation
# supplies an observed share count to compare with the deposit calculation.
if [[ "$smoke_scope" == foundation ]]; then
  dlmm_pre_swap_forecast="$(dlmm_smoke_forecast 0 0 0)"
else
  dlmm_pre_swap_forecast="$(dlmm_smoke_forecast "$launchpad_seed_payment_amount" "$launchpad_seed_sale_amount" 0 --preview-launchpad)"
fi
read -r _ dlmm_swap_min_out _ <<<"$dlmm_pre_swap_forecast"
router_bin_quote_expected="$(python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" bin-quote \
  --base-scale "$base_scale" --quote-scale "$usdt_scale" <<<"$router_bin_quote_payload")"
router_bin_quote_view_json="$(submit_contract_view "$config" "$dlmm_router_contract" quote_bin "$SORASWAP_SMOKE_GAS_LIMIT" "$router_bin_quote_payload")"
if ! jq -e --arg expected "$router_bin_quote_expected" '.ok == true and .result == $expected' \
    <<<"$router_bin_quote_view_json" >/dev/null; then
  echo "DLMM quote_bin differs from the expected sample output $router_bin_quote_expected" >&2
  exit 1
fi

# The sample may be smaller than the route or touch only its first bin.
# Quote and submit the same full route, preserving every output digit.
dlmm_swap_payload="$(jq -cn --arg amount_in "$swap_amount_in" --arg min_out "$dlmm_swap_min_out" \
  '{amount_in: $amount_in, input_is_base: "1", min_out: $min_out}')"
# IVM charges for the entire pool artifact before the nested view executes.
# Use the read-only ceiling here. The signed swap still simulates its own limit.
dlmm_direct_quote_gas="$(soraswap_nested_call_gas_ceiling)"
dlmm_direct_quote_view_json="$(submit_contract_view "$config" "$dlmm_router_contract" quote_direct "$dlmm_direct_quote_gas" "$dlmm_swap_payload")"
if ! jq -e --arg expected "$dlmm_swap_min_out" '.ok == true and .result == $expected' \
    <<<"$dlmm_direct_quote_view_json" >/dev/null; then
  echo "DLMM quote_direct differs from the expected full output $dlmm_swap_min_out" >&2
  exit 1
fi
dlmm_swap_tx_hash="$(call_contract_and_wait "$config" "$dlmm_router_contract" route_swap "$dlmm_swap_payload")"
