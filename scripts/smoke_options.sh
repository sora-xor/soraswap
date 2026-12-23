#!/bin/zsh

# Check the factory immediately before each purchase. A concurrent buyer
# can move the position counter while the earlier smoke modules run.
next_smoke_option_position() {
  submit_contract_view "$config" "$options_factory_contract" factory_config "$SORASWAP_SMOKE_GAS_LIMIT" |
    jq -er --arg asset "$usdt_id" --arg custody "$options_factory_contract_subject" \
      --arg oracle "$SORASWAP_ACTIVE_ORACLE_ACCOUNT" --argjson needed "$1" '
      select(.ok and .result[:4] == [$asset,$custody,$oracle,"0"] and .result[8] == "0") | .result[4]
      | select((tonumber > 0) and (tonumber + $needed <= 1000000000))' || {
    echo "options smoke needs the configured asset, custody, oracle, risk-on mode and $1 available position IDs" >&2
    return 1
  }
}

check_purchased_option() {
  local id="$1" series="$2" notional="$3" premium="$4" collateral="$5" expected
  expected="$(jq -cn --args '$ARGS.positional' 1 "$series" "$series" "$notional" "$premium" "$collateral" 1 0 0)" || return 1
  submit_contract_view_expect "$config" "$options_factory_contract" position_state "$SORASWAP_SMOKE_GAS_LIMIT" \
    "$(jq -cn --arg id "$id" '{position_id:$id}')" ".ok and .wire_result == $expected" \
    "funded option position $id" >/dev/null
}

# Both series must be usable before the first deposit. Refresh the expiry for
# each round immediately before funding it, after the earlier trades.
soraswap_prepare_smoke_series 2 check
next_smoke_option_position 2 >/dev/null
options_factory_treasury_before_result="$(submit_contract_view "$config" "$options_factory_contract" treasury_state \
  "$SORASWAP_SMOKE_GAS_LIMIT" | jq -ce 'select(.ok == true) | .result')"

soraswap_prepare_smoke_series 1 prepare
options_shout_fund_tx_hash="$(call_contract_and_wait "$config" "$options_factory_contract" fund_series_collateral "$(
  jq -cn --arg amount "$options_shout_collateral_locked" '{ series_id: "1", amount: $amount }'
)")"
options_shout_position_id="$(next_smoke_option_position 2)"
options_shout_buy_tx_hash="$(call_contract_and_wait "$config" "$options_factory_contract" buy_shout "$(
  jq -cn \
    --arg series_id "1" \
    --arg notional "$options_shout_notional" \
    '{ series_id: $series_id, notional: $notional }'
)")"
check_purchased_option "$options_shout_position_id" 1 "$options_shout_notional" "$options_shout_premium_paid" "$options_shout_collateral_locked"
soraswap_next_oracle_slot "$config" options_shout_record_oracle_slot
options_shout_record_tx_hash="$(soraswap_call_contract_as_oracle_and_wait "$config" "$options_factory_contract" publish_shout_mark "$(
  jq -cn \
    --arg position_id "$options_shout_position_id" \
    --arg mark_price_bps "$options_shout_record_mark_bps" \
    --arg oracle_slot "$options_shout_record_oracle_slot" \
    '{ position_id: $position_id, mark_price_bps: $mark_price_bps, oracle_slot: $oracle_slot, attestation_hash: "201" }'
)")"
soraswap_next_oracle_slot "$config" options_shout_exercise_oracle_slot
options_shout_final_mark_tx_hash="$(soraswap_call_contract_as_oracle_and_wait "$config" "$options_factory_contract" publish_shout_mark "$(
  jq -cn \
    --arg position_id "$options_shout_position_id" \
    --arg mark_price_bps "$options_shout_exercise_mark_bps" \
    --arg oracle_slot "$options_shout_exercise_oracle_slot" \
    '{ position_id: $position_id, mark_price_bps: $mark_price_bps, oracle_slot: $oracle_slot, attestation_hash: "202" }'
)")"
options_shout_exercise_tx_hash="$(call_contract_and_wait "$config" "$options_factory_contract" exercise_shout_position "$(
  jq -cn --arg position_id "$options_shout_position_id" '{ position_id: $position_id }'
)")"

soraswap_prepare_smoke_series 2 prepare
options_outperformance_fund_tx_hash="$(call_contract_and_wait "$config" "$options_factory_contract" fund_series_collateral "$(
  jq -cn --arg amount "$options_outperformance_collateral_locked" '{ series_id: "2", amount: $amount }'
)")"
options_outperformance_position_id="$(next_smoke_option_position 1)"
options_outperformance_buy_tx_hash="$(call_contract_and_wait "$config" "$options_factory_contract" buy_outperformance "$(
  jq -cn \
    --arg series_id "2" \
    --arg notional "$options_outperformance_notional" \
    '{ series_id: $series_id, notional: $notional }'
)")"
check_purchased_option "$options_outperformance_position_id" 2 "$options_outperformance_notional" "$options_outperformance_premium_paid" "$options_outperformance_collateral_locked"
soraswap_wait_for_block_height_at_least \
  "$config" \
  "$options_outperformance_expiry_slot" \
  "options outperformance expiry" \
  180 \
  1
soraswap_next_oracle_slot "$config" options_outperformance_settle_oracle_slot
options_outperformance_settle_tx_hash="$(soraswap_call_contract_as_oracle_and_wait "$config" "$options_factory_contract" settle_outperformance_series "$(
  jq -cn \
    --arg series_id "2" \
    --arg final_mark "$options_outperformance_final_mark_bps" \
    --arg final_quote_mark "$options_outperformance_final_quote_mark_bps" \
    --arg base_return_bps "$options_outperformance_final_mark_bps" \
    --arg quote_return_bps "$options_outperformance_final_quote_mark_bps" \
    --arg oracle_slot "$options_outperformance_settle_oracle_slot" \
    '{
      series_id: $series_id,
      final_mark: $final_mark,
      final_quote_mark: $final_quote_mark,
      base_return_bps: $base_return_bps,
      quote_return_bps: $quote_return_bps,
      oracle_slot: $oracle_slot,
      attestation_hash: "203"
    }'
)")"
options_outperformance_exercise_tx_hash="$(call_contract_and_wait "$config" "$options_factory_contract" exercise_outperformance_position "$(
  jq -cn --arg position_id "$options_outperformance_position_id" '{ position_id: $position_id }'
)")"
