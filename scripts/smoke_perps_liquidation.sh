#!/bin/zsh

# Both runners start with an empty market and open a single liquidation
# candidate. Confirm the effect of each pass before moving the price again.
perps_pass_payload="$(jq -cn --arg limit "$perps_liquidation_scan_limit" '{market_id:"1",max_positions:$limit}')"
run_perps_smoke_pass() {
  call_contract_and_wait "$config" "$perps_engine_contract" run_liquidation_pass "$perps_pass_payload"
}

expect_perps_smoke_pass() {
  submit_contract_view_expect "$config" "$perps_engine_contract" liquidation_state \
    "$SORASWAP_SMOKE_GAS_LIMIT" '{"market_id":"1"}' ".ok and .result == $2" "perps $1 pass"
}

publish_perps_market_oracle perps_liquidation_queue_oracle_tx_hash \
  "$perps_liquidation_stress_mark_price_bps" "$perps_liquidation_stress_mark_price_bps" 171
perps_liquidation_queue_tx_hash="$(run_perps_smoke_pass)"
perps_liquidation_queue_state_view_json="$(expect_perps_smoke_pass queue '[1,0,1,1,1,0,0]')"

publish_perps_market_oracle perps_liquidation_recover_oracle_tx_hash \
  "$perps_liquidation_healthy_mark_price_bps" "$perps_liquidation_healthy_mark_price_bps" 172
perps_liquidation_recover_tx_hash="$(run_perps_smoke_pass)"
perps_liquidation_recovery_state_view_json="$(expect_perps_smoke_pass recovery '[1,0,0,1,0,1,0]')"
perps_recovery_position_payload_json="$(jq -cn --arg id "$perps_liquidation_position_id" '{position_id:$id}')"
perps_recovery_expected_json="$(soraswap_perps_expected_position_state 1 "$perps_entry_price_bps" \
  "$perps_liquidation_healthy_mark_price_bps" "$perps_size" "$perps_liquidation_collateral" 0)"
perps_recovery_position_state_view_json="$(submit_contract_view_expect \
  "$config" "$perps_engine_contract" position_state "$SORASWAP_SMOKE_GAS_LIMIT" "$perps_recovery_position_payload_json" \
  ".ok and .result == $perps_recovery_expected_json" "perps recovered position $perps_liquidation_position_id")"
perps_recovery_position_liquidation_view_json="$(submit_contract_view_expect \
  "$config" "$perps_engine_contract" position_liquidation_state "$SORASWAP_SMOKE_GAS_LIMIT" "$perps_recovery_position_payload_json" \
  '.ok and .result == [0,0,0]' "perps cleared liquidation $perps_liquidation_position_id")"

publish_perps_market_oracle perps_liquidation_requeue_oracle_tx_hash \
  "$perps_liquidation_stress_mark_price_bps" "$perps_liquidation_stress_mark_price_bps" 173
perps_liquidation_requeue_tx_hash="$(run_perps_smoke_pass)"
perps_liquidation_requeue_state_view_json="$(expect_perps_smoke_pass requeue '[1,0,1,1,1,0,0]')"

publish_perps_market_oracle perps_liquidation_execute_oracle_tx_hash \
  "$perps_liquidation_stress_mark_price_bps" "$perps_liquidation_stress_mark_price_bps" 174
perps_liquidation_execute_tx_hash="$(run_perps_smoke_pass)"
# A subsequent native tick can replace these counters with an empty scan.
perps_liquidation_execute_state_view_json="$(expect_perps_smoke_pass execute '[0,0,0,1,0,0,1]')"
perps_funding_balance_view_json="$(submit_contract_view_expect "$config" "$perps_engine_contract" \
  funding_balance_state "$SORASWAP_SMOKE_GAS_LIMIT" null ".ok and .wire_result == $perps_funding_balance_expected" \
  "perps reserved funding and general surplus after settlement")"
