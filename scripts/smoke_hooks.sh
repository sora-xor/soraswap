#!/bin/zsh

# schedule_twamm takes custody of one full XOR slice. Check admission before
# writing either policy or placing the accompanying limit order.
twamm_order_state_payload_json="$(jq -cn --arg id "$dlmm_twamm_order_id" '{order_id: $id}')"
twamm_before="$(submit_contract_view "$config" "$dlmm_hooks_manager_contract" twamm_order_state \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$twamm_order_state_payload_json")"
if ! jq -e '.ok and .result == ["0","0","0","0","0","0","0","0","0"]' <<<"$twamm_before" >/dev/null; then
  echo "TWAMM smoke requires an unused order ID, got $dlmm_twamm_order_id" >&2
  exit 1
fi
twamm_limits="$(submit_contract_view "$config" "$dlmm_hooks_manager_contract" twamm_limits "$SORASWAP_SMOKE_GAS_LIMIT" \
  | jq -ce 'select(.ok and (.result | type == "array" and length == 4)) | .result')"
soraswap_hook_amounts --limits "$twamm_limits"
twamm_trigger_before="$(submit_contract_view "$config" "$dlmm_hooks_manager_contract" twamm_trigger_state "$SORASWAP_SMOKE_GAS_LIMIT")"
if ! jq -e '.ok and (.result | length == 7 and .[0] == "1" and (.[4] | tonumber | . >= 0 and . < 64))' \
    <<<"$twamm_trigger_before" >/dev/null; then
  echo "TWAMM smoke requires an enabled manager and a free order slot" >&2
  exit 1
fi
# The native tick skips a slice below the minimum. Check the same full route
# against the current book before committing any input to the manager.
twamm_quote="$(submit_contract_view "$config" "$dlmm_router_contract" quote_direct "$(soraswap_nested_call_gas_ceiling)" "$(
  jq -cn --arg amount "$dlmm_hook_amount_in" '{amount_in: $amount, input_is_base: "1", min_out: "0"}'
)" | jq -er 'select(.ok) | .result')"
if ! numeric_gte "$twamm_quote" "$dlmm_hook_min_out"; then
  echo "current TWAMM slice quote $twamm_quote is below the smoke minimum $dlmm_hook_min_out" >&2
  exit 1
fi

dlmm_policy_payload="$(jq -cn --arg id "$dlmm_hook_id" '{hook_id: $id}')"
dlmm_policy_before="$(submit_contract_view "$config" "$dlmm_hooks_manager_contract" hook_policy \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$dlmm_policy_payload")"
dlmm_policy_wire="$(jq -cn --args '$ARGS.positional' 1 "$dlmm_hook_phase" "$dlmm_hook_max_fee_pips" 1)"
if ! jq -e --argjson expected "$dlmm_policy_wire" '.ok and (.result == ["0","0","0","0"] or .result == $expected)' \
    <<<"$dlmm_policy_before" >/dev/null; then
  echo "DLMM smoke cannot replace a different hook policy at $dlmm_hook_id" >&2
  exit 1
fi
source "$SORASWAP_ROOT/scripts/smoke_disabled_hook.sh"
dlmm_configure_hook_tx_hash="$(call_contract_and_wait "$config" "$dlmm_hooks_manager_contract" configure_hook_policy "$(
  jq -c --arg phase "$dlmm_hook_phase" --arg fee "$dlmm_hook_max_fee_pips" \
    '. + {phase: $phase, max_fee_pips: $fee, enabled: "1"}' <<<"$dlmm_policy_payload"
)")"
submit_contract_view_expect "$config" "$dlmm_hooks_manager_contract" hook_policy "$SORASWAP_SMOKE_GAS_LIMIT" \
  "$dlmm_policy_payload" ".ok and .wire_result == $dlmm_policy_wire" "enabled DLMM hook $dlmm_hook_id" >/dev/null
dlmm_hook_quote_payload="$(jq -cn --arg order "$dlmm_limit_order_id" '{order_id: $order}')"
dlmm_place_limit_order_tx_hash="$(call_contract_and_wait "$config" "$dlmm_hooks_manager_contract" place_limit_order "$(
  jq -c --arg hook "$dlmm_hook_id" --arg amount "$dlmm_hook_amount_in" --arg minimum "$dlmm_hook_min_out" \
    '. + {hook_id: $hook, amount_in: $amount, min_out: $minimum}' <<<"$dlmm_hook_quote_payload"
)")"
dlmm_record_execution_tx_hash="$(call_contract_and_wait "$config" "$dlmm_hooks_manager_contract" record_execution "$(
  jq -c --arg amount "$dlmm_hook_amount_in" --arg output "$dlmm_hook_amount_out" \
    '. + {amount_in: $amount, amount_out: $output}' <<<"$dlmm_hook_quote_payload"
)")"
dlmm_hook_quote_wire="$(jq -cn --args '$ARGS.positional' "$dlmm_hook_amount_in" "$dlmm_hook_min_out" \
  "$dlmm_hook_amount_in" "$dlmm_hook_amount_out" 1)"
dlmm_hook_quote_view_json="$(submit_contract_view_expect "$config" "$dlmm_hooks_manager_contract" quote_hooked_swap \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$dlmm_hook_quote_payload" ".ok and .wire_result == $dlmm_hook_quote_wire" \
  "DLMM hook quote for $dlmm_limit_order_id")"

twamm_schedule_height="$(soraswap_current_block_height "$config")"
twamm_plan="$(soraswap_hook_amounts --limits "$twamm_limits" --block "$twamm_schedule_height")"
read -r twamm_start_slot twamm_first_next_slot <<<"$twamm_plan"
dlmm_schedule_twamm_tx_hash="$(call_contract_and_wait "$config" "$dlmm_hooks_manager_contract" schedule_twamm "$(
  jq -c --arg amount "$dlmm_hook_amount_in" --arg minimum "$dlmm_hook_min_out" \
    --arg interval "$dlmm_hook_interval_slots" --arg start "$twamm_start_slot" \
    '. + {input_is_base: "1", total_in: $amount, slice_in: $amount, min_total_out: $minimum,
          interval_slots: $interval, start_slot: $start}' <<<"$twamm_order_state_payload_json"
)")"
# The native trigger can finish before the first read. Compare the original
# strings, including actual output and slot bounds beyond jq numeric precision.
twamm_scheduled_wire="$(jq -cn --args '$ARGS.positional' 1 "$dlmm_hook_amount_in" "$dlmm_hook_amount_in" \
  0 0 0 "$twamm_start_slot" "$dlmm_hook_interval_slots" 1)"
twamm_order_state_view_json="$(submit_contract_view_expect "$config" "$dlmm_hooks_manager_contract" twamm_order_state \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$twamm_order_state_payload_json" \
  ".ok and (.wire_result as \$order | \$order == $twamm_scheduled_wire or
    ((\$order | length) == 9 and \$order[:4] == [\"1\",\"$dlmm_hook_amount_in\",\"0\",\"$dlmm_hook_amount_in\"]
     and \$order[5] == \"0\" and \$order[7:] == [\"$dlmm_hook_interval_slots\",\"3\"]))" \
  "DLMM TWAMM order state for $dlmm_twamm_order_id")"
if [[ "$(jq -r '.result[8]' <<<"$twamm_order_state_view_json")" == 3 ]]; then
  if ! numeric_gte "$(jq -er '.result[4]' <<<"$twamm_order_state_view_json")" "$dlmm_hook_min_out" ||
     ! numeric_gte "$(jq -er '.result[6]' <<<"$twamm_order_state_view_json")" "$twamm_first_next_slot"; then
    echo "completed TWAMM order has insufficient output or an early next slot" >&2
    exit 1
  fi
fi
