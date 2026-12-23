#!/bin/zsh

# The maker and taker are the signer. Check the bound custody account before
# opening and measure this escrow's deposit separately from other makers' funds.
conditional_escrow_custody="$(contract_subject_account_for_literal "$config" "$escrow_conditional_escrow_contract")"
conditional_escrow_binding="$(submit_contract_view "$config" "$escrow_conditional_escrow_contract" escrow_config "$SORASWAP_SMOKE_GAS_LIMIT")"
if ! jq -e --arg custody "$conditional_escrow_custody" --arg signer "$SORASWAP_AUTHORITY" \
    '.ok == true and .result == $custody and $custody != $signer' <<<"$conditional_escrow_binding" >/dev/null; then
  echo "conditional escrow requires the contract subject as custody, separate from the signer" >&2
  exit 1
fi
conditional_escrow_state_payload_json="$(jq -cn --arg escrow_id "$conditional_escrow_id" '{escrow_id: $escrow_id}')"
conditional_escrow_before="$(submit_contract_view "$config" "$escrow_conditional_escrow_contract" escrow_state \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$conditional_escrow_state_payload_json")"
if ! jq -e '.ok == true and .result == ["0","0","0","0","0","0"]' <<<"$conditional_escrow_before" >/dev/null; then
  echo "conditional escrow smoke requires an unused ID, got $conditional_escrow_id" >&2
  exit 1
fi

# Check the trigger settings before funds move. A permission grant may itself
# consume a block, so sample the height only after the grant has committed.
conditional_escrow_completion_timeout_ms="${SORASWAP_TRIGGER_COMPLETION_TIMEOUT_MS:-30000}"
soraswap_require_nonnegative_integer_setting SORASWAP_TRIGGER_COMPLETION_TIMEOUT_MS "$conditional_escrow_completion_timeout_ms"
conditional_escrow_completion_warmup_seconds="$(soraswap_trigger_completion_capture_warmup_seconds)"
soraswap_require_nonnegative_integer_setting SORASWAP_TRIGGER_EXECUTE_TIMEOUT_MS "${SORASWAP_TRIGGER_EXECUTE_TIMEOUT_MS:-0}"
soraswap_require_positive_integer_setting SORASWAP_TRIGGER_EXECUTE_POLL_INTERVAL_MS "${SORASWAP_TRIGGER_EXECUTE_POLL_INTERVAL_MS:-1000}"
ensure_can_execute_trigger_permission "$config" "$SORASWAP_AUTHORITY" "soraswap_escrow_settle"
conditional_escrow_balance_before="$(asset_value_for_account "$config" usdt#soraswap.universal "$conditional_escrow_custody")"
conditional_escrow_block="$(soraswap_current_block_height "$config")"
conditional_escrow_plan="$(python3 "$SORASWAP_ROOT/scripts/smoke_escrow.py" \
  "$conditional_escrow_amount" "$conditional_escrow_condition_code" "$conditional_escrow_expiry_offset_slots" "$usdt_scale" \
  --before "$conditional_escrow_block" "$conditional_escrow_balance_before")"
read -r conditional_escrow_min_slot conditional_escrow_expiry_slot conditional_escrow_funded <<<"$conditional_escrow_plan"

conditional_escrow_execute_args_json="$(jq -c --arg code "$conditional_escrow_condition_code" \
  '. + {condition_code: $code}' <<<"$conditional_escrow_state_payload_json")"
conditional_escrow_open_tx_hash="$(call_contract_and_wait "$config" "$escrow_conditional_escrow_contract" open_escrow "$(
  jq -c --arg taker "$SORASWAP_AUTHORITY" --arg asset "$usdt_id" --arg amount "$conditional_escrow_amount" \
    --arg expiry "$conditional_escrow_expiry_slot" '. + {taker: $taker, asset: $asset, amount: $amount, expiry_slot: $expiry}' \
    <<<"$conditional_escrow_execute_args_json"
)")"
if ! wait_for_asset_balance "$config" usdt#soraswap.universal "$conditional_escrow_custody" "$conditional_escrow_funded" >/dev/null; then
  echo "unexpected USDT custody balance after opening escrow $conditional_escrow_id" >&2
  exit 1
fi

conditional_escrow_completion_file="$(mktemp "${TMPDIR:-/tmp}/soraswap-escrow-completion.XXXXXX")"
conditional_escrow_completion_err_file="$(mktemp "${TMPDIR:-/tmp}/soraswap-escrow-completion-err.XXXXXX")"
soraswap_start_trigger_completion_capture \
  "$config" \
  "soraswap_escrow_settle" \
  "$conditional_escrow_completion_timeout_ms" \
  1 \
  "$conditional_escrow_completion_file" \
  "$conditional_escrow_completion_err_file"
conditional_escrow_completion_pid="$SORASWAP_TRIGGER_COMPLETION_CAPTURE_PID"
sleep "$conditional_escrow_completion_warmup_seconds"
conditional_escrow_execute_tx_hash="$(soraswap_execute_trigger "$config" "soraswap_escrow_settle" "$conditional_escrow_execute_args_json")"
conditional_escrow_completion_json_file="$(mktemp "${TMPDIR:-/tmp}/soraswap-escrow-completion-json.XXXXXX")"
soraswap_finish_trigger_completion_capture \
  "$conditional_escrow_completion_pid" \
  "soraswap_escrow_settle" \
  "$conditional_escrow_completion_timeout_ms" \
  1 \
  "$conditional_escrow_completion_file" \
  "$conditional_escrow_completion_err_file" \
  > "$conditional_escrow_completion_json_file"
conditional_escrow_completion_json="$(cat "$conditional_escrow_completion_json_file")"
rm -f \
  "$conditional_escrow_completion_file" \
  "$conditional_escrow_completion_err_file" \
  "$conditional_escrow_completion_json_file"

# The last slot also records cancellations and refunds. Require status 2 and
# compare canonical positive integer strings by length, then lexicographically.
conditional_escrow_expected_wire="$(jq -cn --args '$ARGS.positional' 1 "$conditional_escrow_amount" \
  "$conditional_escrow_expiry_slot" "$conditional_escrow_condition_code" 2)"
conditional_escrow_state_view_json="$(submit_contract_view_expect \
  "$config" "$escrow_conditional_escrow_contract" escrow_state "$SORASWAP_SMOKE_GAS_LIMIT" \
  "$conditional_escrow_state_payload_json" \
  "def slot: [length, .];
    .ok == true and (.wire_result | length) == 6 and .wire_result[0:5] == $conditional_escrow_expected_wire
    and (.wire_result[5] | test(\"^[1-9][0-9]*$\"))
    and (.wire_result[5] | slot) >= (\"$conditional_escrow_min_slot\" | slot)
    and (.wire_result[5] | slot) <= (.wire_result[2] | slot)" \
  "accepted conditional escrow state for $conditional_escrow_id")"
if ! wait_for_asset_balance "$config" usdt#soraswap.universal "$conditional_escrow_custody" "$conditional_escrow_balance_before" >/dev/null; then
  echo "escrow $conditional_escrow_id did not return USDT custody to its opening balance" >&2
  exit 1
fi
