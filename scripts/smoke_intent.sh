#!/bin/zsh

# The signer both opens and fills this intent. Only the XOR escrow moves.
intent_custody="$(contract_subject_account_for_literal "$config" "$intents_settlement_router_contract")"
intent_binding="$(submit_contract_view "$config" "$intents_settlement_router_contract" router_config "$SORASWAP_SMOKE_GAS_LIMIT")"
if ! jq -e --arg custody "$intent_custody" --arg fees "$vault_account" --arg signer "$SORASWAP_AUTHORITY" \
    '.ok == true and .result == [$custody, $fees] and $custody != $signer and $custody != $fees' \
    <<<"$intent_binding" >/dev/null; then
  echo "intent router custody and treasury must match the bootstrap binding and allow a self-fill" >&2
  exit 1
fi
intent_state_payload_json="$(jq -cn --arg intent_id "$intent_smoke_id" '{intent_id: $intent_id}')"
intent_before_view="$(submit_contract_view "$config" "$intents_settlement_router_contract" intent_state "$SORASWAP_SMOKE_GAS_LIMIT" "$intent_state_payload_json")"
if ! jq -e '.ok == true and .result == ["0","0","0","0","0","0","0","0","0","0"]' <<<"$intent_before_view" >/dev/null; then
  echo "intent smoke requires an unused ID, got $intent_smoke_id" >&2
  exit 1
fi
intent_custody_before="$(asset_value_for_account "$config" "$SORASWAP_BASE_ASSET_ALIAS" "$intent_custody")"
intent_current_slot="$(soraswap_current_block_height "$config")"
intent_plan="$(soraswap_intent_amounts --block "$intent_current_slot" --custody "$intent_custody_before")"
read -r intent_expected_fee intent_deadline_slot intent_escrow_balance <<<"$intent_plan"
intent_open_payload_json="$(jq -cn \
  --arg id "$intent_smoke_id" --arg input "$xor_id" --arg output "$usdt_id" \
  --arg amount "$intent_amount_in" --arg minimum "$intent_min_out" --arg bps "$intent_solver_fee_bps" \
  --arg deadline "$intent_deadline_slot" --arg nonce "$intent_nonce" \
  '{intent_id: $id, input_asset: $input, output_asset: $output, amount_in: $amount,
    min_out: $minimum, solver_fee_bps: $bps, deadline_slot: $deadline, nonce: $nonce}')"
intent_fill_payload_json="$(jq -c --arg amount "$intent_amount_out" '. + {amount_out: $amount}' <<<"$intent_state_payload_json")"
intent_open_tx_hash="$(call_contract_and_wait "$config" "$intents_settlement_router_contract" open_intent "$intent_open_payload_json")"
if ! wait_for_asset_balance "$config" "$SORASWAP_BASE_ASSET_ALIAS" "$intent_custody" "$intent_escrow_balance" >/dev/null; then
  echo "unexpected XOR custody balance after opening intent $intent_smoke_id" >&2
  exit 1
fi

# Complete the fill before the replay probe. The ID remains registered after
# settlement and the negative transaction no longer consumes the fill window.
intent_fill_tx_hash="$(call_contract_and_wait "$config" "$intents_settlement_router_contract" fill_intent "$intent_fill_payload_json")"
intent_expected_wire="$(jq -cn --args '$ARGS.positional' 1 2 "$intent_amount_in" "$intent_min_out" \
  "$intent_solver_fee_bps" "$intent_deadline_slot" "$intent_nonce" 1 "$intent_amount_out" "$intent_expected_fee")"
intent_state_view_json="$(submit_contract_view_expect \
  "$config" "$intents_settlement_router_contract" intent_state "$SORASWAP_SMOKE_GAS_LIMIT" "$intent_state_payload_json" \
  ".ok == true and .wire_result == $intent_expected_wire" "filled intent state for $intent_smoke_id")"
if ! wait_for_asset_balance "$config" "$SORASWAP_BASE_ASSET_ALIAS" "$intent_custody" "$intent_custody_before" >/dev/null; then
  echo "intent $intent_smoke_id did not return XOR custody to its opening balance" >&2
  exit 1
fi
intent_replay_rejection="$(expect_contract_call_rejection "IntentSettlementRouter::IntentError::IntentAlreadyExists (3)" \
  "$intents_settlement_router_contract" open_intent "$intent_open_payload_json")"
