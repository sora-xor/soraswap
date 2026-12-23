#!/bin/zsh

# Read back each committed observation before deciding whether to publish
# another one. A second observation on a claimable policy would be rejected.
cover_expect() {
  local entrypoint="$1" payload="$2" expected="$3"
  submit_contract_view_expect "$config" "$cover_policy_manager_contract" "$entrypoint" \
    "$SORASWAP_SMOKE_GAS_LIMIT" "$payload" ".ok and .wire_result == $expected" "cover $entrypoint"
}

cover_expect_policy() {
  local expected
  expected="$(jq -cn --args '$ARGS.positional' 1 "$cover_lower_bound" "$cover_upper_bound" "$cover_payout_amount" \
    "$cover_breach_duration_slots" "$cover_policy_required_observations" "$cover_notional" "$cover_premium_paid" \
    "$1" "$cover_elapsed" "$cover_count" "$2")" || return 1
  cover_expect policy_state "$cover_lookup" "$expected"
}

cover_next_id() {
  soraswap_cover_read next_policy_id | jq -er 'select(test("^[1-9][0-9]*$"))'
}

soraswap_prepare_cover_smoke
cover_needed="$(jq -er '.spend' <<<"$cover_plan")"
cover_wait_attempts="$(jq -er '.wait_attempts' <<<"$cover_plan")"
cover_balance="$(asset_value_for_account_id "$config" "$usdt_id" "$SORASWAP_AUTHORITY")"
if ! numeric_gte "$cover_balance" "$cover_needed"; then
  echo "cover smoke requires $cover_needed USDT for the reserve and premium" >&2
  exit 1
fi
cover_policy_id="$(cover_next_id)"
cover_reserve_topup_tx_hash=""
if [[ "$cover_reserve_topup" != 0 ]]; then
  cover_reserve_topup_tx_hash="$(call_contract_and_wait "$config" "$cover_policy_manager_contract" fund_reserve "$(
    jq -cn --arg amount "$cover_reserve_topup" '{amount:$amount}'
  )")"
  cover_expect reserve_state null "$(jq -c '.funded' <<<"$cover_plan")" >/dev/null
  cover_policy_id="$(cover_next_id)"
fi
cover_lookup="$(jq -cn --arg id "$cover_policy_id" '{policy_id:$id}')"
cover_register_tx_hash="$(call_contract_and_wait "$config" "$cover_policy_manager_contract" register_policy "$cover_policy_payload")"
cover_next_counter="$(python3 -c 'import sys; print(int(sys.argv[1])+1)' "$cover_policy_id")"
cover_expect next_policy_id null "\"$cover_next_counter\"" >/dev/null
cover_expect reserve_state null "$(jq -c '.locked' <<<"$cover_plan")" >/dev/null
cover_count=0 cover_elapsed=0
cover_expect_policy 1 0 >/dev/null
cover_registration_slot="$(soraswap_cover_read policy_schedule "$cover_lookup" | jq -er \
  --arg term "$cover_term_slots" --arg duration "$cover_breach_duration_slots" '
    select(.[1:4] == [$term,$duration,"0"] and (.[4] | tonumber > 0)) | .[0]')"
cover_due="$(soraswap_offset_block_height "$cover_registration_slot" 1)"
cover_slots=()
cover_attempt=0
while true; do
  cover_height="$(soraswap_offset_block_height "$cover_due" "$cover_oracle_lag")"
  soraswap_wait_for_block_height_at_least "$config" "$cover_height" "cover observation $cover_attempt" "$cover_wait_attempts" 1
  soraswap_observe_oracle_slot "$(soraswap_offset_block_height "$cover_due" -1)"
  soraswap_next_oracle_slot "$config" cover_slot
  cover_slots+=("$cover_slot")
  cover_progress="$(python3 "$SORASWAP_ROOT/scripts/smoke_cover.py" progress \
    --schedule "$cover_registration_slot" "$cover_term_slots" "$cover_breach_duration_slots" \
      "$cover_oracle_stale_slots" "$cover_claimable_observation_max_attempts" --slots "${cover_slots[@]}")"
  read -r cover_start cover_count cover_elapsed cover_phase cover_due <<<"$cover_progress"
  cover_price="$cover_trigger_price"
  if (( cover_attempt == 0 )); then
    cover_price="$cover_arm_price"
  fi
  cover_attestation=$(( 300 + cover_attempt ))
  cover_tx="$(soraswap_call_contract_as_oracle_and_wait "$config" "$cover_policy_manager_contract" record_observation "$(
    jq -c --arg price "$cover_price" --arg slot "$cover_slot" --arg hash "$cover_attestation" \
      '. + {observed_price:$price,oracle_slot:$slot,status_flags:"0",attestation_hash:$hash}' <<<"$cover_lookup"
  )")"
  if (( cover_attempt == 0 )); then
    cover_arm_tx_hash="$cover_tx"
  else
    cover_trigger_hashes="$(jq -c --arg key "cover_trigger_$cover_attempt" --arg tx "$cover_tx" \
      '.[$key] = $tx' <<<"$cover_trigger_hashes")"
  fi
  cover_expect policy_observation "$cover_lookup" "$(jq -cn --args '$ARGS.positional' \
    "$cover_price" "$cover_slot" "$cover_attestation" "$cover_start")" >/dev/null
  cover_expect_policy "$cover_phase" 0 >/dev/null
  [[ "$cover_phase" == 2 ]] && break
  cover_attempt=$(( cover_attempt + 1 ))
done
cover_claim_tx_hash="$(call_contract_and_wait "$config" "$cover_policy_manager_contract" route_claim "$cover_lookup")"
cover_policy_view_json="$(cover_expect_policy 3 "$cover_payout_amount")"
cover_reserve_expected_json="$(jq -c '.after | map(tonumber)' <<<"$cover_plan")"
cover_reserve_view_json="$(cover_expect reserve_state null "$(jq -c '.after' <<<"$cover_plan")")"
cover_schedule_json="$(jq -cn --argjson registration "$cover_registration_slot" --argjson term "$cover_term_slots" \
  --argjson stale "$cover_oracle_stale_slots" --args '
    {registration:$registration,term:$term,stale:$stale,oracle_slots:($ARGS.positional | map(tonumber))}
  ' "${cover_slots[@]}")"
