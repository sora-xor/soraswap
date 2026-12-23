#!/bin/zsh

# Shared full-scope farm smoke. Capture committed slots so reward expectations use
# the same block heights as sync_slot(), claim() and unstake().
farm_state_after() {
  local previous="$1" label="$2"
  # Compare positive wire integers by length and then lexically, including
  # heights beyond the signed shell arithmetic range.
  submit_contract_view_expect "$config" "$farms_farm_contract" farm_state "$SORASWAP_SMOKE_GAS_LIMIT" null \
    ".ok and (.wire_result[0] as \$h | [(\$h | length), \$h] > [${#previous}, \"$previous\"])" "farm $label height"
}

farm_position_payload="$(jq -cn --arg position "$farm_position" '{position:$position}')"
farm_before_view="$(submit_contract_view "$config" "$farms_farm_contract" mirror_position "$SORASWAP_SMOKE_GAS_LIMIT" "$farm_position_payload")"
if ! jq -e '.normalized_result[0] == 0' >/dev/null <<<"$farm_before_view"; then
  echo "smoke farm position already exists: $farm_position" >&2
  exit 1
fi
farm_stake_tx_hash="$(call_contract_and_wait "$config" "$farms_farm_contract" stake \
  "$(jq -c --arg amount "$farm_stake_amount" '. + {amount:$amount}' <<<"$farm_position_payload")")"
# Read the actual checkpoint. Rounding the farm's total carry again can
# underestimate the position's debt when the last emission used a different basis.
farm_debt_view="$(submit_contract_view_expect "$config" "$farms_farm_contract" position_reward_debt \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$farm_position_payload" '.ok and (.wire_result | length) == 2' "new farm position debt")"
farm_stake_index="$(jq -er '.result[0]' <<<"$farm_debt_view")"
farm_stake_debt="$(jq -er '.result[1]' <<<"$farm_debt_view")"
farm_staked_state="$(submit_contract_view "$config" "$farms_farm_contract" farm_state "$SORASWAP_SMOKE_GAS_LIMIT" null)"
farm_stake_height="$(jq -er '.result[0]' <<<"$farm_staked_state")"
farm_fund_tx_hash="$(call_contract_and_wait "$config" "$farms_farm_contract" fund_rewards \
  "$(jq -cn --arg amount "$farm_reward_fund_amount" '{amount:$amount}')")"
farm_funded_state="$(farm_state_after "$farm_stake_height" funding)"
farm_fund_height="$(jq -er '.result[0]' <<<"$farm_funded_state")"
farm_fund_index="$(jq -er '.result[2]' <<<"$farm_funded_state")"
farm_remainder="$(jq -er '.result[3]' <<<"$farm_funded_state")"
farm_staked_view="$(submit_contract_view_expect "$config" "$farms_farm_contract" mirror_position \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$farm_position_payload" \
  ".ok and .wire_result[0:4] == [\"1\",\"$farm_stake_amount\",\"0\",\"0\"]" "new farm stake")"
farm_total_staked="$(jq -er '.result[4]' <<<"$farm_staked_view")"
farm_staked_budget="$(jq -er '.result[5]' <<<"$farm_staked_view")"
farm_distributed_before_claim="$(jq -er '.result[6]' <<<"$farm_staked_view")"
farm_reward_rate_live="$(jq -er '.result[7]' <<<"$farm_staked_view")"

farm_index_args=(--stake "$farm_stake_amount" --total-stake "$farm_total_staked"
  --stake-index "$farm_stake_index" --stake-debt "$farm_stake_debt" --fund-index "$farm_fund_index"
  --budget "$farm_staked_budget" --rate "$farm_reward_rate_live" --index-remainder "$farm_remainder"
  --reward-scale "$reward_asset_scale")
farm_min_claim_elapsed="$(python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" farm-claim-delay "${farm_index_args[@]}")"
farm_claim_target="$(soraswap_offset_block_height "$farm_fund_height" "$farm_min_claim_elapsed")"
soraswap_block_height_gte "$farm_claim_target" "$farm_claim_slot" || farm_claim_target="$farm_claim_slot"
soraswap_wait_for_block_height_at_least "$config" "$farm_claim_target" "farm reward accrual"
farm_sync_claim_tx_hash="$(call_contract_and_wait "$config" "$farms_farm_contract" sync_slot null)"
farm_claim_tx_hash="$(call_contract_and_wait "$config" "$farms_farm_contract" claim "$farm_position_payload")"
farm_claim_state="$(farm_state_after "$farm_claim_target" claim)"
farm_claim_height="$(jq -er '.result[0]' <<<"$farm_claim_state")"
farm_unstake_target="$(soraswap_offset_block_height "$farm_claim_height" "$farm_unstake_slot" "-$farm_claim_slot")"
soraswap_wait_for_block_height_at_least "$config" "$farm_unstake_target" "farm unstake"
farm_sync_unstake_tx_hash="$(call_contract_and_wait "$config" "$farms_farm_contract" sync_slot null)"
farm_unstake_tx_hash="$(call_contract_and_wait "$config" "$farms_farm_contract" unstake \
  "$(jq -c --arg amount "$farm_unstake_amount" '. + {amount:$amount}' <<<"$farm_position_payload")")"
farm_unstaked_state="$(farm_state_after "$farm_unstake_target" unstake)"
farm_unstake_height="$(jq -er '.result[0]' <<<"$farm_unstaked_state")"
farm_claim_elapsed="$(soraswap_offset_block_height "$farm_claim_height" "-$farm_fund_height")"
farm_unstake_elapsed="$(soraswap_offset_block_height "$farm_unstake_height" "-$farm_claim_height")"
farm_forecast_args=("${farm_index_args[@]}" --distributed "$farm_distributed_before_claim"
  --unstake "$farm_unstake_amount" --claim-elapsed "$farm_claim_elapsed" --unstake-elapsed "$farm_unstake_elapsed")
farm_forecast="$(python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" farm "${farm_forecast_args[@]}")"
farm_forecast_inputs_json="$(jq -cn --args '
  $ARGS.positional as $args | reduce range(0; $args|length; 2) as $i
  ({}; .[$args[$i] | ltrimstr("--") | gsub("-"; "_")] = $args[$i+1])
' -- "${farm_forecast_args[@]}")"
read -r farm_expected_claim farm_expected_stake farm_expected_accrued farm_expected_total_staked \
  farm_expected_reward_budget farm_expected_reward_distributed <<<"$farm_forecast"
farm_expected_wire="$(jq -cn --args '$ARGS.positional' 1 "$farm_expected_stake" "$farm_expected_accrued" \
  "$farm_expected_claim" "$farm_expected_total_staked" "$farm_expected_reward_budget" \
  "$farm_expected_reward_distributed" "$farm_reward_rate_live")"
farm_mirror_view_json="$(submit_contract_view_expect "$config" "$farms_farm_contract" mirror_position \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$farm_position_payload" \
  ".ok and .wire_result == $farm_expected_wire" \
  "farm post-claim unstake mirror for $farm_position")"
# Retain all 28 decimal places for the runners' decoded state checks.
farm_mirror_view_json="$(jq -c '.normalized_result = (.result | map(tonumber))' <<<"$farm_mirror_view_json")"
