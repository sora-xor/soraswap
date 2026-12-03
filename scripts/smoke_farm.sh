#!/bin/zsh

# Shared full-scope farm smoke. Capture committed slots so reward expectations use
# the same block heights as sync_slot(), claim() and unstake().
farm_position_payload="$(jq -cn --arg position "$farm_position" '{position:$position}')"
farm_before_view="$(submit_contract_view "$config" "$farms_farm_contract" mirror_position "$SORASWAP_SMOKE_GAS_LIMIT" "$farm_position_payload")"
if ! jq -e '.normalized_result[0] == 0' >/dev/null <<<"$farm_before_view"; then
  echo "smoke farm position already exists: $farm_position" >&2
  exit 1
fi
farm_stake_tx_hash="$(call_contract_and_wait "$config" "$farms_farm_contract" stake \
  "$(jq -c --arg amount "$farm_stake_amount" '. + {amount:$amount}' <<<"$farm_position_payload")")"
# Stake synchronizes past emissions before this smoke adds a fresh budget.
farm_fund_tx_hash="$(call_contract_and_wait "$config" "$farms_farm_contract" fund_rewards \
  "$(jq -cn --arg amount "$farm_reward_fund_amount" '{amount:$amount}')")"
farm_staked_view="$(submit_contract_view_expect "$config" "$farms_farm_contract" mirror_position \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$farm_position_payload" \
  ".ok and .result[0:4] == [1,$farm_stake_amount,0,0]" "new farm stake")"
farm_staked_state="$(submit_contract_view "$config" "$farms_farm_contract" farm_state "$SORASWAP_SMOKE_GAS_LIMIT" null)"
farm_stake_height="$(jq -er '.result[0]' <<<"$farm_staked_state")"
farm_remainder="$(jq -er '.result[3]' <<<"$farm_staked_state")"
farm_total_staked="$(jq -er '.result[4]' <<<"$farm_staked_view")"
farm_staked_budget="$(jq -er '.result[5]' <<<"$farm_staked_view")"
farm_distributed_before_claim="$(jq -er '.result[6]' <<<"$farm_staked_view")"
farm_reward_rate_live="$(jq -er '.result[7]' <<<"$farm_staked_view")"

farm_index_args=(--stake "$farm_stake_amount" --total-stake "$farm_total_staked"
  --budget "$farm_staked_budget" --rate "$farm_reward_rate_live" --index-remainder "$farm_remainder"
  --reward-scale "$reward_asset_scale")
farm_min_claim_elapsed="$(python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" farm-claim-delay "${farm_index_args[@]}")"
farm_unstake_gap=$(( farm_unstake_slot - farm_claim_slot ))
farm_claim_target=$(( farm_stake_height + farm_min_claim_elapsed ))
(( farm_claim_slot <= farm_claim_target )) || farm_claim_target=$farm_claim_slot
soraswap_wait_for_block_height_at_least "$config" "$farm_claim_target" "farm reward accrual"
farm_sync_claim_tx_hash="$(call_contract_and_wait "$config" "$farms_farm_contract" sync_slot null)"
farm_claim_tx_hash="$(call_contract_and_wait "$config" "$farms_farm_contract" claim "$farm_position_payload")"
farm_claim_state="$(submit_contract_view "$config" "$farms_farm_contract" farm_state "$SORASWAP_SMOKE_GAS_LIMIT" null)"
farm_claim_height="$(jq -er '.result[0]' <<<"$farm_claim_state")"
soraswap_wait_for_block_height_at_least "$config" "$(( farm_claim_height + farm_unstake_gap ))" "farm unstake"
farm_sync_unstake_tx_hash="$(call_contract_and_wait "$config" "$farms_farm_contract" sync_slot null)"
farm_unstake_tx_hash="$(call_contract_and_wait "$config" "$farms_farm_contract" unstake \
  "$(jq -c --arg amount "$farm_unstake_amount" '. + {amount:$amount}' <<<"$farm_position_payload")")"
farm_unstaked_state="$(submit_contract_view "$config" "$farms_farm_contract" farm_state "$SORASWAP_SMOKE_GAS_LIMIT" null)"
farm_unstake_height="$(jq -er '.result[0]' <<<"$farm_unstaked_state")"
farm_forecast="$(python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" farm "${farm_index_args[@]}" \
  --distributed "$farm_distributed_before_claim" --unstake "$farm_unstake_amount" \
  --claim-elapsed "$(( farm_claim_height - farm_stake_height ))" \
  --unstake-elapsed "$(( farm_unstake_height - farm_claim_height ))")"
read -r farm_expected_claim farm_expected_stake farm_expected_accrued farm_expected_total_staked \
  farm_expected_reward_budget farm_expected_reward_distributed <<<"$farm_forecast"
farm_mirror_view_json="$(submit_contract_view_expect "$config" "$farms_farm_contract" mirror_position \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$farm_position_payload" \
  ".ok and .result == [1,$farm_expected_stake,$farm_expected_accrued,$farm_expected_claim,$farm_expected_total_staked,$farm_expected_reward_budget,$farm_expected_reward_distributed,$farm_reward_rate_live]" \
  "farm post-claim unstake mirror for $farm_position")"
