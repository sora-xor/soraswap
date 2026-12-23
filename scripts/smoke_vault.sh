#!/bin/zsh

# Both runners use the bootstrap vault. Compare exact wire quantities throughout.
vault_payload_json="$(jq -cn --arg vault_id "$vault_smoke_id" '{vault_id: $vault_id}')"
vault_request_payload_json="$(jq -cn --arg request_id "$vault_redeem_request_id" '{request_id: $request_id}')"
vault_state_before_view_json="$(submit_contract_view "$config" "$vaults_manager_contract" vault_state "$SORASWAP_SMOKE_GAS_LIMIT" "$vault_payload_json")"
vn3x_scale="$(soraswap_asset_scale_for_definition "$config" "$vn3x_id")"
vault_pending_assets_before="$(submit_contract_view "$config" "$vaults_manager_contract" vault_pending_assets \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$vault_payload_json" | jq -er 'select(.ok == true) | .result')"
vault_plan="$(python3 "$SORASWAP_ROOT/scripts/smoke_vault.py" "$vault_deposit_amount" "$vault_redeem_shares" \
  --scales "$n3x_scale" "$vn3x_scale" --before "$(jq -ce 'select(.ok == true) | .result' <<<"$vault_state_before_view_json")" \
  --pending-before "$vault_pending_assets_before")"
vault_funded_expected_wire="$(jq -ce '.funded_state' <<<"$vault_plan")"
vault_state_expected_wire="$(jq -ce '.requested_state' <<<"$vault_plan")"
vault_pending_expected_wire="$(jq -ce '.pending_requested' <<<"$vault_plan")"
vault_binding_view="$(submit_contract_view "$config" "$vaults_manager_contract" vault_binding "$SORASWAP_SMOKE_GAS_LIMIT" "$vault_payload_json")"
if ! jq -e --arg underlying "$n3x_id" --arg share "$vn3x_id" --arg custody "$vaults_manager_contract_subject" \
    --arg signer "$SORASWAP_AUTHORITY" \
    '.ok and .result == [$underlying, $share, $custody] and $signer != $custody' <<<"$vault_binding_view" >/dev/null; then
  echo "vault $vault_smoke_id must hold n3x, mint vn3x and use manager custody distinct from the signer" >&2
  exit 1
fi

# Even claimed IDs remain registered. Avoid depositing before a guaranteed rejection.
vault_request_before="$(submit_contract_view "$config" "$vaults_manager_contract" request_state "$SORASWAP_SMOKE_GAS_LIMIT" "$vault_request_payload_json")"
if ! jq -e '.ok and .result == ["0","0","0"]' <<<"$vault_request_before" >/dev/null; then
  echo "vault redemption request $vault_redeem_request_id is already registered" >&2
  exit 1
fi
vault_share_asset_rejection="$(expect_contract_call_rejection "VaultManager::VaultError::ShareAssetAlreadyBound (22)" "$vaults_manager_contract" register_vault "$(
  jq -cn --arg vault_id "$vault_rejected_id" --arg underlying_asset "$n3x_id" --arg share_asset "$vn3x_id" \
    --arg custody_account "$vaults_manager_contract_subject" \
    '{vault_id: $vault_id, underlying_asset: $underlying_asset, share_asset: $share_asset,
      custody_account: $custody_account, strategy_code: "1", async_redeem: "1"}'
)")"
vault_share_mint_rejection="$(expect_contract_call_rejection "VaultManager::VaultError::ShareAssetIsUnderlying (26)" "$vaults_manager_contract" register_vault "$(
  jq -cn --arg vault_id "$vault_minting_rejected_id" --arg underlying_asset "$usdt_id" --arg share_asset "$n3x_id" \
    --arg custody_account "$vaults_manager_contract_subject" \
    '{vault_id: $vault_id, underlying_asset: $underlying_asset, share_asset: $share_asset,
      custody_account: $custody_account, strategy_code: "1", async_redeem: "1"}'
)")"
vault_deposit_tx_hash="$(call_contract_and_wait "$config" "$vaults_manager_contract" deposit "$(
  jq -c --arg amount "$vault_deposit_amount" '. + {amount: $amount}' <<<"$vault_payload_json"
)")"
vault_funded_state="$(submit_contract_view_expect "$config" "$vaults_manager_contract" vault_state \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$vault_payload_json" ".ok and .wire_result == $vault_funded_expected_wire" \
  "vault deposit $vault_smoke_id" | jq -ce '.result')"
vault_request_redeem_tx_hash="$(call_contract_and_wait "$config" "$vaults_manager_contract" request_redeem "$(
  jq -c --arg request_id "$vault_redeem_request_id" --arg shares "$vault_redeem_shares" \
    '. + {request_id: $request_id, shares: $shares}' <<<"$vault_payload_json"
)")"

# The request burns the shares immediately. A lifecycle tick can advance the
# request from open (1) to ready (3) before it is first observed.
vault_request_state="$(submit_contract_view_expect "$config" "$vaults_manager_contract" request_state \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$vault_request_payload_json" \
  ".ok and .wire_result[0:2] == [\"1\",\"$vault_redeem_shares\"] and (.wire_result[2] == \"1\" or .wire_result[2] == \"3\")" \
  "open vault redemption $vault_redeem_request_id" | jq -ce '.result')"
vault_requested_state="$(submit_contract_view_expect "$config" "$vaults_manager_contract" vault_state \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$vault_payload_json" ".ok and .wire_result == $vault_state_expected_wire" \
  "vault share burn $vault_smoke_id" | jq -ce '.result')"
vault_pending_requested="$(submit_contract_view_expect "$config" "$vaults_manager_contract" vault_pending_assets \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$vault_payload_json" ".ok and .wire_result == $vault_pending_expected_wire" \
  "reserved vault redemption $vault_redeem_request_id" | jq -er '.result')"

# The vault sets the claim slot. A lagging view returns zero for an unseen request.
vault_claim_slot="$(submit_contract_view_expect "$config" "$vaults_manager_contract" request_claim_slot \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$vault_request_payload_json" '.ok and .result > 0' \
  "vault redemption claim slot" | jq -er '.result')"
soraswap_require_positive_integer_setting "vault request claim slot" "$vault_claim_slot" || exit 1
soraswap_wait_for_block_height_at_least "$config" "$vault_claim_slot" "vault redeem claim" "${SORASWAP_BLOCK_WAIT_ATTEMPTS:-120}" "${SORASWAP_BLOCK_WAIT_TICK:-1}"
vault_claim_redeem_tx_hash="$(call_contract_and_wait "$config" "$vaults_manager_contract" claim_redeem "$vault_request_payload_json")"
vault_claimed_request="$(submit_contract_view_expect "$config" "$vaults_manager_contract" request_state "$SORASWAP_SMOKE_GAS_LIMIT" \
  "$vault_request_payload_json" ".ok and .wire_result == [\"1\", \"$vault_redeem_shares\", \"2\"]" \
  "claimed vault redemption $vault_redeem_request_id" | jq -ce '.result')"
vault_state_view_json="$(submit_contract_view_expect "$config" "$vaults_manager_contract" vault_state \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$vault_payload_json" ".ok and .wire_result == $vault_state_expected_wire" \
  "vault state for $vault_smoke_id")"
vault_pending_assets_view_json="$(submit_contract_view_expect "$config" "$vaults_manager_contract" vault_pending_assets \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$vault_payload_json" ".ok and .wire_result == \"$vault_pending_assets_before\"" \
  "vault pending assets for $vault_smoke_id")"
vault_redemption_json="$(jq -cn --arg deposit "$vault_deposit_amount" --arg shares "$vault_redeem_shares" \
  --argjson funded_state "$vault_funded_state" --argjson requested_state "$vault_requested_state" \
  --argjson request "$vault_request_state" --argjson claimed_request "$vault_claimed_request" \
  --arg claim_slot "$vault_claim_slot" --arg pending_before "$vault_pending_assets_before" \
  --arg pending_requested "$vault_pending_requested" \
  '{$deposit,$shares,$funded_state,$requested_state,$request,$claimed_request,$claim_slot,$pending_before,$pending_requested}')"
