#!/bin/zsh

# A market cannot be registered twice and an account stays bound to its
# original market after liquidation. Check both names before registering.
margin_market_payload="$(jq -cn --arg market "$margin_market_id" '{market_id: $market}')"
margin_account_payload="$(jq -cn --arg account "$margin_account_key" '{account_key: $account}')"
margin_market_before="$(submit_contract_view "$config" "$margin_portfolio_margin_contract" market_state \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$margin_market_payload")"
margin_account_before="$(submit_contract_view "$config" "$margin_portfolio_margin_contract" account_health \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$margin_account_payload")"
if ! jq -se 'length == 2 and all(.[]; .ok == true)
    and .[0].result == ["0","0","0"] and .[1].result == ["0","0","0","10000","0"]' \
    <<<"$margin_market_before $margin_account_before" >/dev/null; then
  echo "margin smoke requires an unused market ID and account key" >&2
  exit 1
fi
if [[ "$SORASWAP_AUTHORITY" == "$margin_portfolio_margin_contract_subject" ]]; then
  echo "margin collateral requires a separate vault account" >&2
  exit 1
fi
margin_fee_asset="$(fee_asset_definition_id_for_config "$config")"
margin_signer_before="$(asset_value_for_account "$config" usdt#soraswap.universal "$SORASWAP_AUTHORITY")"
if ! numeric_gte "$margin_signer_before" "$margin_collateral_amount"; then
  echo "margin smoke requires $margin_collateral_amount USDT before registering a market" >&2
  exit 1
fi
margin_custody_before="$(asset_value_for_account "$config" usdt#soraswap.universal "$margin_portfolio_margin_contract_subject")"
margin_plan="$(python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" margin \
  --scale "$usdt_scale" --risk-weight "$margin_risk_weight_bps" --threshold "$margin_liquidation_threshold_bps" \
  --collateral "$margin_collateral_amount" --exposure "$margin_exposure_amount" --withdraw "$margin_rejected_withdraw_amount" \
  --custody "$margin_custody_before")"
read -r margin_locked_health_bps margin_funded_custody <<<"$margin_plan"

margin_register_market_tx_hash="$(call_contract_and_wait "$config" "$margin_portfolio_margin_contract" register_market "$(
  jq -c --arg asset "$usdt_id" --arg vault "$margin_portfolio_margin_contract_subject" \
    --arg weight "$margin_risk_weight_bps" --arg threshold "$margin_liquidation_threshold_bps" \
    '. + {collateral_asset: $asset, collateral_vault: $vault, risk_weight_bps: $weight,
      liquidation_threshold_bps: $threshold}' <<<"$margin_market_payload"
)")"
margin_market_wire="$(jq -cn --args '$ARGS.positional' 1 "$margin_risk_weight_bps" "$margin_liquidation_threshold_bps")"
margin_market_view_json="$(submit_contract_view_expect "$config" "$margin_portfolio_margin_contract" market_state "$SORASWAP_SMOKE_GAS_LIMIT" \
  "$margin_market_payload" ".ok and .wire_result == $margin_market_wire" "margin market $margin_market_id")"
margin_position_payload="$(jq -c --arg market "$margin_market_id" '. + {market_id: $market}' <<<"$margin_account_payload")"
margin_deposit_collateral_tx_hash="$(call_contract_and_wait "$config" "$margin_portfolio_margin_contract" deposit_collateral "$(
  jq -c --arg amount "$margin_collateral_amount" '. + {amount: $amount}' <<<"$margin_position_payload"
)")"
if ! wait_for_asset_balance "$config" usdt#soraswap.universal "$margin_portfolio_margin_contract_subject" "$margin_funded_custody" >/dev/null; then
  echo "unexpected USDT custody balance after depositing margin collateral" >&2
  exit 1
fi
margin_approve_exposure_tx_hash="$(call_contract_and_wait "$config" "$margin_portfolio_margin_contract" approve_exposure "$(
  jq -c --arg exposure "$margin_exposure_amount" '. + {max_exposure: $exposure}' <<<"$margin_position_payload"
)")"
margin_exposure_approval_view_json="$(submit_contract_view_expect "$config" "$margin_portfolio_margin_contract" exposure_approval \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$margin_account_payload" ".ok and .wire_result == \"$margin_exposure_amount\"" \
  "approved exposure for $margin_account_key")"
margin_lock_exposure_tx_hash="$(call_contract_and_wait "$config" "$margin_portfolio_margin_contract" lock_exposure "$(
  jq -c --arg exposure "$margin_exposure_amount" '. + {exposure_delta: $exposure}' <<<"$margin_position_payload"
)")"

# A withdrawal from a healthy account can succeed. Require the exact unhealthy
# state before submitting the rejection probe, including 28-place health.
margin_locked_wire="$(jq -cn --args '$ARGS.positional' 1 "$margin_collateral_amount" "$margin_exposure_amount" "$margin_locked_health_bps" 0)"
margin_locked_health_view_json="$(submit_contract_view_expect "$config" "$margin_portfolio_margin_contract" account_health \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$margin_account_payload" ".ok and .wire_result == $margin_locked_wire" \
  "locked margin health for $margin_account_key")"
# Keep the original decimal literals. A normalized floating point value can
# round an unhealthy position up to the liquidation threshold.
margin_proof_json="$(jq -cs '
    {market: (.[0].result | map(tonumber)), approval: (.[1].result | tonumber),
     locked: (.[2].result | map(tonumber))}
  ' <<<"$margin_market_view_json $margin_exposure_approval_view_json $margin_locked_health_view_json")"
margin_unhealthy_withdraw_rejection="$(expect_contract_call_rejection "PortfolioMargin::MarginError::MarginUnhealthy (13)" \
  "$margin_portfolio_margin_contract" withdraw_collateral "$(
    jq -c --arg amount "$margin_rejected_withdraw_amount" '. + {amount: $amount}' <<<"$margin_account_payload"
  )")"
margin_liquidate_account_tx_hash="$(call_contract_and_wait "$config" "$margin_portfolio_margin_contract" liquidate_account "$margin_account_payload")"
margin_account_health_view_json="$(submit_contract_view_expect "$config" "$margin_portfolio_margin_contract" account_health \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$margin_account_payload" '.ok and .wire_result == ["1","0","0","10000","1"]' \
  "liquidated margin health for $margin_account_key")"
# With risk and threshold at most 10000, an unhealthy account owes more
# than all its collateral. Fees can debit the signer when paid in USDT.
if ! wait_for_asset_balance "$config" usdt#soraswap.universal "$margin_portfolio_margin_contract_subject" "$margin_custody_before" >/dev/null ||
   { [[ "$margin_fee_asset" != "$usdt_id" ]] &&
     ! wait_for_asset_balance "$config" usdt#soraswap.universal "$SORASWAP_AUTHORITY" "$margin_signer_before" >/dev/null; }; then
  echo "margin liquidation did not return the deposited USDT to the market owner" >&2
  exit 1
fi
