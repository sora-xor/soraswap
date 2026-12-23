#!/bin/zsh

# Market and redemption names stay reserved even after a redemption is settled.
rwa_market_payload="$(jq -cn --arg market "$rwa_market_id" '{market_id: $market}')"
rwa_redemption_payload="$(jq -cn --arg id "$rwa_redemption_id" '{redemption_id: $id}')"
rwa_market_before="$(submit_contract_view "$config" "$rwa_market_contract" rwa_market_state "$SORASWAP_SMOKE_GAS_LIMIT" "$rwa_market_payload")"
rwa_request_before="$(submit_contract_view "$config" "$rwa_market_contract" redemption_state "$SORASWAP_SMOKE_GAS_LIMIT" "$rwa_redemption_payload")"
if ! jq -se 'length == 2 and all(.[]; .ok == true and .result == ["0","0","0","0"])' \
    <<<"$rwa_market_before $rwa_request_before" >/dev/null; then
  echo "RWA smoke requires unused market and redemption IDs" >&2
  exit 1
fi

# The signer is both holder and controller. The ledger checks a self-transfer's
# debit before restoring its balance, so settlement still needs the full payout.
rwa_holder_balance="$(asset_value_for_account_id "$config" "$n3x_id" "$SORASWAP_AUTHORITY")"
rwa_controller_balance="$(asset_value_for_account_id "$config" "$usdt_id" "$SORASWAP_AUTHORITY")"
if ! numeric_gte "$rwa_holder_balance" "$rwa_redeem_shares" || ! numeric_gte "$rwa_controller_balance" "$rwa_expected_payout"; then
  echo "RWA redemption requires $rwa_redeem_shares n3x and $rwa_expected_payout USDT before issuing a lot" >&2
  exit 1
fi

rwa_issue_lot_payload_json="$(jq -c --arg share "$n3x_id" --arg nav "$usdt_id" \
  --arg price "$rwa_initial_nav_per_share" --arg shares "$rwa_initial_total_shares" \
  '. + {share_asset: $share, nav_asset: $nav, initial_nav_per_share: $price, total_shares: $shares}' <<<"$rwa_market_payload")"
rwa_issue_lot_tx_hash="$(call_contract_and_wait "$config" "$rwa_market_contract" issue_lot "$rwa_issue_lot_payload_json")"
rwa_duplicate_issue_rejection="$(expect_contract_call_rejection "RwaMarket::RwaError::MarketAlreadyExists (3)" "$rwa_market_contract" issue_lot "$rwa_issue_lot_payload_json")"
rwa_report_nav_tx_hash="$(call_contract_and_wait "$config" "$rwa_market_contract" report_nav "$(
  jq -c --arg price "$rwa_report_nav_per_share" --arg shares "$rwa_report_total_shares" \
    '. + {nav_per_share: $price, total_shares: $shares, status: "1"}' <<<"$rwa_market_payload"
)")"
rwa_request_redemption_tx_hash="$(call_contract_and_wait "$config" "$rwa_market_contract" request_redemption "$(
  jq -c --arg market "$rwa_market_id" --arg shares "$rwa_redeem_shares" --arg payout "$rwa_expected_payout" \
    '. + {market_id: $market, shares: $shares, min_payout: $payout}' <<<"$rwa_redemption_payload"
)")"
rwa_settle_redemption_tx_hash="$(call_contract_and_wait "$config" "$rwa_market_contract" settle_redemption "$rwa_redemption_payload")"

rwa_redemption_wire="$(jq -cn --args '$ARGS.positional' 1 "$rwa_redeem_shares" "$rwa_expected_payout" 2)"
rwa_redemption_state_view_json="$(submit_contract_view_expect "$config" "$rwa_market_contract" redemption_state \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$rwa_redemption_payload" ".ok and .wire_result == $rwa_redemption_wire" \
  "settled RWA redemption $rwa_redemption_id")"
rwa_terms_wire="$(jq -cn --args '$ARGS.positional' "$rwa_report_nav_per_share" "$rwa_expected_payout")"
rwa_redemption_terms_view_json="$(submit_contract_view_expect "$config" "$rwa_market_contract" redemption_terms \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$rwa_redemption_payload" \
  ".ok and .wire_result[:2] == $rwa_terms_wire and (.wire_result[2] | test(\"^[1-9][0-9]*$\"))" \
  "locked RWA terms for $rwa_redemption_id")"
rwa_market_wire="$(jq -cn --args '$ARGS.positional' 1 "$rwa_report_nav_per_share" "$rwa_expected_outstanding" 1)"
rwa_market_state_view_json="$(submit_contract_view_expect "$config" "$rwa_market_contract" rwa_market_state \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$rwa_market_payload" ".ok and .wire_result == $rwa_market_wire" \
  "RWA market state for $rwa_market_id")"
if ! wait_for_asset_balance "$config" n3x#soraswap.universal "$SORASWAP_AUTHORITY" "$rwa_holder_balance" >/dev/null; then
  echo "RWA redemption $rwa_redemption_id did not return the escrowed shares to the signer" >&2
  exit 1
fi
