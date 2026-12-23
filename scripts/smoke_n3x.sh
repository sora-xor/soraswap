#!/bin/zsh

# Shared local and public round trip. Verify the asset order and custody before
# transferring anything, including when a bootstrap vault override is used.
usdc_scale="$(soraswap_asset_scale_for_definition "$config" "$usdc_id")"
kusd_scale="$(soraswap_asset_scale_for_definition "$config" "$kusd_id")"
n3x_scale="$(soraswap_asset_scale_for_definition "$config" "$n3x_id")"
n3x_config_tx_hash=""
n3x_custody="${SORASWAP_N3X_VAULT_ACCOUNT:-$n3x_subject}"
n3x_fee_asset="$(fee_asset_definition_id_for_config "$config")"
case "$n3x_fee_asset" in
  "$usdt_id") n3x_fee_coin=usdt ;;
  "$usdc_id") n3x_fee_coin=usdc ;;
  "$kusd_id") n3x_fee_coin=kusd ;;
  "$n3x_id") n3x_fee_coin=n3x ;;
  *) n3x_fee_coin="" ;;
esac
n3x_binding="$(submit_contract_view "$config" "$n3x_hub_contract" hub_config "$SORASWAP_SMOKE_GAS_LIMIT")"
if ! jq -e --arg signer "$SORASWAP_AUTHORITY" --args '
  .ok == true and .result == $ARGS.positional and .result[4] != $signer
  and (.result[:4] | unique | length == 4)' \
    "$usdt_id" "$usdc_id" "$kusd_id" "$n3x_id" "$n3x_custody" "$n3x_mint_fee_bps" "$n3x_redeem_fee_bps" \
    "$n3x_target_usdt_bps" "$n3x_target_usdc_bps" "$n3x_target_kusd_bps" <<<"$n3x_binding" >/dev/null; then
  echo "n3x hub assets, custody, fees or targets disagree with the smoke binding" >&2
  exit 1
fi

# Capture actual account reads for both sides of each transfer. Repeated runs
# can start with surplus custody or previously claimed fees.
n3x_coin_balances() {
  local account="$1" step="$2" alias current expected
  local -a amounts=()
  for alias in usdt#soraswap.universal usdc#soraswap.universal kusd#soraswap.universal; do
    if [[ "$step" == *_before || ( "$step" == signer_* && "${alias%%#*}" == "$n3x_fee_coin" ) ]]; then
      current="$(asset_value_for_account "$config" "$alias" "$account")" || return 1
    else
      expected="$(jq -er --arg key "$step" --argjson i "${#amounts[@]}" '.[$key][$i]' <<<"$n3x_plan")" || return 1
      if ! current="$(wait_for_asset_balance "$config" "$alias" "$account" "$expected")"; then
        echo "unexpected n3x $step balance for $alias: expected $expected, got $current" >&2
        return 1
      fi
    fi
    amounts+=("$current")
  done
  jq -cn --args '$ARGS.positional' "${amounts[@]}"
}

before_n3x="$(asset_value_for_account "$config" n3x#soraswap.universal "$SORASWAP_AUTHORITY")"
n3x_signer_before="$(n3x_coin_balances "$SORASWAP_AUTHORITY" signer_before)"
n3x_custody_before="$(n3x_coin_balances "$n3x_custody" custody_before)"
n3x_target_tolerance_bps="$(submit_contract_view "$config" "$n3x_hub_contract" target_tolerance_bps "$SORASWAP_SMOKE_GAS_LIMIT" | jq -er 'select(.ok).result')"
n3x_before_view="$(submit_contract_view "$config" "$n3x_hub_contract" mirror_state "$SORASWAP_SMOKE_GAS_LIMIT")"
n3x_reserves_before="$(submit_contract_view "$config" "$n3x_hub_contract" fee_reserve_state "$SORASWAP_SMOKE_GAS_LIMIT" | jq -ce 'select(.ok).result')"
n3x_inputs="$(jq -ce --argjson binding "$n3x_binding" --argjson reserves "$n3x_reserves_before" \
  --argjson signer "$n3x_signer_before" --argjson custody "$n3x_custody_before" \
  --arg tolerance "$n3x_target_tolerance_bps" --arg balance "$before_n3x" --arg fee_coin "$n3x_fee_coin" --args '
    select(.ok and (.result[5:7] + .result[9:12] == $binding.result[5:]))
    | {scales:$ARGS.positional[:4], deposits:$ARGS.positional[4:], tolerance_bps:$tolerance,
       fee_coin:$fee_coin, balance_before:$balance, mirror_before:.result, reserves_before:$reserves,
       signer_before:$signer, custody_before:$custody}' \
  "$usdt_scale" "$usdc_scale" "$kusd_scale" "$n3x_scale" "$n3x_usdt_in" "$n3x_usdc_in" "$n3x_kusd_in" \
  <<<"$n3x_before_view")" || { echo "n3x hub mirror disagrees with its configuration" >&2; exit 1; }
n3x_plan="$(python3 "$SORASWAP_ROOT/scripts/smoke_n3x.py" plan <<<"$n3x_inputs")"
read -r n3x_expected_minted n3x_expected_mint_fee n3x_expected_redeem_fees n3x_expected_redeemed expected_after_mint \
  <<<"$(jq -r '[.minted,.mint_fee,.redeem_fee,.redeemed,.balance_minted] | @tsv' <<<"$n3x_plan")"
n3x_deposit_payload="$(soraswap_n3x_deposit_payload)"
n3x_quote_view_json="$(submit_contract_view "$config" "$n3x_hub_contract" quote_mint "$SORASWAP_SMOKE_GAS_LIMIT" "$n3x_deposit_payload")"
if ! jq -e --arg expected "$n3x_expected_minted" '.ok == true and .result == $expected' >/dev/null <<<"$n3x_quote_view_json"; then
  echo "n3x mint quote disagrees with the expected amount of $n3x_expected_minted" >&2
  exit 1
fi
mint_tx_hash="$(call_contract_and_wait "$config" "$n3x_hub_contract" deposit_and_mint "$n3x_deposit_payload")"
n3x_supply_minted="$(submit_contract_view_expect "$config" "$n3x_hub_contract" assert_initialized "$SORASWAP_SMOKE_GAS_LIMIT" null \
  ".ok and .wire_result == $(jq -c .supply_minted <<<"$n3x_plan")" "n3x supply after deposit" | jq -er .result)"
n3x_custody_deposited="$(n3x_coin_balances "$n3x_custody" custody_deposited)"
if [[ "$n3x_fee_coin" == n3x ]]; then
  after_mint_n3x="$(asset_value_for_account "$config" n3x#soraswap.universal "$SORASWAP_AUTHORITY")"
elif ! after_mint_n3x="$(wait_for_asset_balance "$config" n3x#soraswap.universal "$SORASWAP_AUTHORITY" "$expected_after_mint" 15 1)"; then
  echo "unexpected n3x balance after mint: expected $expected_after_mint, got $after_mint_n3x" >&2
  exit 1
fi
n3x_signer_deposited="$(n3x_coin_balances "$SORASWAP_AUTHORITY" signer_deposited)"
n3x_inputs="$(jq -c --argjson signer "$n3x_signer_deposited" --argjson custody "$n3x_custody_deposited" \
  --arg actual "$after_mint_n3x" --arg supply "$n3x_supply_minted" '
  . + {signer_deposited:$signer, custody_deposited:$custody, balance_minted:$actual, supply_minted:$supply}' <<<"$n3x_inputs")"
python3 "$SORASWAP_ROOT/scripts/smoke_n3x.py" signer <<<"$n3x_inputs"

n3x_burn_payload="$(jq -cn --arg amount "$n3x_expected_minted" '{n3x_amount: $amount}')"
redeem_quote_view_json="$(submit_contract_view_expect "$config" "$n3x_hub_contract" quote_redeem "$SORASWAP_SMOKE_GAS_LIMIT" \
  "$n3x_burn_payload" ".ok and .wire_result == \"$n3x_expected_redeemed\"" \
  "n3x redemption quote disagrees with the expected amount of $n3x_expected_redeemed")"
redeem_assets_view_json="$(submit_contract_view_expect "$config" "$n3x_hub_contract" quote_redemption_assets "$SORASWAP_SMOKE_GAS_LIMIT" \
  "$n3x_burn_payload" ".ok and .wire_result == $(jq -c .payouts <<<"$n3x_plan")" \
  "n3x redemption amounts disagree with the expected USDT, USDC and KUSD payouts")"
burn_tx_hash="$(call_contract_and_wait "$config" "$n3x_hub_contract" burn_and_redeem "$n3x_burn_payload")"
n3x_custody_redeemed="$(n3x_coin_balances "$n3x_custody" custody_redeemed)"
if [[ "$n3x_fee_coin" == n3x ]]; then
  after_burn_n3x="$(asset_value_for_account "$config" n3x#soraswap.universal "$SORASWAP_AUTHORITY")"
elif ! after_burn_n3x="$(wait_for_asset_balance "$config" n3x#soraswap.universal "$SORASWAP_AUTHORITY" "$before_n3x" 15 1)"; then
  echo "unexpected n3x balance after burn: expected $before_n3x, got $after_burn_n3x" >&2
  exit 1
fi
n3x_signer_redeemed="$(n3x_coin_balances "$SORASWAP_AUTHORITY" signer_redeemed)"
n3x_reserves_after="$(submit_contract_view_expect "$config" "$n3x_hub_contract" fee_reserve_state "$SORASWAP_SMOKE_GAS_LIMIT" null \
  ".ok and .wire_result == $(jq -c .reserves_after <<<"$n3x_plan")" "n3x post-redemption fee reserves")"
n3x_inputs="$(jq -c --argjson payouts "$redeem_assets_view_json" --argjson reserves "$n3x_reserves_after" \
  --argjson signer "$n3x_signer_redeemed" --argjson custody "$n3x_custody_redeemed" --arg actual "$after_burn_n3x" '
  . + {payouts:$payouts.result, reserves_after:$reserves.result,
       signer_redeemed:$signer, custody_redeemed:$custody, balance_burned:$actual}' <<<"$n3x_inputs")"
python3 "$SORASWAP_ROOT/scripts/smoke_n3x.py" signer <<<"$n3x_inputs"
n3x_roundtrip_json="$(jq -c 'del(.balance_before,.balance_minted,.balance_burned)' <<<"$n3x_inputs")"

verify_n3x_smoke_state() {
  if ! jq -e --argjson plan "$n3x_plan" --argjson supply "$2" '
      .ok == true and .result == $plan.mirror_after and $supply.ok == true
      and $supply.result == .result[4]' >/dev/null <<<"$1"; then
    echo "n3x hub state did not match the expected post-smoke basket, supply, fees and targets" >&2
    return 1
  fi
}
