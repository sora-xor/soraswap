#!/bin/zsh

# Bindings are permanent. Check both names at preflight and again after the
# launchpad transactions, before consuming either name.
soraswap_check_referral_members() {
  local member lookup snapshot
  if [[ "$referral_member" == "$referral_parent_member" ]]; then
    echo "referral member and parent must have different names" >&2
    return 1
  fi
  for member in "$referral_member" "$referral_parent_member"; do
    lookup="$(jq -cn --arg member "$member" '{member:$member}')" || return 1
    snapshot="$(submit_contract_view "$config" "$referral_registry_contract" mirror_member \
      "$SORASWAP_SMOKE_GAS_LIMIT" "$lookup")" || return 1
    if ! jq -e '.ok == true and .result[0] == "0"' <<<"$snapshot" >/dev/null; then
      echo "referral smoke needs an unbound member name: $member" >&2
      return 1
    fi
  done
}

soraswap_expect_referral_claims() {
  local lookup="$1" claims="$2" expected
  expected="$(jq -cn --argjson claims "$claims" --arg threshold "$referral_claim_threshold" \
    --arg direct "$referral_direct_share_bps" --arg parent "$referral_parent_share_bps" \
    --arg child_amount "$referral_expected_member_share" --arg parent_amount "$referral_expected_parent_share" '
      def accounting($amount; $claimed):
        if $claimed then ["0",$amount,$amount,"1"] else [$amount,$amount,"0","0"] end;
      ["1",$threshold,$direct,$parent] + accounting($child_amount; $claims >= 1)
        + ["1"] + accounting($parent_amount; $claims == 2)')" || return 1
  submit_contract_view_expect "$config" "$referral_registry_contract" mirror_member \
    "$SORASWAP_SMOKE_GAS_LIMIT" "$lookup" ".ok and .wire_result == $expected" \
    "referral child and parent after $claims claims"
}

soraswap_run_referral_smoke() {
  local child parent balance
  soraswap_check_referral_members || return 1
  balance="$(asset_value_for_account_id "$config" "$xor_id" "$SORASWAP_AUTHORITY")" || return 1
  if ! numeric_gte "$balance" "$referral_accrual_amount"; then
    echo "referral accrual requires $referral_accrual_amount XOR" >&2
    return 1
  fi
  child="$(jq -cn --arg member "$referral_member" '{member:$member}')" || return 1
  parent="$(jq -cn --arg member "$referral_parent_member" '{member:$member}')" || return 1
  referral_parent_bind_tx_hash="$(call_contract_and_wait "$config" "$referral_registry_contract" bind_member "$parent")" || return 1
  referral_bind_tx_hash="$(call_contract_and_wait "$config" "$referral_registry_contract" bind_member_with_parent "$(
    jq -c --arg parent "$referral_parent_member" '. + {parent_member:$parent}' <<<"$child"
  )")" || return 1
  referral_accrue_tx_hash="$(call_contract_and_wait "$config" "$referral_registry_contract" accrue "$(
    jq -c --arg amount "$referral_accrual_amount" '. + {amount:$amount}' <<<"$child"
  )")" || return 1
  soraswap_expect_referral_claims "$child" 0 >/dev/null || return 1
  referral_claim_tx_hash="$(call_contract_and_wait "$config" "$referral_registry_contract" claim "$child")" || return 1
  soraswap_expect_referral_claims "$child" 1 >/dev/null || return 1
  referral_parent_claim_tx_hash="$(call_contract_and_wait "$config" "$referral_registry_contract" claim "$parent")" || return 1
  referral_mirror_view_json="$(soraswap_expect_referral_claims "$child" 2)" || return 1

  # The normalized view can lose fractional digits. Build the decoded fields
  # from the same exact wire numbers used for the reported tuple.
  referral_decoded_json="$(soraswap_numeric_tuple_json "$referral_mirror_view_json" | jq -c '{
    soraswap_referral_bound: .[0], soraswap_referral_claim_threshold: .[1],
    soraswap_referral_direct_share_bps: .[2], soraswap_referral_parent_share_bps: .[3],
    soraswap_referral_accrued: .[4], soraswap_referral_total_accrued: .[5],
    soraswap_referral_total_claimed: .[6], soraswap_referral_claim_count: .[7],
    soraswap_referral_parent_bound: .[8], soraswap_referral_parent_accrued: .[9],
    soraswap_referral_parent_total_accrued: .[10], soraswap_referral_parent_total_claimed: .[11],
    soraswap_referral_parent_claim_count: .[12]
  }')" || return 1
}
