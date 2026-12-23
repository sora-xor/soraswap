#!/bin/zsh

operator_current_slot="$(soraswap_current_block_height "$config")"
soraswap_validate_operator_smoke --block "$operator_current_slot"
if [[ "$operators_registry_contract_subject" == "$SORASWAP_AUTHORITY" ]]; then
  echo "the operator bond and fees require a separate registry custody account" >&2
  exit 1
fi
operator_state_payload_json="$(jq -cn --arg service "$operator_service" '{service: $service}')"
operator_probe_payload_json="$(jq -cn --arg service "$operator_unregistered_service" '{service: $service}')"
for operator_payload in "$operator_state_payload_json" "$operator_probe_payload_json"; do
  operator_before="$(submit_contract_view "$config" "$operators_registry_contract" operator_state "$SORASWAP_SMOKE_GAS_LIMIT" "$operator_payload")"
  if ! jq -e '.ok == true and .result == ["0","0","0","0","0","0","0"]' <<<"$operator_before" >/dev/null; then
    echo "operator smoke requires unused services for registration and the missing-operator probe" >&2
    exit 1
  fi
done

# Existence is checked first. Slot zero cannot update an operator even if
# someone registers the service after the read. Only OperatorMissing counts.
operator_unbonded_rejection="$(expect_contract_call_rejection "OperatorRegistry::OperatorError::OperatorMissing (1)" \
  "$operators_registry_contract" heartbeat "$(
    jq -c --arg health "$operator_health_bps" '. + {slot: "0", health_bps: $health}' <<<"$operator_probe_payload_json"
  )")"
operator_register_tx_hash="$(call_contract_and_wait "$config" "$operators_registry_contract" register_operator "$(
  jq -c --arg owner "$SORASWAP_AUTHORITY" --arg asset "$xor_id" --arg vault "$operators_registry_contract_subject" \
    --arg min "$operator_min_bond" '. + {operator_owner: $owner, bond_asset: $asset, bond_vault: $vault,
      fee_asset: $asset, fee_vault: $vault, min_bond: $min}' <<<"$operator_state_payload_json"
)")"
operator_bond_tx_hash="$(call_contract_and_wait "$config" "$operators_registry_contract" bond "$(
  jq -c --arg amount "$operator_bond_amount" '. + {amount: $amount}' <<<"$operator_state_payload_json"
)")"
operator_heartbeat_tx_hash="$(call_contract_and_wait "$config" "$operators_registry_contract" heartbeat "$(
  jq -c --arg slot "$operator_heartbeat_slot" --arg health "$operator_health_bps" \
    '. + {slot: $slot, health_bps: $health}' <<<"$operator_state_payload_json"
)")"
operator_accrue_fees_tx_hash="$(call_contract_and_wait "$config" "$operators_registry_contract" accrue_fees "$(
  jq -c '. + {amount: "1"}' <<<"$operator_state_payload_json"
)")"
operator_claim_fees_tx_hash="$(call_contract_and_wait "$config" "$operators_registry_contract" claim_fees "$operator_state_payload_json")"
operator_expected_wire="$(jq -cn --args '$ARGS.positional' 1 "$operator_min_bond" "$operator_bond_amount" \
  "$operator_health_bps" "$operator_heartbeat_slot" 0 0)"
operator_state_view_json="$(submit_contract_view_expect "$config" "$operators_registry_contract" operator_state \
  "$SORASWAP_SMOKE_GAS_LIMIT" "$operator_state_payload_json" ".ok == true and .wire_result == $operator_expected_wire" \
  "operator state for $operator_service")"
