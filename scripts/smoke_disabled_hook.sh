#!/bin/zsh

# A missing policy rejects with HookMissing before the enabled flag is read.
# Never switch off a live policy just to run the negative probe.
dlmm_disabled_policy_payload="$(jq -cn --arg id "$dlmm_disabled_hook_id" '{hook_id: $id}')"
dlmm_disabled_policy="$(submit_contract_view "$config" "$dlmm_hooks_manager_contract" hook_policy "$SORASWAP_SMOKE_GAS_LIMIT" "$dlmm_disabled_policy_payload")"
dlmm_disable_hook_tx_hash=""
if jq -e '.ok == true and .result == ["0","0","0","0"]' <<<"$dlmm_disabled_policy" >/dev/null; then
  dlmm_disable_hook_tx_hash="$(call_contract_and_wait "$config" "$dlmm_hooks_manager_contract" configure_hook_policy "$(
    jq -c --arg phase "$dlmm_hook_phase" --arg fee "$dlmm_hook_max_fee_pips" \
      '. + {phase: $phase, max_fee_pips: $fee, enabled: "0"}' <<<"$dlmm_disabled_policy_payload"
  )")"
  dlmm_disabled_policy="$(submit_contract_view_expect "$config" "$dlmm_hooks_manager_contract" hook_policy \
    "$SORASWAP_SMOKE_GAS_LIMIT" "$dlmm_disabled_policy_payload" \
    ".ok == true and .result == [1,$dlmm_hook_phase,$dlmm_hook_max_fee_pips,0]" "disabled DLMM hook $dlmm_disabled_hook_id")"
elif ! jq -e '.ok == true and (.result | length == 4 and .[0] == "1" and .[3] == "0")' <<<"$dlmm_disabled_policy" >/dev/null; then
  echo "DLMM disabled-hook probe requires an unused or already disabled hook ID" >&2
  exit 1
fi
# HookDisabled precedes amount validation. Zero input prevents order creation
# if the policy is re-enabled between the view and transaction execution.
dlmm_disabled_hook_rejection="$(expect_contract_call_rejection "DlmmHookManager::DlmmHookManagerError::HookDisabled (15)" \
  "$dlmm_hooks_manager_contract" place_limit_order "$(
    jq -cn --arg order "${dlmm_limit_order_id}_disabled" --arg hook "$dlmm_disabled_hook_id" \
      --arg minimum "$dlmm_hook_min_out" \
      '{order_id: $order, hook_id: $hook, amount_in: "0", min_out: $minimum}'
  )")"
