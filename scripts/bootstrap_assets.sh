#!/bin/zsh
set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/common.sh"

mode="${1:-local}"
config="$(client_config_or_default "$mode")"
ensure_client "$config"
ensure_authority "$config"
treasury_account="$(treasury_account_for_mode "$mode")"
treasury_seed_balance="${SORASWAP_TREASURY_SEED_BALANCE:-1000000}"
domain_id="soraswap.universal"

echo "bootstrap domain and helper assets via $config"

if ! public_env_for_config "$config" >/dev/null 2>&1; then
  local_fee_asset_definition_id="$(localnet_fee_asset_definition_id_for_config "$config" 2>/dev/null || true)"
  if [[ -n "$local_fee_asset_definition_id" && "$SORASWAP_LOCAL_FEE_ASSET_LABEL" == *"#"* ]]; then
    ensure_asset_definition_alias "$config" \
      "$local_fee_asset_definition_id" \
      "${SORASWAP_LOCAL_FEE_ASSET_LABEL%%#*}" \
      "$SORASWAP_LOCAL_FEE_ASSET_LABEL" \
      "$SORASWAP_LOCAL_FEE_ASSET_SCALE"
    ensure_asset_balance_min "$config" "$SORASWAP_LOCAL_FEE_ASSET_LABEL" "$SORASWAP_AUTHORITY" 1000000
  fi
fi

ensure_domain_sns_lease "$config" soraswap

if ! iroha_cli_json --config "$config" ledger domain get --id "$domain_id" >/dev/null 2>&1; then
  domain_register_output=""
  if ! domain_register_output="$(iroha_cli_with_gas_metadata "$config" ledger domain register --id "$domain_id" 2>&1)"; then
    if [[ "$domain_register_output" == *"Repetition of \`Register\` for id \`$domain_id\`"* || "$domain_register_output" == *"Repeated instruction"* ]]; then
      for _attempt in {1..10}; do
        if iroha_cli_json --config "$config" ledger domain get --id "$domain_id" >/dev/null 2>&1; then
          domain_register_output="domain already present after duplicate register rejection: $domain_id"
          break
        fi
        sleep 1
      done
    fi
    if ! iroha_cli_json --config "$config" ledger domain get --id "$domain_id" >/dev/null 2>&1; then
      printf '%s\n' "$domain_register_output" >&2
      exit 1
    fi
  fi
  [[ -z "$domain_register_output" ]] || printf '%s\n' "$domain_register_output"
fi

ensure_account_registered "$config" "$treasury_account" "$domain_id"

ensure_asset_definition_alias "$config" \
  "$SORASWAP_XOR_ASSET_DEFINITION_ID" \
  xor \
  "$SORASWAP_BASE_ASSET_ALIAS" \
  0
ensure_asset_definition_alias "$config" \
  "$SORASWAP_USDT_ASSET_DEFINITION_ID" \
  usdt \
  usdt#soraswap.universal \
  0
ensure_asset_definition_alias "$config" \
  "$SORASWAP_USDC_ASSET_DEFINITION_ID" \
  usdc \
  usdc#soraswap.universal \
  0
ensure_asset_definition_alias "$config" \
  "$SORASWAP_KUSD_ASSET_DEFINITION_ID" \
  kusd \
  kusd#soraswap.universal \
  0
ensure_asset_definition_alias "$config" \
  "$SORASWAP_N3X_ASSET_DEFINITION_ID" \
  n3x \
  n3x#soraswap.universal \
  0

ensure_asset_balance_min "$config" "$SORASWAP_BASE_ASSET_ALIAS" "$SORASWAP_AUTHORITY" 1000000
ensure_asset_balance_min "$config" usdt#soraswap.universal "$SORASWAP_AUTHORITY" 1000000
ensure_asset_balance_min "$config" usdc#soraswap.universal "$SORASWAP_AUTHORITY" 1000000
ensure_asset_balance_min "$config" kusd#soraswap.universal "$SORASWAP_AUTHORITY" 1000000
ensure_asset_balance_min "$config" n3x#soraswap.universal "$SORASWAP_AUTHORITY" 1000000
if [[ "$treasury_account" != "$SORASWAP_AUTHORITY" ]]; then
  ensure_asset_balance_min "$config" "$SORASWAP_BASE_ASSET_ALIAS" "$treasury_account" "$treasury_seed_balance"
  ensure_asset_balance_min "$config" usdt#soraswap.universal "$treasury_account" "$treasury_seed_balance"
  ensure_asset_balance_min "$config" usdc#soraswap.universal "$treasury_account" "$treasury_seed_balance"
  ensure_asset_balance_min "$config" kusd#soraswap.universal "$treasury_account" "$treasury_seed_balance"
fi

echo "expected DEX base asset alias: $SORASWAP_BASE_ASSET_ALIAS"
echo "treasury account: $treasury_account"
