#!/bin/zsh
set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/common.sh"

mode="${1:-local}"
case "$mode" in
  testnet|production)
    require_public_mutation_consent "$mode" "$mode bootstrap assets"
    ;;
esac

config="$(client_config_or_default "$mode")"
treasury_seed_balance="${SORASWAP_TREASURY_SEED_BALANCE:-1000000}"
soraswap_require_positive_integer_setting "SORASWAP_TREASURY_SEED_BALANCE" "$treasury_seed_balance" || exit 1
ensure_client "$config"
ensure_authority "$config"
treasury_account="$(treasury_account_for_mode "$mode")"
domain_id="soraswap.universal"

echo "bootstrap domain and helper assets via $(soraswap_display_path "$config")"

ensure_domain_sns_lease "$config" soraswap

iroha_cli_json --config "$config" ledger domain get --id "$domain_id" >/dev/null || {
  echo "SNS registration did not materialize expected domain: $domain_id" >&2
  exit 1
}

ensure_account_registered "$config" "$treasury_account"

# Native deployment checks an effective alias permission, independently of
# domain ownership. New aliases cannot yet have an alias-owner grant, so their
# owned parent domain is the narrowest available namespace scope.
deploy_scope="${SORASWAP_DEPLOY_SCOPE:-full}"
[[ "$mode" == local ]] || deploy_scope=full
contract_keys="$(expected_contract_ids_for_deploy_scope "$deploy_scope")"
while IFS= read -r contract_key; do
  [[ -n "$contract_key" ]] || continue
  contract_source="$(contract_source_for_key "$contract_key")"
  contract_alias="$(contract_alias_for "$contract_source")"
  ensure_contract_alias_namespace "$config" "$contract_alias"
done <<<"$contract_keys"

require_asset_definition_alias "$config" \
  "$SORASWAP_XOR_ASSET_DEFINITION_ID" \
  "$SORASWAP_BASE_ASSET_ALIAS"
ensure_asset_definition_alias "$config" \
  "$SORASWAP_USDT_ASSET_DEFINITION_ID" \
  usdt \
  usdt#soraswap.universal \
  0 "$domain_id"
ensure_asset_definition_alias "$config" \
  "$SORASWAP_USDC_ASSET_DEFINITION_ID" \
  usdc \
  usdc#soraswap.universal \
  0 "$domain_id"
ensure_asset_definition_alias "$config" \
  "$SORASWAP_KUSD_ASSET_DEFINITION_ID" \
  kusd \
  kusd#soraswap.universal \
  0 "$domain_id"
ensure_asset_definition_alias "$config" \
  "$SORASWAP_N3X_ASSET_DEFINITION_ID" \
  n3x \
  n3x#soraswap.universal \
  0 "$domain_id"
# Only the hub mints n3x and only the launch vault mints its share token vn3x.
# Units issued here would redeem what depositors paid in, so neither has a seed
# balance. Contract bootstrap buys the operator's n3x from the hub.
ensure_asset_definition_alias "$config" \
  "$SORASWAP_VN3X_ASSET_DEFINITION_ID" \
  vn3x \
  vn3x#soraswap.universal \
  0 "$domain_id"

ensure_asset_balance_min "$config" "$SORASWAP_BASE_ASSET_ALIAS" "$SORASWAP_AUTHORITY" 1000000
ensure_asset_balance_min "$config" usdt#soraswap.universal "$SORASWAP_AUTHORITY" 1000000
ensure_asset_balance_min "$config" usdc#soraswap.universal "$SORASWAP_AUTHORITY" 1000000
ensure_asset_balance_min "$config" kusd#soraswap.universal "$SORASWAP_AUTHORITY" 1000000
# The treasury is never the signer (treasury_account_for_mode refuses that).
ensure_asset_balance_min "$config" "$SORASWAP_BASE_ASSET_ALIAS" "$treasury_account" "$treasury_seed_balance" "$mode"
ensure_asset_balance_min "$config" usdt#soraswap.universal "$treasury_account" "$treasury_seed_balance"
ensure_asset_balance_min "$config" usdc#soraswap.universal "$treasury_account" "$treasury_seed_balance"
ensure_asset_balance_min "$config" kusd#soraswap.universal "$treasury_account" "$treasury_seed_balance"

echo "expected DEX base asset alias: $SORASWAP_BASE_ASSET_ALIAS"
echo "treasury account: $treasury_account"
