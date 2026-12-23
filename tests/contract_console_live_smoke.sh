#!/bin/zsh
set -euo pipefail

SCRIPT_DIR="$(cd -- "${0:A:h}" && pwd)"
REPO_ROOT="${SCRIPT_DIR:h}"
source "$REPO_ROOT/scripts/common.sh"

public_env="${SORASWAP_PUBLIC_ENV:-testnet}"
RUN_SMOKE="${SORASWAP_RUN_CONTRACT_CONSOLE_LIVE_SMOKE:-0}"
soraswap_require_binary_integer_setting "SORASWAP_RUN_CONTRACT_CONSOLE_LIVE_SMOKE" "$RUN_SMOKE" || exit 1

if [[ "$RUN_SMOKE" != "1" ]]; then
  echo "skipping live contract console SCCP smoke for $public_env; set SORASWAP_RUN_CONTRACT_CONSOLE_LIVE_SMOKE=1 to enable"
  exit 0
fi
soraswap_validate_torii_read_max_time || exit 1

case "$public_env" in
  testnet)
    TORII_URL="${SORASWAP_CONTRACT_CONSOLE_LIVE_TORII_URL:-https://taira.sora.org}"
    ;;
  production)
    TORII_URL="${SORASWAP_CONTRACT_CONSOLE_LIVE_TORII_URL:-}"
    if [[ -z "$TORII_URL" ]]; then
      production_config="$(client_config_or_default production 2>/dev/null || true)"
      if [[ -n "$production_config" && -f "$production_config" ]]; then
        TORII_URL="$(torii_base_from_config "$production_config")"
      fi
    fi
    if [[ -z "$TORII_URL" ]]; then
      echo "production live contract console smoke requires SORASWAP_CONTRACT_CONSOLE_LIVE_TORII_URL or SORASWAP_PRODUCTION_CLIENT_CONFIG" >&2
      exit 1
    fi
    ;;
  *)
    echo "unsupported SORASWAP_PUBLIC_ENV for live contract console smoke: $public_env" >&2
    exit 1
    ;;
esac

BASE_URL="${TORII_URL%/}"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

capabilities_status="$(
  curl -sS -H "Accept: application/json" \
    --max-time "$SORASWAP_TORII_READ_MAX_TIME_SECS" \
    -o "$TMP_DIR/capabilities.json" \
    -w '%{http_code}' \
    "$BASE_URL/v1/sccp/capabilities"
)"

registry_status="$(
  curl -sS -H "Accept: application/json" \
    --max-time "$SORASWAP_TORII_READ_MAX_TIME_SECS" \
    -o "$TMP_DIR/registry.json" \
    -w '%{http_code}' \
    "$BASE_URL/v1/sccp/registry"
)"

if [[ "$capabilities_status" != "200" ]]; then
  echo "live SCCP capabilities probe failed with HTTP $capabilities_status"
  cat "$TMP_DIR/capabilities.json"
  exit 1
fi

if [[ "$registry_status" != "200" ]]; then
  echo "live SCCP registry probe failed with HTTP $registry_status"
  cat "$TMP_DIR/registry.json"
  exit 1
fi

jq -e '
  (.chain_id | type == "string" and length > 0)
  and (.network_id | type == "array" and length == 32 and all(.[]; type == "number" and . == floor and . >= 0 and . <= 255))
  and (.committed_height | type == "number" and . >= 1)
  and (.light_client_profiles | type == "array")
  and (.limits == {recent_messages: 50, outbound_page: 256, controls_page: 64, rotations_page: 16})
' "$TMP_DIR/capabilities.json" >/dev/null || {
  echo "live SCCP capabilities or page limits do not match Iroha v1" >&2
  exit 1
}
if [[ "$public_env" == "testnet" ]]; then
  python3 - "$TMP_DIR/capabilities.json" "$SORASWAP_TESTNET_CHAIN_ID_DEFAULT" "$SORASWAP_TESTNET_NETWORK_ID_DEFAULT" <<'PYTHON'
import json
from pathlib import Path
import sys

capabilities = json.loads(Path(sys.argv[1]).read_text())
expected_bytes = bytes.fromhex(sys.argv[3].removeprefix("hash:").split("#")[0])
if capabilities["chain_id"] != sys.argv[2] or bytes(capabilities["network_id"]) != expected_bytes:
    raise SystemExit("live SCCP capabilities belong to another Taira chain or NetworkId")
PYTHON
fi
jq -e '{
  ethereum_mainnet: "taira_eth_xor", bsc_mainnet: "taira_bsc_xor",
  ton_mainnet: "taira_ton_xor", ton_testnet: "taira_ton_testnet_xor"
} as $routes | type == "array" and all(.[];
  (.route_id | type == "string") and .route_id == $routes[.network.network]
  and (.revisions | type == "object"))' "$TMP_DIR/registry.json" >/dev/null || {
  echo "live SCCP registry contains an invalid network, route ID or revision map" >&2
  exit 1
}

route_count="$(jq 'length' "$TMP_DIR/registry.json")"
revision_count="$(jq '[.[] | .revisions | length] | add // 0' "$TMP_DIR/registry.json")"
echo "live SCCP smoke ok ($public_env): $BASE_URL"
echo "governed_routes=$route_count retained_route_revisions=$revision_count"
