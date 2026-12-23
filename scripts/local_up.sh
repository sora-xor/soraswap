#!/bin/zsh
set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/common.sh"

if (( $# > 1 )) || [[ -n "${1:-}" && "${1:-}" != "--isolated" ]]; then
  echo "usage: scripts/local_up.sh [--isolated]" >&2
  exit 2
fi
localnet_dir="$DEFAULT_LOCALNET_DIR"
if [[ "$localnet_dir" != /* ]]; then
  localnet_dir="$SORASWAP_ROOT/$localnet_dir"
fi
peer_pid_file="$localnet_dir/peer0.pid"
local_client="$localnet_dir/client.toml"
base_api_port="${SORASWAP_LOCALNET_BASE_API_PORT:-8080}"
base_p2p_port="${SORASWAP_LOCALNET_BASE_P2P_PORT:-1337}"
consensus_mode="${SORASWAP_LOCALNET_CONSENSUS_MODE:-npos}"
localnet_peers="${SORASWAP_LOCALNET_PEERS:-4}"
ready_timeout_secs="${SORASWAP_LOCALNET_READY_TIMEOUT_SECS:-300}"
localnet_block_cadence_ms="${SORASWAP_LOCALNET_BLOCK_CADENCE_MS:-}"
localnet_toolchain_target_dir="${localnet_dir}.toolchain"

soraswap_require_positive_integer_at_most_setting "SORASWAP_LOCALNET_BASE_API_PORT" "$base_api_port" 65535 || exit 1
soraswap_require_positive_integer_at_most_setting "SORASWAP_LOCALNET_BASE_P2P_PORT" "$base_p2p_port" 65535 || exit 1
soraswap_require_positive_integer_at_most_setting "SORASWAP_LOCALNET_PEERS" "$localnet_peers" 31 || exit 1
soraswap_require_positive_integer_setting "SORASWAP_LOCALNET_READY_TIMEOUT_SECS" "$ready_timeout_secs" || exit 1
if (( localnet_peers < 4 || (localnet_peers - 1) % 3 != 0 )); then
  echo "SORASWAP_LOCALNET_PEERS must select a Sumeragi committee of 4, 7, ..., 31 peers" >&2
  exit 1
fi
[[ -z "$localnet_block_cadence_ms" ]] || soraswap_require_positive_integer_setting "SORASWAP_LOCALNET_BLOCK_CADENCE_MS" "$localnet_block_cadence_ms" || exit 1

if [[ "${1:-}" == "--isolated" ]]; then
  if [[ -e "$localnet_dir" || -L "$localnet_dir" ]]; then
    echo "isolated localnet output must be new: $(soraswap_display_path "$localnet_dir")" >&2
    exit 1
  fi
elif [[ -f "$peer_pid_file" ]]; then
  pid="$(cat "$peer_pid_file")"
  if kill -0 "$pid" 2>/dev/null; then
    echo "local Nexus already appears to be running under pid $pid" >&2
    exit 1
  fi
fi

mkdir -p "$SORASWAP_ROOT/tmp"
ensure_localnet_tool_bins
mkdir -p "$localnet_toolchain_target_dir/debug"
command ln -sfn "$SORASWAP_ACTIVE_IROHA3D_BIN" \
  "$localnet_toolchain_target_dir/debug/iroha3d"
command ln -sfn "$SORASWAP_ACTIVE_LOCALNET_IROHA_BIN" \
  "$localnet_toolchain_target_dir/debug/iroha"
command ln -sfn "$SORASWAP_ACTIVE_LOCALNET_KAGAMI_BIN" \
  "$localnet_toolchain_target_dir/debug/kagami"

localnet_args=(
  --iroha-dir "$SORASWAP_IROHA_ROOT"
  --out-dir "$localnet_dir"
  --peers "$localnet_peers"
  --consensus-mode "$consensus_mode"
  --base-api-port "$base_api_port"
  --base-p2p-port "$base_p2p_port"
  --bind-host 127.0.0.1
  --public-host 127.0.0.1
  --timeout "$ready_timeout_secs"
  --target-dir "$localnet_toolchain_target_dir"
  --no-build
)

if [[ "${1:-}" != "--isolated" ]]; then
  localnet_args+=(--force)
fi
if [[ -n "$localnet_block_cadence_ms" ]]; then
  localnet_args+=(--block-cadence-ms "$localnet_block_cadence_ms")
fi
IROHAD_BIN="$localnet_toolchain_target_dir/debug/iroha3d" \
  NORITO_SKIP_BINDINGS_SYNC=1 SKIP_TOOL_BUILD=true \
  bash "$SORASWAP_IROHA_ROOT/scripts/deploy_localnet.sh" "${localnet_args[@]}"

torii_url="$(torii_url_from_config "$local_client")"

echo "started local Nexus using generated localnet in $(soraswap_display_path "$localnet_dir")"
echo "client config: $(soraswap_display_path "$local_client")"
echo "torii url: $torii_url"
