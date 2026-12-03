#!/bin/zsh
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
source "$SCRIPT_DIR/common.sh"
soraswap_require_contract_source_hygiene "$SORASWAP_ROOT" "contract toolchain failed" || exit 1
ensure_koto_bin
cd "$SORASWAP_ROOT"
exec python3 "$SCRIPT_DIR/contract_toolchain.py" --koto "$SORASWAP_ACTIVE_KOTO_BIN" "$@"
