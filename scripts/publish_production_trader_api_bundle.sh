#!/bin/zsh
set -euo pipefail

# Resolve in zsh before the publisher removes its credential from the environment.
SCRIPT_ROOT="${0:A:h}"

export SORASWAP_PUBLIC_ENV=production
0="$SCRIPT_ROOT/publish_trader_api_bundle.sh"
source "$SCRIPT_ROOT/publish_trader_api_bundle.sh" "$@"
