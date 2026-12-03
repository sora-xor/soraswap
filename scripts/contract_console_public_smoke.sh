#!/bin/zsh
set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/common.sh"

public_env="${SORASWAP_PUBLIC_ENV:-testnet}"
case "$public_env" in
  testnet|production) ;;
  *) echo "unsupported public environment: $public_env" >&2; exit 1 ;;
esac
require_public_mutation_consent "$public_env" "$public_env console smoke"

# Native SCCP releases XOR from its own escrow. Calling finalize_inbound on
# the contract would authorize a separate payout from the SoraSwap vault.
echo "$public_env console smoke blocked: native SCCP settlement has no verified binding to the SoraSwap bridge vault" >&2
exit 1
