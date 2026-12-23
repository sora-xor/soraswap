#!/bin/zsh
set -euo pipefail

SORASWAP_SCRIPT_DIR="${SORASWAP_SCRIPT_DIR:-$(cd "$(dirname "$0")" && pwd)}"
SORASWAP_ROOT="${SORASWAP_ROOT:-$(cd "$SORASWAP_SCRIPT_DIR/.." && pwd)}"

soraswap_resolve_iroha_root() {
  local candidate search_root parent

  if [[ -n "${SORASWAP_IROHA_ROOT:-}" ]]; then
    if [[ ! -d "$SORASWAP_IROHA_ROOT" ]]; then
      echo "SORASWAP_IROHA_ROOT is not a directory: $SORASWAP_IROHA_ROOT" >&2
      return 1
    fi
    (cd "$SORASWAP_IROHA_ROOT" && pwd -P)
    return
  fi

  search_root="$SORASWAP_ROOT"
  while [[ "$search_root" != "/" ]]; do
    parent="${search_root:h}"
    candidate="$parent/iroha"
    if [[ -f "$candidate/Cargo.toml" \
      && -d "$candidate/crates/irohad" \
      && -d "$candidate/crates/iroha_cli" ]]; then
      (cd "$candidate" && pwd -P)
      return
    fi
    search_root="$parent"
  done

  echo "unable to locate the Iroha workspace; set SORASWAP_IROHA_ROOT" >&2
  return 1
}

SORASWAP_IROHA_ROOT="$(soraswap_resolve_iroha_root)"
SORASWAP_COMMON_SOURCE_FILE="${${(%):-%N}:A}"
SORASWAP_SECURE_CLIENT_CONFIG_TOOL="${SORASWAP_SECURE_CLIENT_CONFIG_TOOL:-${SORASWAP_COMMON_SOURCE_FILE:h}/secure_client_config.py}"
SORASWAP_CONTRACT_VIEW_NORMALIZER="${SORASWAP_CONTRACT_VIEW_NORMALIZER:-${SORASWAP_COMMON_SOURCE_FILE:h}/normalize_contract_view_response.py}"
SORASWAP_TAIRA_XOR_ASSET_DEFINITION_ID="6TEAJqbb8oEPmLncoNiMRbLEK6tw"
SORASWAP_TAIRA_XOR_ASSET_ALIAS="xor#universal"
SORASWAP_TAIRA_XOR_ASSET_SCALE="9"
SORASWAP_BASE_ASSET_ALIAS="${SORASWAP_BASE_ASSET_ALIAS:-$SORASWAP_TAIRA_XOR_ASSET_ALIAS}"
SORASWAP_FEE_ASSET_ALIAS="${SORASWAP_FEE_ASSET_ALIAS:-$SORASWAP_BASE_ASSET_ALIAS}"
SORASWAP_LOCAL_FEE_ASSET_LABEL="${SORASWAP_LOCAL_FEE_ASSET_LABEL:-$SORASWAP_TAIRA_XOR_ASSET_ALIAS}"
SORASWAP_LOCAL_FEE_ASSET_DEFINITION_ID="${SORASWAP_LOCAL_FEE_ASSET_DEFINITION_ID:-$SORASWAP_TAIRA_XOR_ASSET_DEFINITION_ID}"
SORASWAP_TESTNET_FEE_ASSET_DEFINITION_ID="${SORASWAP_TESTNET_FEE_ASSET_DEFINITION_ID:-$SORASWAP_TAIRA_XOR_ASSET_DEFINITION_ID}"
SORASWAP_TESTNET_FEE_ASSET_LABEL="${SORASWAP_TESTNET_FEE_ASSET_LABEL:-$SORASWAP_TESTNET_FEE_ASSET_DEFINITION_ID}"
SORASWAP_PRODUCTION_FEE_ASSET_DEFINITION_ID="${SORASWAP_PRODUCTION_FEE_ASSET_DEFINITION_ID:-}"
SORASWAP_PRODUCTION_FEE_ASSET_LABEL="${SORASWAP_PRODUCTION_FEE_ASSET_LABEL:-}"
SORASWAP_XOR_ASSET_DEFINITION_ID="${SORASWAP_XOR_ASSET_DEFINITION_ID:-6TEAJqbb8oEPmLncoNiMRbLEK6tw}"
SORASWAP_USDT_ASSET_DEFINITION_ID="${SORASWAP_USDT_ASSET_DEFINITION_ID:-7Dsw1EgqCsPmv9HpEztf26xEL2qo}"
SORASWAP_USDC_ASSET_DEFINITION_ID="${SORASWAP_USDC_ASSET_DEFINITION_ID:-4wicsaHQFueXc3GKLG7WoQaKMWWq}"
SORASWAP_KUSD_ASSET_DEFINITION_ID="${SORASWAP_KUSD_ASSET_DEFINITION_ID:-6Fjwa298w3A7KDnGxjFncsfqj8qC}"
SORASWAP_N3X_ASSET_DEFINITION_ID="${SORASWAP_N3X_ASSET_DEFINITION_ID:-5N3DQmQr8sx9bKRU87WVkqQR6D2j}"
# Share token of the launch vault: the vault mints only this asset, never n3x.
SORASWAP_VN3X_ASSET_DEFINITION_ID="${SORASWAP_VN3X_ASSET_DEFINITION_ID:-6HgSXPEdtzcYGgJz3ej3o4W5Cqc8}"
SORASWAP_TREASURY_PUBLIC_KEY_DEFAULT="ed0120CEF83A365F125EF1CB8F040290A4C5D23561A24CC4C6782AC07506C77003AF00"
DEFAULT_LOCALNET_DIR="${SORASWAP_LOCALNET_DIR:-$SORASWAP_ROOT/tmp/iroha-localnet}"
DEFAULT_LOCAL_CLIENT="$DEFAULT_LOCALNET_DIR/client.toml"
DEFAULT_TESTNET_CLIENT="$SORASWAP_ROOT/config/testnet/taira.client.toml"
DEFAULT_PRODUCTION_CLIENT="$SORASWAP_ROOT/config/production/production.client.toml"
# The `/v1/contracts/call` wrapper expects an explicit positive gas limit.
# Keep the default aligned with the verified local smoke path and README docs;
# callers can still override this per-run for heavier scenarios.
SORASWAP_SMOKE_GAS_LIMIT="${SORASWAP_SMOKE_GAS_LIMIT:-1500000}"
SORASWAP_TESTNET_CHAIN_ID_DEFAULT="fc56984b-2be7-431d-840e-21514d1883f0"
SORASWAP_TESTNET_NETWORK_ID_DEFAULT="hash:82531CE8EAE8BFF6BEECA4698BFD13A3BC8BEC5F0EE0D23D428C97FC17AB0F3B#3E94"
SORASWAP_TESTNET_CHAIN_DISCRIMINANT_DEFAULT="369"
SORASWAP_DEPLOYMENT_DATASPACE_ALIAS="universal"
SORASWAP_DEPLOYMENT_DATASPACE_ID="0"
SORASWAP_PRODUCTION_CHAIN_ID="${SORASWAP_PRODUCTION_CHAIN_ID:-}"
SORASWAP_PRODUCTION_MIN_FEE_BALANCE="${SORASWAP_PRODUCTION_MIN_FEE_BALANCE:-}"
SORASWAP_RECOMMENDED_TX_GOSSIP_FRAME_CAP="${SORASWAP_RECOMMENDED_TX_GOSSIP_FRAME_CAP:-13631488}"
SORASWAP_TX_PIPELINE_WAIT_SECS="${SORASWAP_TX_PIPELINE_WAIT_SECS:-120}"
SORASWAP_TX_COMMITTED_WAIT_SECS="${SORASWAP_TX_COMMITTED_WAIT_SECS:-120}"
SORASWAP_PUBLIC_TX_COMMITTED_WAIT_SECS="${SORASWAP_PUBLIC_TX_COMMITTED_WAIT_SECS:-}"
SORASWAP_TX_LOOKUP_COMMAND_TIMEOUT_SECS="${SORASWAP_TX_LOOKUP_COMMAND_TIMEOUT_SECS:-2}"
SORASWAP_CONTRACT_CALL_MAX_TIME_SECS="${SORASWAP_CONTRACT_CALL_MAX_TIME_SECS:-120}"
SORASWAP_CONTRACT_CALL_RETRY_COUNT="${SORASWAP_CONTRACT_CALL_RETRY_COUNT:-4}"
SORASWAP_CONTRACT_CALL_RETRY_DELAY_SECS="${SORASWAP_CONTRACT_CALL_RETRY_DELAY_SECS:-2}"
SORASWAP_CONTRACT_CALL_TRANSACTION_TTL_MS="${SORASWAP_CONTRACT_CALL_TRANSACTION_TTL_MS:-900000}"
SORASWAP_PUBLIC_CONTRACT_CALL_TRANSACTION_TTL_MS="${SORASWAP_PUBLIC_CONTRACT_CALL_TRANSACTION_TTL_MS:-1800000}"
SORASWAP_CONTRACT_VIEW_MAX_TIME_SECS="${SORASWAP_CONTRACT_VIEW_MAX_TIME_SECS:-30}"
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT="${SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT:-60}"
SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_DELAY_SECS="${SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_DELAY_SECS:-2}"
SORASWAP_TORII_READ_MAX_TIME_SECS="${SORASWAP_TORII_READ_MAX_TIME_SECS:-10}"
SORASWAP_TORII_READ_RETRY_COUNT="${SORASWAP_TORII_READ_RETRY_COUNT:-6}"
SORASWAP_TORII_READ_RETRY_DELAY_SECS="${SORASWAP_TORII_READ_RETRY_DELAY_SECS:-2}"
SORASWAP_PUBLIC_WRITE_HEALTH_QUEUE_MAX="${SORASWAP_PUBLIC_WRITE_HEALTH_QUEUE_MAX:-10}"
SORASWAP_PUBLIC_WRITE_HEALTH_AGE_MAX_MS="${SORASWAP_PUBLIC_WRITE_HEALTH_AGE_MAX_MS:-30000}"
SORASWAP_PUBLIC_WRITE_HEALTH_RETRY_COUNT="${SORASWAP_PUBLIC_WRITE_HEALTH_RETRY_COUNT:-3}"
SORASWAP_PUBLIC_WRITE_HEALTH_RETRY_DELAY_SECS="${SORASWAP_PUBLIC_WRITE_HEALTH_RETRY_DELAY_SECS:-5}"
SORASWAP_PUBLIC_SUBMIT_HEALTH_RETRY_COUNT="${SORASWAP_PUBLIC_SUBMIT_HEALTH_RETRY_COUNT:-24}"
SORASWAP_PUBLIC_SUBMIT_HEALTH_RETRY_DELAY_SECS="${SORASWAP_PUBLIC_SUBMIT_HEALTH_RETRY_DELAY_SECS:-5}"
SORASWAP_PUBLIC_TX_WAIT_QUEUED_STALL_MAX_MS="${SORASWAP_PUBLIC_TX_WAIT_QUEUED_STALL_MAX_MS:-180000}"
SORASWAP_CONTRACT_ALIAS_RESOLVE_RETRY_COUNT="${SORASWAP_CONTRACT_ALIAS_RESOLVE_RETRY_COUNT:-5}"
SORASWAP_CONTRACT_ALIAS_RESOLVE_RETRY_DELAY_SECS="${SORASWAP_CONTRACT_ALIAS_RESOLVE_RETRY_DELAY_SECS:-1}"
typeset -gA SORASWAP_LOCAL_ORACLE_KEYPAIR_CACHE
SORASWAP_PLACEHOLDER_TOKEN_PATTERN='change[_ -]?me|changeme|replace[_ -]?me|replaceme|todo|tbd|placeholder'
SORASWAP_PLACEHOLDER_VALUE_PATTERN="${SORASWAP_PLACEHOLDER_TOKEN_PATTERN}|^[[:space:]]*<[^<>[:cntrl:]]+>[[:space:]]*$|^[[:space:]]*(none|null|n/?a|example)[[:space:]]*$"
SORASWAP_RESERVED_PUBLIC_ENDPOINT_PATTERN='(^|[^[:alnum:]_-])(([[:alnum:]-]+\.)*(example|invalid|test|localhost)|([[:alnum:]-]+\.)*example\.(com|org|net))([/:"[:space:]]|$)'
SORASWAP_CLIENT_CONFIG_PLACEHOLDER_PATTERN="${SORASWAP_PLACEHOLDER_TOKEN_PATTERN}|${SORASWAP_RESERVED_PUBLIC_ENDPOINT_PATTERN}|127\\.0\\.0\\.1|0\\.0\\.0\\.0|\\[::1\\]|\\[::\\]|=[[:space:]]*[\"'](none|null|n/?a|example)[\"']|=[[:space:]]*[\"']<[^\"'\r\n]+>[\"']"

utc_timestamp() {
  env TZ=UTC date '+%Y%m%dT%H%M%SZ'
}

soraswap_current_time_millis() {
  local now seconds fraction millis_part

  if zmodload zsh/datetime 2>/dev/null; then
    now="${EPOCHREALTIME:-}"
    if [[ "$now" == <->.* ]]; then
      seconds="${now%%.*}"
      fraction="${now#*.}000"
      millis_part="${fraction[1,3]}"
      printf '%s\n' $(( seconds * 1000 + 10#$millis_part ))
      return 0
    fi
  fi

  printf '%s\n' $(( $(date '+%s') * 1000 ))
}

soraswap_next_contract_call_creation_time_ms() {
  local now

  typeset -gi SORASWAP_LAST_CONTRACT_CALL_CREATION_TIME_MS="${SORASWAP_LAST_CONTRACT_CALL_CREATION_TIME_MS:-0}"
  now="$(soraswap_current_time_millis)" || return 1
  soraswap_require_nonnegative_integer_setting "contract call creation_time_ms" "$now" || return 1
  if (( now <= SORASWAP_LAST_CONTRACT_CALL_CREATION_TIME_MS )); then
    now=$(( SORASWAP_LAST_CONTRACT_CALL_CREATION_TIME_MS + 1 ))
  fi
  SORASWAP_LAST_CONTRACT_CALL_CREATION_TIME_MS="$now"
  printf '%s\n' "$now"
}

soraswap_value_looks_placeholder() {
  local value="${1:-}"
  [[ -n "$value" ]] || return 1
  soraswap_regex_match_i "$SORASWAP_PLACEHOLDER_VALUE_PATTERN" "$value"
}

soraswap_regex_match_i() {
  local pattern="$1"
  local value="${2:-}"

  if (( $+commands[rg] )); then
    rg -i -q "$pattern" <<<"$value"
    return $?
  fi

  grep -Eiq -- "$pattern" <<<"$value"
}

soraswap_env_value() {
  local name="$1"
  local value

  eval "value=\"\${${name}:-}\""
  printf '%s' "$value"
}

soraswap_trim_rwa_ref() {
  local value="$1"

  value="${value#"${value%%[![:space:]]*}"}"
  value="${value%"${value##*[![:space:]]}"}"
  printf '%s' "$value"
}

soraswap_rwa_ref_looks_placeholder() {
  local value="$1"
  local trimmed lowered

  trimmed="$(soraswap_trim_rwa_ref "$value")"
  lowered="${(L)trimmed}"

  [[ -z "$trimmed" ]] && return 0
  case "$lowered" in
    \<*\>|*change_me*|*change-me*|*change\ me*|*changeme*|*replace_me*|*replace-me*|*replace\ me*|*replaceme*|*todo*|*tbd*|*placeholder*|none|null|n/a|na|example)
      return 0
      ;;
    *127.0.0.1*)
      return 0
      ;;
    *external\ approval\ id\ or\ url*|*external\ legal\ review\ id\ or\ url*|*external\ compliance\ policy\ id\ or\ url*|*external\ nav\ source\ id\ or\ url*|*external\ redemption\ terms\ id\ or\ url*)
      return 0
      ;;
  esac
  if [[ "$lowered" == *0.0.0.0* || "$lowered" == *"[::1]"* || "$lowered" == *"[::]"* ]]; then
    return 0
  fi

  if soraswap_regex_match_i "$SORASWAP_RESERVED_PUBLIC_ENDPOINT_PATTERN" "$trimmed"; then
    return 0
  fi

  return 1
}

soraswap_rwa_ref_has_control_chars() {
  local value="$1"
  local trimmed

  trimmed="$(soraswap_trim_rwa_ref "$value")"
  [[ "$trimmed" == *[$'\001'-$'\037'$'\177']* ]]
}

soraswap_required_rwa_ref_fields() {
  printf '%s\n' \
    issuer_approval_ref \
    legal_review_ref \
    compliance_policy_ref \
    nav_source_ref \
    redemption_terms_ref
}

soraswap_rwa_ref_env_name_for_field() {
  case "$1" in
    issuer_approval_ref)
      printf '%s\n' SORASWAP_RWA_ISSUER_APPROVAL_REF
      ;;
    legal_review_ref)
      printf '%s\n' SORASWAP_RWA_LEGAL_REVIEW_REF
      ;;
    compliance_policy_ref)
      printf '%s\n' SORASWAP_RWA_COMPLIANCE_POLICY_REF
      ;;
    nav_source_ref)
      printf '%s\n' SORASWAP_RWA_NAV_SOURCE_REF
      ;;
    redemption_terms_ref)
      printf '%s\n' SORASWAP_RWA_REDEMPTION_TERMS_REF
      ;;
    *)
      return 1
      ;;
  esac
}

soraswap_rwa_ref_value_for_field() {
  local field="$1"
  local env_name

  env_name="$(soraswap_rwa_ref_env_name_for_field "$field")" || return 1
  soraswap_trim_rwa_ref "$(soraswap_env_value "$env_name")"
}

soraswap_validate_required_rwa_refs() {
  local field value

  for field in $(soraswap_required_rwa_ref_fields); do
    value="$(soraswap_rwa_ref_value_for_field "$field")"
    if [[ -z "$value" ]]; then
      printf 'missing %s\n' "$field"
      return 1
    fi
    if soraswap_rwa_ref_has_control_chars "$value"; then
      printf '%s contains control characters\n' "$field"
      return 1
    fi
    if soraswap_rwa_ref_looks_placeholder "$value"; then
      printf '%s looks like placeholder content\n' "$field"
      return 1
    fi
  done

  return 0
}

soraswap_default_rwa_release_enabled_for_env() {
  case "$1" in
    local)
      printf '%s\n' 1
      ;;
    testnet|production)
      printf '%s\n' 0
      ;;
    *)
      printf '%s\n' 0
      ;;
  esac
}

soraswap_rwa_release_enabled_setting_for_env() {
  local env="$1"
  local default_value value

  default_value="$(soraswap_default_rwa_release_enabled_for_env "$env")"
  value="${SORASWAP_ENABLE_RWA_RELEASE:-$default_value}"
  soraswap_require_binary_integer_setting "SORASWAP_ENABLE_RWA_RELEASE" "$value" || return 1
  printf '%s\n' "$value"
}

soraswap_rwa_release_enabled_json_for_env() {
  local value

  value="$(soraswap_rwa_release_enabled_setting_for_env "$1")" || return 1
  if [[ "$value" == "1" ]]; then
    printf '%s\n' true
  else
    printf '%s\n' false
  fi
}

soraswap_client_config_has_placeholder_values() {
  local config="$1"
  local uncommented_config

  [[ -f "$config" ]] || return 1
  uncommented_config="$(awk '
    {
      output = ""
      quote = ""
      for (idx = 1; idx <= length($0); idx++) {
        char = substr($0, idx, 1)
        if (quote != "") {
          output = output char
          if (char == quote) {
            quote = ""
          }
        } else if (char == "\"" || char == sprintf("%c", 39)) {
          quote = char
          output = output char
        } else if (char == "#") {
          break
        } else {
          output = output char
        }
      }
      if (output ~ /[^[:space:]]/) {
        print output
      }
    }
  ' "$config")"
  soraswap_regex_match_i "$SORASWAP_CLIENT_CONFIG_PLACEHOLDER_PATTERN" "$uncommented_config"
}

soraswap_secure_client_config_tool() {
  local root="${1:-$SORASWAP_ROOT}"
  shift

  python3 "$SORASWAP_SECURE_CLIENT_CONFIG_TOOL" \
    --repo-root "$root" \
    --public-env "${SORASWAP_PUBLIC_ENV:-}" \
    --taira-chain-id "$SORASWAP_TESTNET_CHAIN_ID_DEFAULT" \
    --taira-network-id "$SORASWAP_TESTNET_NETWORK_ID_DEFAULT" \
    --taira-discriminant "$SORASWAP_TESTNET_CHAIN_DISCRIMINANT_DEFAULT" \
    "$@"
}

soraswap_inspect_client_config() {
  local config="$1"
  local mode="${2:-metadata}"
  local root="${3:-$SORASWAP_ROOT}"
  local inferred_public_env=""
  local -a production_args

  if (( $+functions[public_env_for_config_path] )); then
    inferred_public_env="$(public_env_for_config_path "$config" 2>/dev/null || true)"
  fi
  production_args=()
  if [[ "$mode" == "production" \
    || "${SORASWAP_PUBLIC_ENV:-}" == "production" \
    || "$inferred_public_env" == "production" ]]; then
    production_args=(--production)
  fi
  [[ "$mode" != "production" ]] || mode=metadata
  case "$mode" in
    metadata|curl|auth-toml)
      ;;
    *)
      echo "unsupported client config inspection mode: $mode" >&2
      return 1
      ;;
  esac

  soraswap_secure_client_config_tool "$root" inspect \
    --config "$config" \
    "${production_args[@]}" \
    --format "$mode"
}

soraswap_validate_client_basic_auth() {
  soraswap_inspect_client_config "$1" metadata >/dev/null
}

soraswap_secure_temp_file() {
  local family="${1:-secret}"

  soraswap_secure_client_config_tool "$SORASWAP_ROOT" write-secret --family "$family" </dev/null
}

soraswap_secret_temp_from_stdin() {
  local family="$1"

  soraswap_secure_client_config_tool "$SORASWAP_ROOT" write-secret --family "$family"
}

soraswap_secure_unlink_owned_file() {
  local owned_path="${1:-}"

  [[ -n "$owned_path" ]] || return 0
  soraswap_secure_client_config_tool "$SORASWAP_ROOT" unlink-owned --path "$owned_path"
}

# Retry here, including in command substitutions whose locals the EXIT trap
# cannot see. Reopen and validate the original owned path on every attempt.
# A retry can reclaim the file but cannot turn a failed operation into success.
soraswap_cleanup_owned_file() {
  local owned_file="$1"
  if soraswap_secure_unlink_owned_file "$owned_file"; then
    return 0
  fi
  if ! soraswap_secure_unlink_owned_file "$owned_file"; then
    echo "could not confirm private file cleanup" >&2
  fi
  return 1
}

soraswap_secure_unlink_owned_files() {
  local owned_path
  local cleanup_status=0

  for owned_path in "$@"; do
    [[ -n "$owned_path" ]] || continue
    if ! soraswap_secure_unlink_owned_file "$owned_path"; then
      echo "refusing unsafe cleanup of generated file: $(soraswap_display_path "$owned_path")" >&2
      cleanup_status=1
    fi
  done
  return "$cleanup_status"
}

soraswap_secure_temp_directory() {
  local family="${1:-secrets}"

  soraswap_secure_client_config_tool "$SORASWAP_ROOT" create-owned-dir --family "$family"
}

soraswap_secure_cleanup_owned_directory() {
  local owned_dir="${1:-}"

  [[ -n "$owned_dir" ]] || return 0
  soraswap_secure_client_config_tool "$SORASWAP_ROOT" cleanup-owned-dir --path "$owned_dir"
}

soraswap_config_private_key_temp_file() {
  local config="$1"
  local family="${2:-private-key}"
  local public_env
  local -a production_args

  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  production_args=()
  [[ "$public_env" != "production" ]] || production_args=(--production)
  SORASWAP_PUBLIC_ENV="$public_env" \
    soraswap_secure_client_config_tool "$SORASWAP_ROOT" private-key-file \
      --config "$config" \
      "${production_args[@]}" \
      --family "$family"
}

soraswap_assert_client_output_clean() {
  local config="$1"
  shift
  local public_env secret_file
  local -a production_args secret_args

  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  production_args=()
  [[ "$public_env" != "production" ]] || production_args=(--production)
  secret_args=()
  for secret_file in "$@"; do
    [[ -n "$secret_file" ]] || continue
    secret_args+=(--secret-file "$secret_file")
  done
  SORASWAP_PUBLIC_ENV="$public_env" \
    soraswap_secure_client_config_tool "$SORASWAP_ROOT" assert-output-clean \
      --config "$config" \
      "${production_args[@]}" \
      "${secret_args[@]}"
}

soraswap_release_curl_output() {
  local config="$1" public_env
  shift
  local -a production_args
  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  production_args=()
  [[ "$public_env" != "production" ]] || production_args=(--production)
  SORASWAP_PUBLIC_ENV="$public_env" \
    soraswap_secure_client_config_tool "$SORASWAP_ROOT" release-curl-output \
      --config "$config" "${production_args[@]}" "$@"
}

soraswap_url_origin() {
  python3 - "$1" <<'PY'
import sys
import urllib.parse

raw = sys.argv[1]
if any(char.isspace() for char in raw) or "\\" in raw:
    raise SystemExit(1)
try:
    parsed = urllib.parse.urlsplit(raw)
    port = parsed.port
except ValueError:
    raise SystemExit(1)
if parsed.scheme.lower() not in {"http", "https"} or not parsed.hostname:
    raise SystemExit(1)
if parsed.username is not None or parsed.password is not None:
    raise SystemExit(1)
host = parsed.hostname.lower()
host_literal = f"[{host}]" if ":" in host else host
default = 443 if parsed.scheme.lower() == "https" else 80
origin = f"{parsed.scheme.lower()}://{host_literal}"
if port is not None and port != default:
    origin += f":{port}"
print(origin)
PY
}

soraswap_validate_production_torii_root_url() {
  python3 - "$1" <<'PY'
import sys
import urllib.parse

try:
    parsed = urllib.parse.urlsplit(sys.argv[1])
    _ = parsed.port
except ValueError:
    raise SystemExit(1)
if parsed.scheme.lower() != "https" or not parsed.hostname:
    raise SystemExit(1)
if parsed.username is not None or parsed.password is not None:
    raise SystemExit(1)
if parsed.path not in {"", "/"} or parsed.query or parsed.fragment:
    raise SystemExit(1)
PY
}

soraswap_canonical_account_discriminant() {
  local label="$1"
  local value="${2:-}"
  python3 - "$label" "$value" <<'PY'
import re
import sys

label, raw = sys.argv[1:3]
if not re.fullmatch(r"0|[1-9][0-9]*", raw):
    raise SystemExit(f"{label} must be a canonical unsigned decimal integer")
value = int(raw)
if not 1 <= value <= 65535:
    raise SystemExit(f"{label} must fit a nonzero u16")
print(raw)
PY
}

soraswap_invoke_immediate_submit_gate() {
  local function_name="${1:-}"
  local config="${2:-}"
  local label="${3:-ledger submission}"

  [[ -n "$function_name" ]] || return 0
  if [[ ! "$function_name" =~ '^[A-Za-z_][A-Za-z0-9_]*$' ]]; then
    echo "invalid immediate submission gate function name" >&2
    return 1
  fi
  if (( ! $+functions[$function_name] )); then
    echo "immediate submission gate is not a shell function: $function_name" >&2
    return 1
  fi
  "$function_name" "$config" "$label"
}

soraswap_invoke_accepted_submission_callback() {
  local function_name="${1:-}"
  local config="${2:-}"
  local label="${3:-ledger submission}"
  local transaction_hash="${4:-}"

  [[ -n "$function_name" ]] || return 0
  if [[ ! "$function_name" =~ '^[A-Za-z_][A-Za-z0-9_]*$' ]]; then
    echo "invalid accepted-submission callback function name" >&2
    return 1
  fi
  if (( ! $+functions[$function_name] )); then
    echo "accepted-submission callback is not a shell function: $function_name" >&2
    return 1
  fi
  [[ -n "$transaction_hash" ]] || {
    echo "accepted-submission callback requires a transaction hash" >&2
    return 1
  }
  "$function_name" "$config" "$label" "$transaction_hash"
}

soraswap_require_complete_torii_fanout_headers() {
  python3 - "${SORASWAP_SECURE_CLIENT_CONFIG_TOOL:h}" "$1" <<'FANOUT'
import sys
from pathlib import Path

sys.path.insert(0, sys.argv[1])
from secure_client_config import complete_fanout

if not complete_fanout(Path(sys.argv[2]).read_bytes()):
    raise SystemExit("incomplete Torii routed response")
FANOUT
}

soraswap_curl_for_config() {
  # Keep inspection and the saved Basic line private even under zsh -ax.
  setopt localoptions noxtrace noallexport
  local +x inspected auth_line
  local config="$1"
  shift
  local curl_bin="${SORASWAP_CURL_BIN:-curl}"
  local configured_origin request_url="" request_origin arg value public_env
  local stdout_file="" stderr_file="" header_file="" curl_status=1 release_status=0 cleanup_status=0 gate_status=0
  local -a curl_args output_arg_indices output_targets output_temp_files
  local idx output_index
  local protected_request=0

  curl_args=("$@")

  if [[ -z "$config" ]]; then
    soraswap_invoke_immediate_submit_gate \
      "${SORASWAP_IMMEDIATE_CURL_GATE_FUNCTION:-}" \
      "$config" \
      "${SORASWAP_IMMEDIATE_CURL_GATE_LABEL:-curl submission}" || return $?
    "$curl_bin" -q "$@"
    return $?
  fi
  inspected="$(soraswap_inspect_client_config "$config" curl)" || return 1
  configured_origin="${inspected%%$'\n'*}"
  auth_line="${inspected#*$'\n'}"
  [[ "$auth_line" != "-" ]] || auth_line=""
  readonly auth_line
  unset inspected
  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  if [[ -n "$auth_line" || "$public_env" == "testnet" || "$public_env" == "production" ]]; then
    protected_request=1
  fi

  if (( protected_request == 1 )); then
    # Consume each option with its value before admitting a single URL.
    curl_args=()
    output_arg_indices=()
    output_targets=()
    output_temp_files=()
    while (( $# )); do
      arg="$1"
      shift
      case "$arg" in
        -s|-S|-f|-sS|-fsS|--silent|--show-error|--fail|--fail-with-body)
          curl_args+=("$arg")
          continue
          ;;
        http://*|https://*)
          value="$arg"
          arg=--url
          ;;
        --output=*|--url=*|--header=*)
          value="${arg#*=}"
          arg="${arg%%=*}"
          ;;
        -o|--output|-H|--header|-X|--request|-w|--write-out|--url|--max-time|--data-binary)
          (( $# )) || return 1
          value="$1"
          shift
          ;;
        *)
          echo "unsupported argument for a protected Torii request" >&2
          return 1
          ;;
      esac

      case "$arg" in
        --url)
          [[ -z "$request_url" && ( "$value" == http://* || "$value" == https://* ) ]] || return 1
          request_url="$value"
          continue
          ;;
        -o|--output)
          [[ -n "$value" && "$value" != *'#'* ]] || return 1
          if [[ "$value" != /dev/null && "$value" != - ]]; then
            arg=-o
            output_arg_indices+=("$(( ${#curl_args[@]} + 2 ))")
            output_targets+=("$value")
          fi
          ;;
        -H|--header)
          case "$value" in
            'Accept: application/json'|'Content-Type: application/json'|'MCP-Protocol-Version: 2026-07-28'|'Mcp-Method: tools/list') ;;
            *) return 1 ;;
          esac
          ;;
        -X|--request)
          [[ "$value" == GET || "$value" == POST ]] || return 1
          ;;
        -w|--write-out)
          case "$value" in
            '%{http_code}'|'\n%{http_code}'|$'\n%{http_code}') ;;
            *) return 1 ;;
          esac
          ;;
        --max-time)
          [[ "$value" =~ '^[0-9]+([.][0-9]+)?$' ]] || return 1
          ;;
        --data-binary)
          [[ "$value" != @* || "$value" == @- ]] || return 1
          ;;
        *) return 1 ;;
      esac
      curl_args+=("$arg" "$value")
    done
    [[ -n "$request_url" ]] || return 1
    request_origin="$(soraswap_url_origin "$request_url")" || return 1
    if [[ "$request_origin" != "$configured_origin" ]]; then
      echo "refusing to send client authentication to a different Torii origin" >&2
      return 1
    fi
    curl_args+=(-- "$request_url")
    for (( output_index = 1; output_index <= ${#output_targets[@]}; output_index++ )); do
      output_temp_files+=("$(soraswap_secure_temp_file curl-response)") || {
        soraswap_secure_unlink_owned_files "${output_temp_files[@]}" || true
        return 1
      }
      idx="${output_arg_indices[$output_index]}"
      curl_args[$idx]="${output_temp_files[$output_index]}"
    done
    stdout_file="$(soraswap_secure_temp_file curl-stdout)" || {
      soraswap_secure_unlink_owned_files "${output_temp_files[@]}" || true
      return 1
    }
    stderr_file="$(soraswap_secure_temp_file curl-stderr)" || {
      soraswap_secure_unlink_owned_files "$stdout_file" "${output_temp_files[@]}" || true
      return 1
    }
    header_file="$(soraswap_secure_temp_file curl-headers)" || {
      soraswap_secure_unlink_owned_files "$stdout_file" "$stderr_file" "${output_temp_files[@]}" || true
      return 1
    }
    soraswap_invoke_immediate_submit_gate \
      "${SORASWAP_IMMEDIATE_CURL_GATE_FUNCTION:-}" \
      "$config" \
      "${SORASWAP_IMMEDIATE_CURL_GATE_LABEL:-curl submission}" || {
      gate_status=$?
      soraswap_secure_unlink_owned_files \
        "$stdout_file" "$stderr_file" "$header_file" "${output_temp_files[@]}" || true
      return "$gate_status"
    }
    if [[ -n "$auth_line" ]]; then
      if "$curl_bin" -q --globoff --compressed --dump-header "$header_file" --config <(builtin printf '%s\n' "$auth_line") "${curl_args[@]}" \
        >"$stdout_file" 2>"$stderr_file"; then
        curl_status=0
      else
        curl_status=$?
      fi
    else
      if "$curl_bin" -q --globoff --compressed --dump-header "$header_file" "${curl_args[@]}" >"$stdout_file" 2>"$stderr_file"; then
        curl_status=0
      else
        curl_status=$?
      fi
    fi
    # Validation and delivery share a single capture, even on a failed request.
    soraswap_release_curl_output "$config" --status "$curl_status" \
      --staged "$stdout_file" "$stderr_file" "$header_file" "${output_temp_files[@]}" \
      -- "${output_targets[@]}" 3< <(builtin printf '%s\n' "$auth_line") || release_status=$?
    case "$release_status" in
      0) ;;
      3) echo "incomplete Torii routed response" >&2 ;;
      4) echo "could not write protected curl output" >&2 ;;
      *) echo "authenticated Torii response credential echo was suppressed" >&2 ;;
    esac
    if ! soraswap_secure_unlink_owned_files "$stdout_file" "$stderr_file" "$header_file" "${output_temp_files[@]}"; then
      cleanup_status=1
    fi
    if (( release_status != 0 || cleanup_status != 0 )); then
      return 1
    fi
    return "$curl_status"
  fi
  soraswap_invoke_immediate_submit_gate \
    "${SORASWAP_IMMEDIATE_CURL_GATE_FUNCTION:-}" \
    "$config" \
    "${SORASWAP_IMMEDIATE_CURL_GATE_LABEL:-curl submission}" || return $?
  "$curl_bin" -q "${curl_args[@]}"
}

soraswap_require_secure_production_client_config() {
  local config="$1"
  local root="${2:-$SORASWAP_ROOT}"
  local config_abs root_abs config_rel

  if ! soraswap_inspect_client_config "$config" production "$root" >/dev/null; then
    echo "production client config failed secure file, TOML, Torii URL, auth, or discriminant validation: $(soraswap_display_path "$config")" >&2
    return 1
  fi

  config_abs="${config:A}"
  root_abs="${root:A}"
  if [[ "$config_abs" != "$root_abs/"* ]] \
    || ! git -C "$root_abs" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    echo "production client config must be an ignored, untracked file inside the SoraSwap worktree" >&2
    return 1
  fi
  config_rel="${config_abs#$root_abs/}"
  if git -C "$root_abs" ls-files --error-unmatch -- "$config_rel" >/dev/null 2>&1; then
    echo "production client config must be untracked: $config_rel" >&2
    return 1
  fi
  if ! git -C "$root_abs" check-ignore -q -- "$config_rel"; then
    echo "production client config must be ignored by git: $config_rel" >&2
    return 1
  fi
}

soraswap_display_path() {
  local path="${1:-}"
  local root_abs path_abs

  if [[ -z "$path" ]]; then
    return 0
  fi

  root_abs="${SORASWAP_ROOT:A}"
  path_abs="${path:A}"
  if [[ "$path_abs" == "$root_abs" ]]; then
    printf '.\n'
  elif [[ "$path_abs" == "$root_abs/"* ]]; then
    printf '%s\n' "${path_abs#$root_abs/}"
  elif [[ "$path" == /* ]]; then
    printf '%s\n' "${path:t}"
  else
    printf '%s\n' "$path"
  fi
}

soraswap_require_contract_source_hygiene() {
  local root="${1:-$SORASWAP_ROOT}"
  local prefix="${2:-soraswap}"
  local contract_path rel_contract_path

  [[ -d "$root/contracts" ]] || return 0

  while IFS= read -r -d '' contract_path; do
    [[ -n "$contract_path" ]] || continue
    rel_contract_path="${contract_path#$root/}"

    if [[ "$contract_path" == *.ko ]]; then
      continue
    fi
    if [[ "$rel_contract_path" == "contracts/shared/README.md" ]]; then
      continue
    fi

    echo "$prefix: contract source hygiene failed: $rel_contract_path is not a Kotodama .ko source" >&2
    return 1
  done < <(find "$root/contracts" -type f -print0 | LC_ALL=C sort -z)
}

soraswap_redact_runtime_paths_text() {
  local value

  if (( $# > 0 )); then
    value="${1:-}"
  else
    value="$(cat)"
  fi
  if [[ -z "$value" ]]; then
    return 0
  fi

  perl -0pe '
    sub _soraswap_path_basename {
      my $path = shift;
      $path =~ s#.*/##;
      return $path;
    }
    sub _soraswap_path_redaction {
      my $path = shift;
      my $kind = ($path =~ m#(?:^|/)Users/#) ? "[local-path]" : "[runtime-path]";
      return $kind . "/" . _soraswap_path_basename($path);
    }
    s#file://(?:localhost)?/(?:Users|private/var/folders|var/folders|private/tmp|tmp)/[^\s",}\]]+#_soraswap_path_redaction($&)#ge;
    s#file:/(?:Users|private/var/folders|var/folders|private/tmp|tmp)/[^\s",}\]]+#_soraswap_path_redaction($&)#ge;
    s#(?<![A-Za-z0-9:/])(?:/private)?/var/folders/[^\s",}\]]+#"[runtime-path]/" . _soraswap_path_basename($&)#ge;
    s#(?<![A-Za-z0-9:/])(?:/private)?/tmp/[^\s",}\]]+#"[runtime-path]/" . _soraswap_path_basename($&)#ge;
    s#(?<![A-Za-z0-9:/])/Users/[^\s",}\]]+#"[local-path]/" . _soraswap_path_basename($&)#ge;
  ' <<<"$value"
}

soraswap_redact_sensitive_text() {
  local value
  local redacted_json

  if (( $# > 0 )); then
    value="${1:-}"
  else
    value="$(cat)"
  fi
  if [[ -z "$value" ]]; then
    return 0
  fi
  if jq -e . >/dev/null 2>&1 <<<"$value"; then
    redacted_json="$(python3 -c '
import json
import re
import sys
import urllib.parse

sys.path.insert(0, sys.argv[1])
from native_authorization import is_public_authorization, manifest_policies

SENSITIVE_KEYS = {
    "privatekey",
    "secret",
    "mnemonic",
    "token",
    "accesstoken",
    "refreshtoken",
    "apitoken",
    "apikey",
    "authorization",
    "bearertoken",
    "clientsecret",
    "password",
    "passphrase",
}
SENSITIVE_PATTERNS = [
    re.compile(r"((?:authorization)\s*[:=]\s*)Bearer\s+[^,\r\n\s]+", re.IGNORECASE),
    re.compile(r"((?:authorization)\s*[:=]\s*)Basic\s+[A-Za-z0-9+/=]+", re.IGNORECASE),
    re.compile(r"((?:--?)authorization(?:=|\s+))Bearer\s+[^,\r\n\s]+", re.IGNORECASE),
    re.compile(r"((?:--?)authorization(?:=|\s+))Basic\s+[A-Za-z0-9+/=]+", re.IGNORECASE),
    re.compile(
        r"(?<![?&#A-Za-z0-9_-])((?:\"(?:private[_ -]?key|privateKey|secret|mnemonic|api[_ -]?token|apiToken|access[_ -]?token|accessToken|refresh[_ -]?token|refreshToken|api[_ -]?key|apiKey|authorization|bearer[_ -]?token|bearerToken|client[_ -]?secret|clientSecret|token|password|passphrase)\"|(?:private[_ -]?key|privateKey|secret|mnemonic|api[_ -]?token|apiToken|access[_ -]?token|accessToken|refresh[_ -]?token|refreshToken|api[_ -]?key|apiKey|authorization|bearer[_ -]?token|bearerToken|client[_ -]?secret|clientSecret|token|password|passphrase))\s*[:=]\s*)(\"[^\"]*\"|[^,}\s]+)",
        re.IGNORECASE,
    ),
    re.compile(
        r"(?<![?&#A-Za-z0-9_-])((?:--?)(?:private[-_]?key|secret|mnemonic|api[-_]?token|access[-_]?token|refresh[-_]?token|api[-_]?key|authorization|bearer[-_]?token|client[-_]?secret|token|password|passphrase)(?:=|\s+))(\"[^\"]*\"|[^,\s]+)",
        re.IGNORECASE,
    ),
]
URL_PATTERN = re.compile(r"\b[a-z][a-z0-9+.-]*://[^\s\"\)\]}>]+", re.IGNORECASE)


def sensitive_key(value):
    normalized = re.sub(r"[^a-z0-9]", "", str(value).lower())
    return normalized in SENSITIVE_KEYS


def redact_url_params(value):
    if not value:
        return value
    parts = []
    changed = False
    for raw_part in value.split("&"):
        if "=" in raw_part:
            key, raw_param_value = raw_part.split("=", 1)
        else:
            key, raw_param_value = raw_part, ""
        if sensitive_key(urllib.parse.unquote_plus(key)):
            parts.append(f"{key}=[redacted]")
            changed = True
        else:
            parts.append(raw_part)
    return "&".join(parts) if changed else value


def redact_url_value(match):
    raw = match.group(0)
    try:
        parsed = urllib.parse.urlsplit(raw)
    except ValueError:
        return raw
    if not parsed.scheme or not parsed.netloc:
        return raw

    netloc = parsed.netloc
    if "@" in netloc:
        netloc = "[redacted]@" + netloc.rsplit("@", 1)[1]

    query = redact_url_params(parsed.query)
    fragment = redact_url_params(parsed.fragment)
    if netloc == parsed.netloc and query == parsed.query and fragment == parsed.fragment:
        return raw
    return urllib.parse.urlunsplit((parsed.scheme, netloc, parsed.path, query, fragment))


def redact_text(value):
    text = str(value)
    text = URL_PATTERN.sub(redact_url_value, text)
    for pattern in SENSITIVE_PATTERNS:
        text = pattern.sub(lambda match: match.group(1) + "\"[redacted]\"", text)
    return text


class JsonNumber:
    def __init__(self, literal):
        self.literal = literal


def redacted_json(value):
    if isinstance(value, JsonNumber):
        return value.literal
    if isinstance(value, str):
        return json.dumps(redact_text(value), ensure_ascii=False)
    if isinstance(value, list):
        return "[" + ",".join(redacted_json(item) for item in value) + "]"
    if isinstance(value, dict):
        redacted = {}
        for raw_key, item in value.items():
            key = json.dumps(redact_text(raw_key), ensure_ascii=False)
            native_authorization = is_public_authorization(raw_key, item, policies)
            redacted[key] = json.dumps("[redacted]") if sensitive_key(raw_key) and not native_authorization else redacted_json(item)
        return "{" + ",".join(key + ":" + item for key, item in redacted.items()) + "}"
    return json.dumps(value)


document = json.load(sys.stdin, parse_float=JsonNumber, parse_int=JsonNumber)
policies = manifest_policies(document)
print(redacted_json(document))
' "${SORASWAP_COMMON_SOURCE_FILE:h}" <<<"$value" 2>/dev/null)" && {
      soraswap_redact_runtime_paths_text "$redacted_json"
      return 0
    }
  fi

  perl -0pe '
    s~\b([a-z][a-z0-9+.-]*://)[^/\s:@?#]+(?::[^/\s@?#]*)?@~${1}[redacted]@~gim;
    s~([?&#](?:private[-_]?key|secret|mnemonic|api[-_]?token|access[-_]?token|refresh[-_]?token|api[-_]?key|authorization|bearer[-_]?token|client[-_]?secret|token|password|passphrase)=)[^&#\s",}\]]+~${1}[redacted]~gim;
    s/((?:authorization)\s*[:=]\s*)Bearer\s+[^,\r\n[:space:]]+/$1"[redacted]"/gim;
    s/((?:authorization)\s*[:=]\s*)Basic\s+[A-Za-z0-9+\/=]+/$1"[redacted]"/gim;
    s/((?:--?)authorization(?:=|\s+))Bearer\s+[^,\r\n[:space:]]+/$1"[redacted]"/gim;
    s/((?:--?)authorization(?:=|\s+))Basic\s+[A-Za-z0-9+\/=]+/$1"[redacted]"/gim;
    s/(?<![?&#A-Za-z0-9_-])((?:"(?:private[_ -]?key|privateKey|secret|mnemonic|api[_ -]?token|apiToken|access[_ -]?token|accessToken|refresh[_ -]?token|refreshToken|api[_ -]?key|apiKey|authorization|bearer[_ -]?token|bearerToken|client[_ -]?secret|clientSecret|token|password|passphrase)"|(?:private[_ -]?key|privateKey|secret|mnemonic|api[_ -]?token|apiToken|access[_ -]?token|accessToken|refresh[_ -]?token|refreshToken|api[_ -]?key|apiKey|authorization|bearer[_ -]?token|bearerToken|client[_ -]?secret|clientSecret|token|password|passphrase))\s*[:=]\s*)("[^"]*"|'\''[^'\'']*'\''|[^,}\s]+)/$1"[redacted]"/gim;
    s/(?<![?&#A-Za-z0-9_-])((?:--?)(?:private[-_]?key|secret|mnemonic|api[-_]?token|access[-_]?token|refresh[-_]?token|api[-_]?key|authorization|bearer[-_]?token|client[-_]?secret|token|password|passphrase)(?:=|\s+))("[^"]*"|'\''[^'\'']*'\''|[^,\s]+)/$1"[redacted]"/gim;
  ' <<<"$value" | soraswap_redact_runtime_paths_text
}

soraswap_print_preflight_report_reasons() {
  local preflight_file="$1"
  local label="${2-preflight}"
  local reason_prefix

  if [[ -n "$label" ]]; then
    reason_prefix="$label "
  else
    reason_prefix=""
  fi

  if jq -e '(.blockers // []) | type == "array" and length > 0' "$preflight_file" >/dev/null 2>&1; then
    while IFS= read -r blocker; do
      [[ -n "$blocker" ]] || continue
      echo "  ${reason_prefix}blocker: $(soraswap_redact_sensitive_text "$blocker")" >&2
    done < <(jq -r '(.blockers // [])[] | tostring' "$preflight_file" 2>/dev/null || true)
  fi

  if jq -e '(.warnings // []) | type == "array" and length > 0' "$preflight_file" >/dev/null 2>&1; then
    while IFS= read -r warning; do
      [[ -n "$warning" ]] || continue
      echo "  ${reason_prefix}warning: $(soraswap_redact_sensitive_text "$warning")" >&2
    done < <(jq -r '(.warnings // [])[] | tostring' "$preflight_file" 2>/dev/null || true)
  fi

  if jq -e '(.endpoint.health_issues // []) | type == "array" and length > 0' "$preflight_file" >/dev/null 2>&1; then
    while IFS= read -r health_issue; do
      [[ -n "$health_issue" ]] || continue
      echo "  ${reason_prefix}health issue: $(soraswap_redact_sensitive_text "$health_issue")" >&2
    done < <(jq -r '(.endpoint.health_issues // [])[] | tostring' "$preflight_file" 2>/dev/null || true)
  fi

  if jq -e '(.status // "") == "ready" or (.endpoint.health != null)' "$preflight_file" >/dev/null 2>&1; then
    if ! jq -e '((.endpoint.health.status.http_status // "") | tostring) == "200" and .endpoint.health.status.json_available == true' "$preflight_file" >/dev/null 2>&1; then
      echo "  ${reason_prefix}health issue: status endpoint health snapshot is not JSON-ready" >&2
    fi
    if ! jq -e '((.endpoint.health.sumeragi.http_status // "") | tostring) == "200" and .endpoint.health.sumeragi.json_available == true' "$preflight_file" >/dev/null 2>&1; then
      echo "  ${reason_prefix}health issue: sumeragi endpoint health snapshot is not JSON-ready" >&2
    fi
    if ! jq -e '((.endpoint.health.sumeragi_diagnostics.http_status // "") | tostring) == "200" and .endpoint.health.sumeragi_diagnostics.json_available == true' "$preflight_file" >/dev/null 2>&1; then
      echo "  ${reason_prefix}health issue: sumeragi diagnostics endpoint health snapshot is not JSON-ready" >&2
    fi
  fi

  if jq -e '(.endpoint.direct_validator_health.validators // []) | type == "array" and length > 0' "$preflight_file" >/dev/null 2>&1; then
    while IFS= read -r direct_health_summary; do
      [[ -n "$direct_health_summary" ]] || continue
      echo "  ${reason_prefix}$(soraswap_redact_sensitive_text "$direct_health_summary")" >&2
    done < <(soraswap_direct_validator_health_summary_text_from_json "$(jq -c '.endpoint.direct_validator_health' "$preflight_file" 2>/dev/null)" 2>/dev/null || true)
    while IFS= read -r direct_health_diagnosis; do
      [[ -n "$direct_health_diagnosis" ]] || continue
      echo "  ${reason_prefix}$(soraswap_redact_sensitive_text "$direct_health_diagnosis")" >&2
    done < <(soraswap_direct_validator_health_diagnosis_text_from_json "$(jq -c '.endpoint.direct_validator_health' "$preflight_file" 2>/dev/null)" 2>/dev/null || true)
  fi

  if jq -e '(.endpoint.direct_torii_port_health.validators // []) | type == "array" and length > 0' "$preflight_file" >/dev/null 2>&1; then
    while IFS= read -r port_health_summary; do
      [[ -n "$port_health_summary" ]] || continue
      echo "  ${reason_prefix}$(soraswap_redact_sensitive_text "$port_health_summary")" >&2
    done < <(soraswap_direct_validator_health_summary_text_from_json "$(jq -c '.endpoint.direct_torii_port_health' "$preflight_file" 2>/dev/null)" 2>/dev/null || true)
    while IFS= read -r port_health_diagnosis; do
      [[ -n "$port_health_diagnosis" ]] || continue
      echo "  ${reason_prefix}$(soraswap_redact_sensitive_text "$port_health_diagnosis")" >&2
    done < <(soraswap_direct_validator_health_diagnosis_text_from_json "$(jq -c '.endpoint.direct_torii_port_health' "$preflight_file" 2>/dev/null)" 2>/dev/null || true)
  fi
}

json_equals() {
  local left_json="$1"
  local right_json="$2"
  local left_tmp="" right_tmp=""
  if [[ -z "${left_json//[$'\r\n\t ']}" || -z "${right_json//[$'\r\n\t ']}" ]]; then
    return 1
  fi
  if ! jq -e . >/dev/null 2>&1 <<<"$left_json"; then
    return 1
  fi
  if ! jq -e . >/dev/null 2>&1 <<<"$right_json"; then
    return 1
  fi
  left_tmp="$(mktemp "${TMPDIR:-/tmp}/soraswap-json-left.XXXXXX")" || return 1
  right_tmp="$(mktemp "${TMPDIR:-/tmp}/soraswap-json-right.XXXXXX")" || {
    rm -f "$left_tmp"
    return 1
  }
  printf '%s\n' "$left_json" > "$left_tmp"
  printf '%s\n' "$right_json" > "$right_tmp"
  local json_compare_status=0
  if jq -en --slurpfile left "$left_tmp" --slurpfile right "$right_tmp" \
    '($left | length) == 1 and ($right | length) == 1 and $left[0] == $right[0]' >/dev/null; then
    json_compare_status=0
  else
    json_compare_status=$?
  fi
  rm -f "$left_tmp" "$right_tmp"
  return "$json_compare_status"
}

normalize_json_or_null() {
  local raw_json="${1:-}"

  if [[ -z "${raw_json//[$'\r\n\t ']}" ]]; then
    echo 'null'
    return 0
  fi

  if ! jq -e . >/dev/null 2>&1 <<<"$raw_json"; then
    echo "invalid JSON value: $raw_json" >&2
    return 1
  fi

  printf '%s\n' "$raw_json"
}

compact_json_or_fail() {
  local label="$1"
  local raw_json="${2:-}"
  local normalized

  normalized="$(normalize_json_or_null "$raw_json")" || {
    echo "$label is not valid JSON" >&2
    return 1
  }

  jq -ce . <<<"$normalized"
}

soraswap_iroha_trigger_list_array_json() {
  local config="$1"
  local active="${2:-0}"
  local output
  typeset -a args
  args=(trigger list all)
  if [[ "$active" == "1" ]]; then
    args+=(--active)
  fi
  output="$(iroha_cli_json --config "$config" "${args[@]}")" || return 1
  jq -cse 'select(length == 1) | .[0]
    | select(type == "array" and all(.[]; type == "string" and length > 0))' <<<"$output"
}

soraswap_write_json_file_atomic() {
  local json_value="$1"
  local output_path="$2"
  local tmp_path

  tmp_path="$(mktemp "${output_path}.XXXXXX")" || return 1
  if ! printf '%s\n' "$json_value" > "$tmp_path"; then
    rm -f "$tmp_path"
    return 1
  fi
  if ! jq -e . "$tmp_path" >/dev/null 2>&1; then
    rm -f "$tmp_path"
    echo "refusing to publish invalid JSON artifact: $(soraswap_display_path "$output_path")" >&2
    return 1
  fi
  if ! mv "$tmp_path" "$output_path"; then
    rm -f "$tmp_path"
    return 1
  fi
}

soraswap_write_json_report_pair() {
  local json_value="$1"
  local latest_path="$2"
  local timestamped_path="${3:-}"

  if [[ -n "$timestamped_path" ]]; then
    soraswap_write_json_file_atomic "$json_value" "$timestamped_path" || return 1
  fi
  soraswap_write_json_file_atomic "$json_value" "$latest_path"
}

soraswap_require_positive_integer_setting() {
  local name="$1"
  local value="${2:-}"
  local pattern='^[1-9][0-9]*$'

  if [[ ! "$value" =~ $pattern ]]; then
    echo "$name must be a positive integer; got '$value'" >&2
    return 1
  fi
}

soraswap_require_nonnegative_integer_setting() {
  local name="$1"
  local value="${2:-}"
  local pattern='^[0-9]+$'

  if [[ ! "$value" =~ $pattern ]]; then
    echo "$name must be a nonnegative integer; got '$value'" >&2
    return 1
  fi
}

soraswap_require_nonnegative_integer_at_most_setting() {
  local name="$1"
  local value="${2:-}"
  local max="$3"

  soraswap_require_nonnegative_integer_setting "$name" "$value" || return 1
  if (( value > max )); then
    echo "$name must be at most $max; got '$value'" >&2
    return 1
  fi
}

soraswap_require_integer_setting() {
  local name="$1"
  local value="${2:-}"
  local pattern='^-?[0-9]+$'

  if [[ ! "$value" =~ $pattern ]]; then
    echo "$name must be an integer; got '$value'" >&2
    return 1
  fi
}

soraswap_require_positive_integer_at_most_setting() {
  local name="$1"
  local value="${2:-}"
  local max="$3"

  soraswap_require_positive_integer_setting "$name" "$value" || return 1
  if (( value > max )); then
    echo "$name must be at most $max; got '$value'" >&2
    return 1
  fi
}

soraswap_require_tcp_port_setting() {
  local name="$1"
  local value="${2:-}"

  soraswap_require_positive_integer_at_most_setting "$name" "$value" 65535
}

soraswap_require_binary_integer_setting() {
  local name="$1"
  local value="${2:-}"

  case "$value" in
    0|1)
      return 0
      ;;
    *)
      echo "$name must be 0 or 1; got '$value'" >&2
      return 1
      ;;
  esac
}

soraswap_require_nonnegative_number_setting() {
  local name="$1"
  local value="${2:-}"
  local pattern='^[0-9]+([.][0-9]+)?$'

  if [[ ! "$value" =~ $pattern ]]; then
    echo "$name must be a nonnegative number; got '$value'" >&2
    return 1
  fi
}

soraswap_validate_torii_read_max_time() {
  soraswap_require_nonnegative_number_setting "SORASWAP_TORII_READ_MAX_TIME_SECS" "$SORASWAP_TORII_READ_MAX_TIME_SECS"
}

soraswap_validate_torii_read_retry_settings() {
  soraswap_require_positive_integer_setting "SORASWAP_TORII_READ_RETRY_COUNT" "$SORASWAP_TORII_READ_RETRY_COUNT" || return 1
  soraswap_require_nonnegative_number_setting "SORASWAP_TORII_READ_RETRY_DELAY_SECS" "$SORASWAP_TORII_READ_RETRY_DELAY_SECS"
}

soraswap_validate_public_write_health_settings() {
  soraswap_require_nonnegative_integer_setting "SORASWAP_PUBLIC_WRITE_HEALTH_QUEUE_MAX" "$SORASWAP_PUBLIC_WRITE_HEALTH_QUEUE_MAX" || return 1
  soraswap_require_nonnegative_integer_setting "SORASWAP_PUBLIC_WRITE_HEALTH_AGE_MAX_MS" "$SORASWAP_PUBLIC_WRITE_HEALTH_AGE_MAX_MS" || return 1
  soraswap_require_nonnegative_integer_setting "SORASWAP_PUBLIC_WRITE_HEALTH_RETRY_COUNT" "$SORASWAP_PUBLIC_WRITE_HEALTH_RETRY_COUNT" || return 1
  soraswap_require_nonnegative_number_setting "SORASWAP_PUBLIC_WRITE_HEALTH_RETRY_DELAY_SECS" "$SORASWAP_PUBLIC_WRITE_HEALTH_RETRY_DELAY_SECS" || return 1
  soraswap_require_nonnegative_integer_setting "SORASWAP_PUBLIC_SUBMIT_HEALTH_RETRY_COUNT" "$SORASWAP_PUBLIC_SUBMIT_HEALTH_RETRY_COUNT" || return 1
  soraswap_require_nonnegative_number_setting "SORASWAP_PUBLIC_SUBMIT_HEALTH_RETRY_DELAY_SECS" "$SORASWAP_PUBLIC_SUBMIT_HEALTH_RETRY_DELAY_SECS" || return 1
  soraswap_require_nonnegative_integer_setting "SORASWAP_PUBLIC_TX_WAIT_QUEUED_STALL_MAX_MS" "$SORASWAP_PUBLIC_TX_WAIT_QUEUED_STALL_MAX_MS"
}

soraswap_torii_read_retryable_http_code() {
  case "${1:-}" in
    000|408|425|429|500|502|503|504)
      return 0
      ;;
    *)
      return 1
      ;;
  esac
}

soraswap_validate_contract_alias_resolve_retry_settings() {
  soraswap_require_positive_integer_setting "SORASWAP_CONTRACT_ALIAS_RESOLVE_RETRY_COUNT" "$SORASWAP_CONTRACT_ALIAS_RESOLVE_RETRY_COUNT" || return 1
  soraswap_require_nonnegative_number_setting "SORASWAP_CONTRACT_ALIAS_RESOLVE_RETRY_DELAY_SECS" "$SORASWAP_CONTRACT_ALIAS_RESOLVE_RETRY_DELAY_SECS"
}

soraswap_validate_poll_window() {
  local label="$1"
  local attempts="$2"
  local sleep_seconds="${3:-1}"

  soraswap_require_nonnegative_integer_setting "$label attempts" "$attempts" || return 1
  soraswap_require_nonnegative_number_setting "$label sleep seconds" "$sleep_seconds" || return 1
}

soraswap_require_positive_json_number_setting() {
  local name="$1"
  local value="${2:-}"

  if ! jq -en --argjson value "$value" '$value | type == "number" and . > 0' >/dev/null 2>&1; then
    echo "$name must be a positive JSON number; got '$value'" >&2
    return 1
  fi
}

soraswap_require_nonnegative_json_number_setting() {
  local name="$1"
  local value="${2:-}"

  if ! jq -en --argjson value "$value" '$value | type == "number" and . >= 0' >/dev/null 2>&1; then
    echo "$name must be a nonnegative JSON number; got '$value'" >&2
    return 1
  fi
}

soraswap_require_json_number_setting() {
  local name="$1"
  local value="${2:-}"

  if ! jq -en --argjson value "$value" '$value | type == "number"' >/dev/null 2>&1; then
    echo "$name must be a JSON number; got '$value'" >&2
    return 1
  fi
}

soraswap_local_oracle_keypair_json_for_config() {
  local config="$1"
  local chain torii_base seed_material seed_hex cache_key keypair_json

  if public_env_for_config "$config" >/dev/null 2>&1; then
    return 1
  fi

  chain="$(config_chain_id_from_config "$config")"
  torii_base="$(torii_base_from_config "$config")"
  cache_key="${chain}|${torii_base}"
  if [[ -n "${SORASWAP_LOCAL_ORACLE_KEYPAIR_CACHE[$cache_key]:-}" ]]; then
    printf '%s\n' "${SORASWAP_LOCAL_ORACLE_KEYPAIR_CACHE[$cache_key]}"
    return 0
  fi

  seed_material="soraswap:oracle:v1:${chain}:${torii_base}"
  seed_hex="$(printf '%s' "$seed_material" | json_sha256)" || return 1
  if [[ "${#seed_hex}" != "64" || ! "$seed_hex" =~ '^[0-9a-f]{64}$' ]]; then
    echo "failed to derive the exact 32-byte local oracle key-generation seed" >&2
    return 1
  fi

  keypair_json="$(soraswap_local_keypair_json "$seed_hex")" || return 1
  SORASWAP_LOCAL_ORACLE_KEYPAIR_CACHE[$cache_key]="$keypair_json"
  printf '%s\n' "${SORASWAP_LOCAL_ORACLE_KEYPAIR_CACHE[$cache_key]}"
}

# Only the local oracle uses a deterministic seed. The treasury gets a fresh
# key for each generated network and retains only its completed client config.
soraswap_local_keypair_json() {
  local seed_hex="${1:-}" kagami_bin
  ensure_kagami_bin >/dev/null || return 1
  kagami_bin="${KAGAMI_BIN:-$SORASWAP_IROHA_ROOT/target/debug/kagami}"
  # Kagami requires a fresh child directory and publishes both keys atomically.
  # Keep cleanup within the same process that owns the private custody files.
  /usr/bin/python3 - "$kagami_bin" "$seed_hex" <<'PY'
import json
import os
import re
import stat
import subprocess
import sys
import tempfile

seed = sys.argv[2]
purpose = 'oracle' if seed else 'treasury'
try:
    with tempfile.TemporaryDirectory(prefix=f'soraswap-{purpose}.') as owned_root:
        custody = os.path.join(owned_root, 'keypair')
        args = [sys.argv[1], 'keys', '--algorithm', 'ed25519']
        if seed:
            args.extend(['--seed-hex', seed])
        subprocess.run([*args, '--out-dir', custody], check=True,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        directory = os.open(custody, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            metadata = os.fstat(directory)
            if metadata.st_uid != os.getuid() or stat.S_IMODE(metadata.st_mode) != 0o700:
                raise ValueError('unsafe directory')
            pair = {}
            for field, filename, prefix in [
                ('public_key', 'public.key', 'ed0120'),
                ('private_key', 'private.key', '802620'),
            ]:
                descriptor = os.open(filename, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK,
                                     dir_fd=directory)
                with os.fdopen(descriptor, 'rb') as handle:
                    metadata = os.fstat(handle.fileno())
                    if (not stat.S_ISREG(metadata.st_mode) or metadata.st_uid != os.getuid()
                            or stat.S_IMODE(metadata.st_mode) != 0o600 or metadata.st_nlink != 1
                            or metadata.st_size > 1024):
                        raise ValueError('unsafe key file')
                    value = handle.read(1024).decode('ascii').strip()
                    if not re.fullmatch(prefix + r'[0-9a-fA-F]{64}', value):
                        raise ValueError('invalid key encoding')
                    pair[field] = value
        finally:
            os.close(directory)
    print(json.dumps(pair, separators=(',', ':')))
except (OSError, UnicodeError, ValueError, subprocess.CalledProcessError):
    print(f'local {purpose} custody files are missing, unsafe, or invalid', file=sys.stderr)
    sys.exit(1)
PY
}

soraswap_require_secure_oracle_client_config() {
  local config="$1"
  local public_env="$2"
  local root="${3:-$SORASWAP_ROOT}"
  local metadata config_abs root_abs config_rel

  require_public_client_config_matches_env "$public_env" "$config" || return 1
  metadata="$(soraswap_inspect_client_config "$config" metadata "$root")" || return 1
  if ! jq -e '.mode == 384 and .nlink == 1' >/dev/null <<<"$metadata" \
    || [[ -L "$config" || ! -O "$config" ]]; then
    echo "SORASWAP_ORACLE_CLIENT_CONFIG must be an owner-held mode-0600 regular file with one hard link" >&2
    return 1
  fi

  config_abs="${config:A}"
  root_abs="${root:A}"
  if [[ "$config_abs" != "$root_abs/"* ]] \
    || ! git -C "$root_abs" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    echo "SORASWAP_ORACLE_CLIENT_CONFIG must be an ignored, untracked file inside the SoraSwap worktree" >&2
    return 1
  fi
  config_rel="${config_abs#$root_abs/}"
  if git -C "$root_abs" ls-files --error-unmatch -- "$config_rel" >/dev/null 2>&1; then
    echo "SORASWAP_ORACLE_CLIENT_CONFIG must be untracked: $config_rel" >&2
    return 1
  fi
  if ! git -C "$root_abs" check-ignore -q -- "$config_rel"; then
    echo "SORASWAP_ORACLE_CLIENT_CONFIG must be ignored by git: $config_rel" >&2
    return 1
  fi
}

soraswap_prepare_oracle_client_config() {
  local source_config="$1"
  local public_env explicit_config active_config keypair_json oracle_config
  local source_metadata oracle_metadata source_account oracle_account

  public_env="$(public_env_for_config "$source_config" 2>/dev/null || true)"
  explicit_config="${SORASWAP_ORACLE_CLIENT_CONFIG:-}"
  active_config="${SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG:-}"
  if [[ -n "$active_config" ]]; then
    if [[ -n "$explicit_config" && "${explicit_config:A}" != "${active_config:A}" ]]; then
      echo "active typed-oracle config does not match SORASWAP_ORACLE_CLIENT_CONFIG" >&2
      return 1
    fi
    if [[ -n "$public_env" ]]; then
      if [[ -z "$explicit_config" ]]; then
        echo "SORASWAP_ORACLE_CLIENT_CONFIG is required for typed oracle publication on $public_env" >&2
        return 1
      fi
      soraswap_require_secure_oracle_client_config "$active_config" "$public_env" || return 1
    else
      require_file "$active_config"
    fi
    oracle_config="$active_config"
    if [[ "${SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED:-0}" != "1" ]]; then
      typeset -g SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED=0
    fi
  elif [[ -n "$public_env" ]]; then
    if [[ -z "$explicit_config" ]]; then
      echo "SORASWAP_ORACLE_CLIENT_CONFIG is required for typed oracle publication on $public_env" >&2
      return 1
    fi
    soraswap_require_secure_oracle_client_config "$explicit_config" "$public_env" || return 1
    oracle_config="$explicit_config"
    typeset -g SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED=0
  elif [[ -n "$explicit_config" ]]; then
    require_file "$explicit_config"
    oracle_config="$explicit_config"
    typeset -g SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED=0
  else
    keypair_json="$(soraswap_local_oracle_keypair_json_for_config "$source_config")" || return 1
    oracle_config="$(materialize_cli_compatible_config \
      "$source_config" \
      "$(jq -r '.public_key' <<<"$keypair_json")" \
      "$(jq -r '.private_key' <<<"$keypair_json")")" || return 1
    typeset -g SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED=1
  fi

  if ! source_metadata="$(soraswap_inspect_client_config "$source_config" metadata)" \
    || ! oracle_metadata="$(soraswap_inspect_client_config "$oracle_config" metadata)"; then
    if [[ "$SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED" == "1" ]]; then
      soraswap_secure_unlink_owned_file "$oracle_config" || true
    fi
    unset SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED
    return 1
  fi
  if ! jq -en \
    --argjson source "$source_metadata" \
    --argjson oracle "$oracle_metadata" \
    '$source.chain == $oracle.chain
     and $source.network_id == $oracle.network_id
     and $source.chain_discriminant == $oracle.chain_discriminant
     and $source.torii_origin == $oracle.torii_origin' >/dev/null; then
    if [[ "$SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED" == "1" ]]; then
      soraswap_secure_unlink_owned_file "$oracle_config" || true
    fi
    unset SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED
    echo "SORASWAP_ORACLE_CLIENT_CONFIG must select the same chain, network, discriminant, and Torii origin as the primary client config" >&2
    return 1
  fi

  if ! source_account="$(authority_from_config "$source_config")" \
    || ! oracle_account="$(authority_from_config "$oracle_config")"; then
    if [[ "$SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED" == "1" ]]; then
      soraswap_secure_unlink_owned_file "$oracle_config" || true
    fi
    unset SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED
    return 1
  fi
  if [[ -z "$oracle_account" || "$oracle_account" == "$source_account" ]]; then
    if [[ "$SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED" == "1" ]]; then
      soraswap_secure_unlink_owned_file "$oracle_config" || true
    fi
    unset SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED
    echo "typed oracle signer account must be distinct from the primary deploy/operator account" >&2
    return 1
  fi

  typeset -g SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG="$oracle_config"
  typeset -g SORASWAP_ACTIVE_ORACLE_ACCOUNT="$oracle_account"
}

# Work in exact units of 10^-28. Shell arithmetic can truncate large quantities,
# and the default Decimal precision can round a fractional shortfall up.
soraswap_asset_shortfall() {
  python3 - "$1" "$2" <<'PY'
from decimal import Decimal, DecimalException, Inexact, localcontext
import sys

MAX_MANTISSA = 2**511 - 1

def checked(q):
    # Match Iroha.representable, including exact lower-scale encodings.
    for places in range(29):
        mantissa, remainder = divmod(q, 10**places)
        if not remainder and mantissa <= MAX_MANTISSA:
            return q
    raise ValueError

def units(text):
    value = Decimal(text)
    if not value.is_finite() or value < 0 or value > MAX_MANTISSA:
        raise ValueError
    return checked(int(value.scaleb(28).to_integral_exact())) if value else 0

try:
    with localcontext() as context:
        context.prec = 400
        context.traps[Inexact] = True
        minimum, current = map(units, sys.argv[1:])
        delta = checked(max(0, minimum - current))
        whole, fraction = divmod(delta, 10**28)
        print(f"{whole}.{fraction:028d}".rstrip("0").rstrip("."))
except (DecimalException, ValueError, OverflowError):
    raise SystemExit("asset amounts and their shortfall must be representable nonnegative quantities")
PY
}

transfer_asset_balance_between_accounts() {
  local signer_config="$1"
  local source_account="$2"
  local destination_account="$3"
  local asset_id="$4"
  local quantity
  quantity="$(soraswap_asset_shortfall "$5" 0)" || return 1

  if [[ "$quantity" == 0 ]]; then
    return 0
  fi

  iroha_cli_with_authority_fee "$signer_config" ledger asset transfer \
    --definition "$asset_id" \
    --account "$source_account" \
    --to "$destination_account" \
    --quantity "$quantity" >/dev/null
}

soraswap_ensure_oracle_account_ready() {
  local source_config="$1"
  local public_env fee_asset balance topup source_account

  soraswap_prepare_oracle_client_config "$source_config" || return 1
  ensure_account_registered "$source_config" "$SORASWAP_ACTIVE_ORACLE_ACCOUNT" || return 1
  public_env="$(public_env_for_config "$source_config" 2>/dev/null || true)"
  if [[ -n "$public_env" ]]; then
    ensure_public_signer_ready \
      "$SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG" \
      "$SORASWAP_ACTIVE_ORACLE_ACCOUNT" \
      autofund || return 1
  else
    fee_asset="$(fee_asset_definition_id_for_config "$source_config")" || return 1
    balance="$(asset_value_for_account_id "$source_config" "$fee_asset" "$SORASWAP_ACTIVE_ORACLE_ACCOUNT")" || return 1
    topup="$(soraswap_asset_shortfall 1000 "$balance")" || return 1
    if [[ "$topup" != 0 ]]; then
      source_account="$(authority_from_config "$source_config")" || return 1
      transfer_asset_balance_between_accounts "$source_config" "$source_account" \
        "$SORASWAP_ACTIVE_ORACLE_ACCOUNT" "$fee_asset" "$topup" || return 1
      balance="$(asset_value_for_account_id "$source_config" "$fee_asset" "$SORASWAP_ACTIVE_ORACLE_ACCOUNT")" || return 1
      topup="$(soraswap_asset_shortfall 1000 "$balance")" || return 1
      [[ "$topup" == 0 ]] || { echo "local oracle fee top-up did not reach its target" >&2; return 1; }
    fi
  fi
}

# Use the current manager views both for the initial spending plan and again
# just before registration. Other policies can change the free reserve.
soraswap_cover_read() {
  submit_contract_view "$config" "$cover_policy_manager_contract" "$1" "$SORASWAP_SMOKE_GAS_LIMIT" "${2:-null}" |
    jq -ce 'select(.ok == true) | .result'
}

soraswap_prepare_cover_smoke() {
  local manager automation live terms
  if [[ "$SORASWAP_AUTHORITY" == "$cover_policy_manager_contract_subject" ]]; then
    echo "cover requires a separate reserve account" >&2
    return 1
  fi
  manager="$(soraswap_cover_read manager_config)" || return 1
  automation="$(soraswap_cover_read automation_state)" || return 1
  live="$(soraswap_cover_read live_policy_count)" || return 1
  if ! jq -en --argjson manager "$manager" --argjson automation "$automation" --argjson live "$live" \
    --arg asset "$usdt_id" --arg vault "$cover_policy_manager_contract_subject" --arg oracle "$SORASWAP_ACTIVE_ORACLE_ACCOUNT" \
    --arg required "$cover_required_observations" --arg stale "$cover_oracle_stale_slots" '
      $manager == [$asset,$vault,$oracle,"0",$required,"301","3","10",$stale]
      and $automation == ["1","301","3","10","0","0","0"]
      and ($live | tonumber | . >= 0 and . < 64)' >/dev/null; then
    echo "cover smoke needs the configured manager, active automation and an available policy slot" >&2
    return 1
  fi
  terms="$(soraswap_cover_read product_terms)" || return 1
  cover_reserve_before_result="$(soraswap_cover_read reserve_state)" || return 1
  cover_oracle_lag="$(soraswap_oracle_slot_lag_for_config "$config")" || return 1
  cover_policy_payload="$(jq -cn \
    --arg lower "$cover_lower_bound" --arg upper "$cover_upper_bound" --arg payout "$cover_payout_amount" \
    --arg term "$cover_term_slots" --arg duration "$cover_breach_duration_slots" \
    --arg required "$cover_policy_required_observations" --arg notional "$cover_notional" --arg premium "$cover_premium_paid" \
    '{lower_bound:$lower,upper_bound:$upper,payout_amount:$payout,term_slots:$term,breach_duration_slots:$duration,
      required_observations:$required,covered_notional:$notional,premium_paid:$premium}')" || return 1
  cover_plan="$(python3 "$SORASWAP_ROOT/scripts/smoke_cover.py" plan --policy "$cover_policy_payload" \
    --prices "$cover_arm_price" "$cover_trigger_price" --scale "$usdt_scale" --terms "$terms" \
    --reserve "$cover_reserve_before_result" --window "$cover_oracle_stale_slots" "$cover_oracle_lag" \
      "$cover_claimable_observation_max_attempts")" || return 1
  cover_reserve_topup="$(jq -er '.topup' <<<"$cover_plan")" || return 1
}

soraswap_validate_automation_smoke() {
  [[ "$smoke_scope" != "foundation" ]] || return 0
  if [[ "$automation_executor" != "$SORASWAP_AUTHORITY" ]]; then
    echo "SORASWAP_AUTOMATION_SMOKE_EXECUTOR must match the signer for dispatch and completion" >&2
    return 1
  fi
  python3 "$SORASWAP_ROOT/scripts/smoke_automation.py" --settings \
    "$automation_next_slot" "$automation_resume_slot" "$automation_retry_delay_slots" \
    "$automation_max_retries" "$automation_cron_interval_slots" "$@"
}

soraswap_hook_amounts() {
  python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" hook \
    --amount "$dlmm_hook_amount_in" --minimum "$dlmm_hook_min_out" --output "$dlmm_hook_amount_out" \
    --interval "$dlmm_hook_interval_slots" --scale "$reward_asset_scale" "$@"
}

soraswap_prepare_rwa_smoke() {
  local share_scale plan
  share_scale="$(soraswap_asset_scale_for_definition "$config" "$n3x_id")" || return 1
  plan="$(python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" rwa \
    --initial-nav "$rwa_initial_nav_per_share" --initial-shares "$rwa_initial_total_shares" \
    --nav "$rwa_report_nav_per_share" --shares "$rwa_report_total_shares" \
    --redeemed "$rwa_redeem_shares" --scales "$share_scale" "$usdt_scale")" || return 1
  read -r rwa_expected_payout rwa_expected_outstanding <<<"$plan"
}

# Equal deposits are inside the default target tolerance. A skewed basket
# may also admit a deposit of only its underweight coins.
soraswap_prepare_n3x_smoke() {
  n3x_usdt_in="${SORASWAP_N3X_SMOKE_USDT_IN:-300}"
  n3x_usdc_in="${SORASWAP_N3X_SMOKE_USDC_IN:-300}"
  n3x_kusd_in="${SORASWAP_N3X_SMOKE_KUSD_IN:-300}"
  n3x_target_usdt_bps="${SORASWAP_N3X_TARGET_USDT_BPS:-3334}"
  n3x_target_usdc_bps="${SORASWAP_N3X_TARGET_USDC_BPS:-3333}"
  n3x_target_kusd_bps="${SORASWAP_N3X_TARGET_KUSD_BPS:-3333}"
  n3x_mint_fee_bps="${SORASWAP_N3X_MINT_FEE_BPS:-100}"
  n3x_redeem_fee_bps="${SORASWAP_N3X_REDEEM_FEE_BPS:-100}"
  python3 "$SORASWAP_ROOT/scripts/smoke_n3x.py" inputs \
    "$n3x_usdt_in" "$n3x_usdc_in" "$n3x_kusd_in" \
    "$n3x_target_usdt_bps" "$n3x_target_usdc_bps" "$n3x_target_kusd_bps" \
    "$n3x_mint_fee_bps" "$n3x_redeem_fee_bps"
}

soraswap_n3x_deposit_payload() {
  jq -cn --arg usdt "$n3x_usdt_in" --arg usdc "$n3x_usdc_in" --arg kusd "$n3x_kusd_in" \
    '{usdt_in:$usdt, usdc_in:$usdc, kusd_in:$kusd}'
}

soraswap_validate_operator_smoke() {
  python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" operator \
    --scale "$reward_asset_scale" --minimum "$operator_min_bond" --bond "$operator_bond_amount" \
    --health "$operator_health_bps" --slot "$operator_heartbeat_slot" "$@"
}

soraswap_intent_amounts() {
  python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" intent \
    --amount "$intent_amount_in" --minimum "$intent_min_out" --output "$intent_amount_out" \
    --scales "$reward_asset_scale" "$usdt_scale" --bps "$intent_solver_fee_bps" --nonce "$intent_nonce" \
    --offset "$intent_deadline_offset_slots" --deadline "$intent_deadline_slot" "$@"
}

soraswap_validate_farm_smoke() {
  local stake_scale farm_config
  stake_scale="$(soraswap_asset_scale_for_definition "$config" "$n3x_id")" || return 1
  python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" farm-preflight \
    --stake "$farm_stake_amount" --unstake "$farm_unstake_amount" --fund "$farm_reward_fund_amount" \
    --stake-scale "$stake_scale" --reward-scale "$reward_asset_scale" \
    --claim-slot "$farm_claim_slot" --unstake-slot "$farm_unstake_slot" || return 1
  farm_config="$(submit_contract_view "$config" "$farms_farm_contract" farm_config "$SORASWAP_SMOKE_GAS_LIMIT")" || return 1
  if ! jq -e --arg stake "$n3x_id" --arg reward "$xor_id" --arg treasury "$vault_account" \
    '.ok == true and .result[:3] == [$stake, $reward, $treasury] and (.result[3] | type == "string" and . != "0")' \
    <<<"$farm_config" >/dev/null; then
    echo "farm config must match the stake asset, reward asset and treasury with a positive reward rate" >&2
    return 1
  fi
}

soraswap_prepare_referral_smoke() {
  local shares registry
  shares="$(python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" referral \
    --amount "$referral_accrual_amount" --scale "$reward_asset_scale" --claim-threshold "$referral_claim_threshold" \
    --direct-bps "$referral_direct_share_bps" --parent-bps "$referral_parent_share_bps")" || return 1
  read -r referral_expected_member_share referral_expected_parent_share <<<"$shares"

  # The registry is immutable. Check its actual terms before binding or funding members.
  registry="$(submit_contract_view "$config" "$referral_registry_contract" registry_config "$SORASWAP_SMOKE_GAS_LIMIT")" || return 1
  if ! jq -e --arg asset "$xor_id" --arg treasury "$vault_account" --arg threshold "$referral_claim_threshold" \
      --arg direct "$referral_direct_share_bps" --arg parent "$referral_parent_share_bps" \
      '.ok == true and .result == [$asset, $treasury, $threshold, $direct, $parent]' <<<"$registry" >/dev/null; then
    echo "referral registry config does not match the reward asset, treasury or smoke settings" >&2
    return 1
  fi
}

soraswap_assert_referral_settlement() {
  # Normalized JSON numbers can hide a one-unit error in either claim.
  if ! jq -e --arg threshold "$referral_claim_threshold" \
      --arg direct "$referral_direct_share_bps" --arg parent "$referral_parent_share_bps" \
      --arg child_amount "$referral_expected_member_share" --arg parent_amount "$referral_expected_parent_share" \
      '.ok == true and .result == ["1", $threshold, $direct, $parent, "0", $child_amount, $child_amount, "1",
                                   "1", "0", $parent_amount, $parent_amount, "1"]' <<<"$referral_mirror_view_json" >/dev/null; then
    echo "referral settlement mismatch: expected child $referral_expected_member_share and parent $referral_expected_parent_share" >&2
    return 1
  fi
}

# The full smoke waits for complete vesting, then refunds a second sale.
soraswap_prepare_launchpad_smoke() {
  local sale_scale="$usdt_scale" amounts
  local -a inventory=()
  if [[ "$launchpad_sale_asset_id" != "$usdt_id" ]]; then
    sale_scale="$(soraswap_asset_scale_for_definition "$config" "$launchpad_sale_asset_id")" || return 1
  fi
  if [[ -n "${SORASWAP_LAUNCHPAD_CLAIM_INVENTORY_AMOUNT:-}" ]]; then
    inventory=(--claim-inventory "$SORASWAP_LAUNCHPAD_CLAIM_INVENTORY_AMOUNT")
  fi
  amounts="$(python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" launchpad \
    --sale-scale "$sale_scale" --payment-scale "$reward_asset_scale" \
    --payment "$launchpad_payment_amount" --seed-payment "$launchpad_seed_payment_amount" \
    --seed-sale "$launchpad_seed_sale_amount" --refund-payment "$refund_payment_amount" \
    --refund-soft-cap "$refund_soft_cap" "${inventory[@]}")" || return 1
  read -r launchpad_claim_inventory_amount launchpad_expected_sale launchpad_expected_remaining_inventory \
    launchpad_expected_treasury launchpad_expected_refund_sale <<<"$amounts"
}

soraswap_assert_launchpad_settlement() {
  if ! jq -en --argjson sale "$launchpad_mirror_view_json" \
      --argjson accounting "$launchpad_mirror_accounting_view_json" --argjson refund "$refund_allocation_mirror_view_json" \
      --arg payment "$launchpad_payment_amount" --arg sold "$launchpad_expected_sale" \
      --arg remaining "$launchpad_expected_remaining_inventory" --arg treasury "$launchpad_expected_treasury" \
      --arg seed "$launchpad_seed_payment_amount" --arg refunded "$refund_payment_amount" \
      --arg refund_sale "$launchpad_expected_refund_sale" '
        $sale.ok and $accounting.ok and $refund.ok
        and $sale.result[1:3] == [$payment, $sold]
        and $sale.result[7:10] == [$remaining, $sold, "0"]
        and $accounting.result == [$payment, $treasury, "0", $seed]
        and $refund.result == ["1", $refunded, $refund_sale, "0", "1"]' >/dev/null; then
    echo "launchpad settlement mismatch: expected sold $launchpad_expected_sale, remaining inventory $launchpad_expected_remaining_inventory, treasury $launchpad_expected_treasury, refund $refund_payment_amount on $launchpad_expected_refund_sale units" >&2
    return 1
  fi
}

# init_sale refuses a claim start more than max_sale_duration_slots after the
# current block (SaleTooLong); check it first so a long delay fails with the limit.
soraswap_require_launchpad_sale_window() {
  local config="$1" contract="$2" label="$3" claim_start_slot="$4" current_slot="$5" max_slots duration
  max_slots="$(contract_view_result_json "$(
    submit_contract_view "$config" "$contract" max_sale_duration_slots "$SORASWAP_SMOKE_GAS_LIMIT"
  )" | jq -er 'tonumber')" || {
    echo "$label: unable to read the sale factory's max_sale_duration_slots" >&2
    return 1
  }
  duration="$(soraswap_offset_block_height "$claim_start_slot" "-$current_slot")" || return 1
  if ! soraswap_block_height_gte "$max_slots" "$duration"; then
    echo "$label: claim start $claim_start_slot is $duration slots after block $current_slot, exceeding the maximum of $max_slots" >&2
    return 1
  fi
}

# Validate the deterministic trade sequence before sending it. With pool data,
# also quote the payouts. Every trade runs at a mark equal to the index price,
# where funding accrues at a zero rate.
soraswap_perps_smoke_amounts() {
  python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" perps \
    --trade "$perps_size" "$perps_entry_price_bps" "$perps_exit_mark_price_bps" \
    --margin "$perps_initial_collateral" "$perps_add_collateral" "$perps_remove_collateral" \
    --leverage "$perps_requested_leverage_bps" "$perps_liquidation_requested_leverage_bps" "$perps_max_leverage_bps" \
    --risk "$perps_maintenance_margin_bps" "$perps_liquidation_fee_bps" "$perps_open_interest_cap" "$perps_utilisation_clamp_bps" \
    --funding "$perps_funding_bps" "$perps_funding_mark_price_bps" "$perps_funding_index_price_bps" \
    --liquidation "$perps_liquidation_collateral" "$perps_liquidation_stress_mark_price_bps" \
      "$perps_liquidation_healthy_mark_price_bps" "$perps_liquidation_scan_limit" "$@"
}

soraswap_prepare_perps_smoke() {
  local balance funding amounts reserved general expected_balance liquidation balances final_general
  liquidation="$(submit_contract_view "$config" "$perps_engine_contract" liquidation_state \
    "$SORASWAP_SMOKE_GAS_LIMIT" '{"market_id":"1"}')" || return 1
  perps_liquidation_state_before_result="$(contract_view_result_json "$liquidation")" || return 1
  if ! jq -e '.[0] == 0 and .[2] == 0' <<<"$perps_liquidation_state_before_result" >/dev/null; then
    echo "smoke refuses to change the perps market while live positions or queued liquidations exist" >&2
    return 1
  fi
  perps_collateral_pool_before_view_json="$(submit_contract_view "$config" "$perps_engine_contract" \
    collateral_pool_state "$SORASWAP_SMOKE_GAS_LIMIT")" || return 1
  balance="$(jq -er --arg custody "$perps_engine_contract_subject" '
    select(.ok == true and .result == [$custody, .result[1], "0", .result[1]]) | .result[1]
  ' <<<"$perps_collateral_pool_before_view_json")" || {
    echo "smoke requires a reconciled perps collateral pool with no pre-existing reserved margin" >&2
    return 1
  }
  # An idle market can retain funding for receipts on closed positions.
  perps_funding_balance_before_view_json="$(submit_contract_view "$config" "$perps_engine_contract" funding_balance_state "$SORASWAP_SMOKE_GAS_LIMIT")" || return 1
  funding="$(jq -er 'select(.ok == true and (.result | length) == 2) | .result | @tsv' <<<"$perps_funding_balance_before_view_json")" || return 1
  read -r reserved general <<<"$funding"
  amounts="$(soraswap_perps_smoke_amounts --pool "$balance" "$reserved" "$general")" || return 1
  read -r perps_expected_funding_sync perps_expected_close_payout perps_expected_realized_pnl \
    perps_liquidation_keeper_reward perps_liquidation_owner_residual perps_liquidation_realized_pnl \
    perps_liquidation_payouts expected_balance <<<"$amounts"
  perps_expected_remove_payout="$perps_remove_collateral"
  balances="$(python3 "$SORASWAP_ROOT/scripts/smoke_perps.py" balances "$perps_initial_collateral" \
    "$perps_add_collateral" "$perps_remove_collateral" "$reserved" "$expected_balance")" || return 1
  read -r perps_margin_after_add perps_margin_after_remove final_general <<<"$balances"
  perps_funding_balance_expected="$(jq -cn --args '$ARGS.positional' "$reserved" "$final_general")" || return 1
  perps_collateral_pool_expected_json="$(jq -cn --arg custody "$perps_engine_contract_subject" \
    --argjson balance "$expected_balance" '[$custody, $balance, 0, $balance]')" || return 1
}

# Tightening market terms is delayed. A successful update alone cannot
# establish the leverage, maintenance and funding terms used for these trades.
soraswap_check_perps_market() {
  local market
  market="$(submit_contract_view "$config" "$perps_engine_contract" market_state \
    "$SORASWAP_SMOKE_GAS_LIMIT" '{"market_id":"1"}')" || return 1
  if ! jq -e --arg cap "$perps_open_interest_cap" --arg leverage "$perps_max_leverage_bps" \
    --arg maintenance "$perps_maintenance_margin_bps" --arg fee "$perps_liquidation_fee_bps" \
    --arg funding "$perps_funding_bps" --arg interval "$perps_funding_interval_slots" \
    --arg stale "$perps_oracle_stale_slots" --arg backlog "$perps_backlog_limit" \
    '.ok == true and .result == ["1","1","0",$cap,$leverage,$maintenance,$fee,$funding,$interval,$stale,"0","0",$backlog]' \
    <<<"$market" >/dev/null; then
    echo "perps smoke needs an empty active market with the configured terms already in force" >&2
    return 1
  fi
  perps_market_state_before_result="$(contract_view_result_json "$market")" || return 1
}

# Compare the wire tuple so adjacent counters stay distinct even past the
# precision of the local jq build.
soraswap_perps_engine_settings() {
  jq -cn --arg asset "$usdt_id" --arg custody "$perps_engine_contract_subject" \
    --arg oracle "$SORASWAP_ACTIVE_ORACLE_ACCOUNT" --arg next "$1" \
    '[$asset, $custody, $oracle, "0", "2", $next, "201", "202", "6"]'
}

soraswap_prepare_perps_positions() {
  local engine next positions
  # Other modules can take many blocks to finish. Refresh the market and
  # payout budget just before the first price change.
  soraswap_prepare_perps_smoke || return 1
  soraswap_check_perps_market || return 1
  engine="$(submit_contract_view "$config" "$perps_engine_contract" engine_config "$SORASWAP_SMOKE_GAS_LIMIT")" || return 1
  next="$(jq -er 'select(.ok == true) | .result[5] | select(type == "string")' <<<"$engine")" || return 1
  positions="$(python3 "$SORASWAP_ROOT/scripts/smoke_perps.py" positions "$next")" || return 1
  if ! jq -e --argjson expected "$(soraswap_perps_engine_settings "$next")" '.result == $expected' <<<"$engine" >/dev/null; then
    echo "perps smoke requires the configured engine, custody and oracle before opening positions" >&2
    return 1
  fi
  read -r perps_position_id perps_liquidation_position_id perps_next_position_id <<<"$positions"
}

soraswap_expect_perps_next_id() {
  local expected
  expected="$(soraswap_perps_engine_settings "$1")" || return 1
  submit_contract_view_expect "$config" "$perps_engine_contract" engine_config "$SORASWAP_SMOKE_GAS_LIMIT" null \
    ".ok and .wire_result == $expected" "perps engine next position $1"
}

soraswap_confirm_perps_open() {
  soraswap_expect_perps_next_id "$3" >/dev/null || return 1
  soraswap_expect_perps_margin "$1" "$2" "opened" >/dev/null
}

soraswap_expect_perps_margin() {
  local id="$1" margin="$2" payload expected
  payload="$(jq -cn --arg id "$id" '{position_id:$id}')" || return 1
  expected="$(jq -cn --arg size "$perps_size" --arg price "$perps_entry_price_bps" --arg margin "$margin" \
    '["1","1","1",$size,$margin,"0","0",$price,$price,$price,"0"]')" || return 1
  submit_contract_view_expect "$config" "$perps_engine_contract" position_state "$SORASWAP_SMOKE_GAS_LIMIT" "$payload" \
    ".ok and .wire_result == $expected" "perps $3 position $id"
}

# Each checked position_state has the same mark and index, but its entry
# price remains the mark recorded at open_position, even after liquidation.
soraswap_perps_expected_position_state() {
  jq -cn --argjson state "$1" --argjson entry "$2" --argjson mark "$3" \
    --argjson size "$4" --argjson margin "$5" --argjson realized_pnl "$6" \
    '[1, $state, 1, $size, $margin, 0, $realized_pnl, $entry, $mark, $mark, 0]'
}

# A series can still charge the bump after utilisation drops below activation.
soraswap_options_active_bump() {
  local series="$1" response
  response="$(submit_contract_view "$config" "$options_factory_contract" series_guard "$SORASWAP_SMOKE_GAS_LIMIT" "$(
    jq -cn --arg id "$series" '{series_id: $id}'
  )")" || return 1
  jq -er --arg activate "$options_factory_bump_activate_bps" --arg deactivate "$options_factory_bump_deactivate_bps" \
    --arg pause "$options_factory_pause_threshold_bps" --arg bump "$options_factory_bump_percent_bps" '
      select(.ok == true) | .result
      | select(length == 5 and .[:4] == [$activate, $deactivate, $pause, $bump])
      | if .[4] == "1" then $bump elif .[4] == "0" then "0" else empty end
    ' <<<"$response" || {
      echo "options series $series utilisation guard does not match smoke settings" >&2
      return 1
    }
}

# Both smoke runners fund and exercise the same pair of USDT-settled positions.
soraswap_quote_smoke_options() {
  local amounts shout_bump=0 outperformance_bump=0
  if [[ "$smoke_scope" != "foundation" ]]; then
    shout_bump="$(soraswap_options_active_bump 1)" || return 1
    outperformance_bump="$(soraswap_options_active_bump 2)" || return 1
  fi
  amounts="$(python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" options \
    --scale "$usdt_scale" --multiplier-bps "$options_collateral_multiplier_bps" \
    --premium-bps "$options_shout_base_premium_bps" "$options_outperformance_base_premium_bps" \
    --bump-bps "$shout_bump" "$outperformance_bump" \
    --shout "$options_shout_notional" "$options_shout_strike_bps" \
      "$options_shout_record_mark_bps" "$options_shout_exercise_mark_bps" \
    --outperformance "$options_outperformance_notional" \
      "$options_outperformance_final_mark_bps" "$options_outperformance_final_quote_mark_bps")" || return 1
  read -r options_shout_collateral_locked options_outperformance_collateral_locked \
    options_shout_settled_payout options_outperformance_settled_payout \
    options_shout_premium_paid options_outperformance_premium_paid <<<"$amounts"
}

soraswap_options_expected_treasury() {
  local baseline="$1" expected
  shift
  expected="$(python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" options-treasury \
    --baseline "$baseline" "$@" \
    --shout "$options_shout_premium_paid" "$options_shout_collateral_locked" "$options_shout_settled_payout" \
    --outperformance "$options_outperformance_premium_paid" "$options_outperformance_collateral_locked" "$options_outperformance_settled_payout")" || return 1
  jq -Rc 'split(" ")' <<<"$expected"
}

# Fractional normalized results can be rounded to double precision. Check
# the canonical wire quantities and use those same literals in the report.
soraswap_assert_options_result() {
  local label="$1" response="$2" expected="$3"
  if ! jq -e --argjson expected "$expected" \
      '.ok == true and .result == $expected and (.normalized_result | type == "array"
        and length == ($expected | length) and all(.[]; type == "number"))' \
      <<<"$response" >/dev/null; then
    echo "options factory $label mismatch" >&2
    jq -cn --argjson expected "$expected" --argjson response "$response" \
      '{expected: $expected, actual: $response.result}' >&2
    return 1
  fi
}

soraswap_numeric_tuple_json() {
  jq -c 'if .ok != true then error("failed numeric tuple view")
         elif .result == null then null else .result | map(tonumber) end' <<<"$1"
}

soraswap_numeric_scalar_json() {
  jq -c 'if .ok != true then error("failed numeric scalar view")
         elif .result == null then null else .result | tonumber end' <<<"$1"
}

# Use only on numeric view schemas. Keep application failures intact for
# read-only diagnostics and reuse exact literals for decoded report fields.
soraswap_exact_numeric_view() {
  jq -c 'if .ok == true and has("normalized_result") then
           .normalized_result = (.result | if type == "array" then map(tonumber) else tonumber end)
         else . end' <<<"$1"
}

# Both runners check both rounds without writing, then recheck immediately
# before funding. Only an idle round without a foreign writer can be renewed.
soraswap_prepare_smoke_series() {
  local series="$1" mode="$2" product tenor fixed strike premium maximum notional writes
  local lookup terms state collateral expiry height deadline free phase payload expected renewal="" bump
  case "$series" in
    1)
      product=shout
      tenor="$options_shout_tenor_slots" fixed="${SORASWAP_OPTIONS_SHOUT_EXPIRY_SLOT:-}"
      strike="$options_shout_strike_bps" premium="$options_shout_base_premium_bps"
      maximum="$options_shout_max_notional" notional="$options_shout_notional"
      writes=5  # fund, buy, two marks, exercise
      ;;
    2)
      product=outperformance
      tenor="$options_outperformance_tenor_slots" fixed="${SORASWAP_OPTIONS_OUTPERFORMANCE_EXPIRY_SLOT:-}"
      strike="$options_outperformance_strike_bps" premium="$options_outperformance_base_premium_bps"
      maximum="$options_outperformance_max_notional" notional="$options_outperformance_notional"
      writes=2  # fund and buy before expiry
      ;;
    *) return 1 ;;
  esac
  [[ "$mode" == check || "$mode" == prepare ]] || return 1
  lookup="$(jq -cn --arg series "$series" '{series_id:$series}')" || return 1
  terms="$(submit_contract_view "$config" "$options_factory_contract" series_terms "$SORASWAP_SMOKE_GAS_LIMIT" "$lookup")" || return 1
  expiry="$(jq -er --arg strike "$strike" --arg fixed "$fixed" '
    select(.ok and .result[1] == $strike and ($fixed == "" or .result[0] == $fixed)) | .result[0]
  ' <<<"$terms")" || {
    echo "option series $series strike or fixed expiry differs from the smoke configuration" >&2
    return 1
  }
  state="$(submit_contract_view "$config" "$options_factory_contract" series_state "$SORASWAP_SMOKE_GAS_LIMIT" "$lookup")" || return 1
  expected="$(jq -cn --args '$ARGS.positional' 1 "$series" "$maximum" "$premium" "$options_collateral_multiplier_bps" \
    0 0 "$options_factory_pause_threshold_bps" "$options_factory_bump_percent_bps")" || return 1
  if ! jq -e --argjson expected "$expected" '.ok and .result[:9] == $expected' <<<"$state" >/dev/null; then
    echo "option series $series must match the smoke terms and have no open positions" >&2
    return 1
  fi
  bump="$(soraswap_options_active_bump "$series")" || return 1
  # With no open notional the bump must have cleared. Compare cross products
  # to respect the factory's upward rounding of utilisation.
  if [[ "$bump" != 0 ]] || ! python3 -c '
import sys
size, maximum, pause = map(int, sys.argv[1:])
sys.exit(0 if 0 < size <= maximum and size * 10000 <= maximum * pause else 1)
' "$notional" "$maximum" "$options_factory_pause_threshold_bps"; then
    echo "option series $series cannot admit the smoke notional under its utilisation guard" >&2
    return 1
  fi
  collateral="$(submit_contract_view "$config" "$options_factory_contract" series_collateral "$SORASWAP_SMOKE_GAS_LIMIT" "$lookup")" || return 1
  free="$(jq -er --arg owner "$SORASWAP_AUTHORITY" --arg factory "$options_factory_contract_subject" '
    select(.ok) | .result
    | select(.[1:4] == ["0",$factory,"0"] or .[1:3] == ["1",$owner]) | .[3]
  ' <<<"$collateral")" || {
    echo "option series $series has another writer, refusing to fund or refund it" >&2
    return 1
  }
  phase="$(jq -er '.result[0]' <<<"$collateral")" || return 1
  height="$(soraswap_current_block_height "$config")" || return 1
  soraswap_block_height_gte "$height" 1 && soraswap_block_height_gte 18446744073709551615 "$expiry" || return 1
  deadline="$(soraswap_offset_block_height "$height" "$writes" 1)" || return 1
  if [[ "$phase" != 1 ]] || ! soraswap_block_height_gte "$expiry" "$deadline"; then
    if [[ -n "$fixed" ]] || ! soraswap_block_height_gte "$tenor" "$(( writes + 2 ))"; then
      echo "option series $series cannot finish before its fixed expiry or within its renewal tenor" >&2
      return 1
    fi
    expiry="$(soraswap_offset_block_height "$height" "$tenor")" || return 1
    [[ "$mode" == prepare ]] || return 0
    payload="$(jq -cn --argjson terms "$expected" --arg expiry "$expiry" --arg strike "$strike" '
      {series_id:$terms[1], option_kind:$terms[1], max_notional:$terms[2], premium_bps:$terms[3],
       collateral_multiplier_bps:$terms[4], expiry_slot:$expiry, strike_bps:$strike}')" || return 1
    renewal="$(call_contract_and_wait "$config" "$options_factory_contract" sync_series "$payload")" || return 1
    submit_contract_view_expect "$config" "$options_factory_contract" series_terms "$SORASWAP_SMOKE_GAS_LIMIT" \
      "$lookup" ".ok and .wire_result == [\"$expiry\",\"$strike\"]" "renewed option series $series" >/dev/null || return 1
    expected="$(jq -cn --args '$ARGS.positional' 1 0 "$options_factory_contract_subject" 0 0)" || return 1
    submit_contract_view_expect "$config" "$options_factory_contract" series_collateral "$SORASWAP_SMOKE_GAS_LIMIT" \
      "$lookup" ".ok and .wire_result == $expected" "refunded writer for option series $series" >/dev/null || return 1
    height="$(soraswap_current_block_height "$config")" || return 1
    soraswap_block_height_gte "$height" 1 || return 1
    deadline="$(soraswap_offset_block_height "$height" "$writes" 1)" || return 1
    if ! soraswap_block_height_gte "$expiry" "$deadline"; then
      echo "option series $series has too little time left after renewal" >&2
      return 1
    fi
  fi
  [[ "$mode" == prepare ]] || return 0
  typeset -g "options_${product}_expiry_slot=$expiry" "options_${product}_renew_tx_hash=$renewal"
  typeset -g "options_${product}_free_before_renewal=$free"
  [[ -z "$renewal" ]] || free=0
  typeset -g "options_${product}_free_after_renewal=$free"
}

soraswap_call_contract_as_oracle_and_wait() {
  local source_config="$1"
  local contract_id="$2"
  local entrypoint="$3"
  local payload_json="${4:-null}"
  local gas_limit="${5:-$SORASWAP_SMOKE_GAS_LIMIT}"

  soraswap_prepare_oracle_client_config "$source_config" || return 1
  local permission
  case "$entrypoint" in
    publish_market_oracle) permission=Oracle ;;
    publish_shout_mark|settle_outperformance_series|settle_shout_series|record_observation) permission=Entry ;;
    *) echo "unrecognized oracle entrypoint: $entrypoint" >&2; return 1 ;;
  esac
  ensure_contract_permission "$source_config" "$SORASWAP_ACTIVE_ORACLE_ACCOUNT" "$contract_id" "$permission" || return 1
  call_contract_and_wait \
    "$SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG" \
    "$contract_id" \
    "$entrypoint" \
    "$payload_json" \
    "$gas_limit"
}

soraswap_cleanup_oracle_client_config() {
  local cleanup_status=0

  if [[ "${SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED:-0}" == "1" \
    && -n "${SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG:-}" ]]; then
    soraswap_secure_unlink_owned_file "$SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG" || cleanup_status=1
  fi
  unset SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG
  unset SORASWAP_ACTIVE_ORACLE_CLIENT_CONFIG_OWNED
  unset SORASWAP_ACTIVE_ORACLE_ACCOUNT
  return "$cleanup_status"
}

# A committed height is an unsigned 64-bit value. Shell arithmetic can
# truncate two adjacent heights to the same value before comparing them.
soraswap_block_height_gte() {
  local LC_ALL=C left="$1" right="$2"
  [[ "$left" == <-> && "$right" == <-> ]] || return 1
  left="${left#"${left%%[!0]*}"}"
  right="${right#"${right%%[!0]*}"}"
  (( ${#left} > ${#right} )) || {
    (( ${#left} == ${#right} )) && [[ "$left" == "$right" || "$left" > "$right" ]]
  }
}

soraswap_offset_block_height() {
  local height="$1"
  shift
  python3 "${SORASWAP_COMMON_SOURCE_FILE:h}/block_height.py" "$height" --offset "$@"
}

soraswap_current_block_height() {
  local config="$1"
  local torii_base blocks status_json operator_json best_height attempt sample_attempts

  soraswap_validate_torii_read_max_time || return 1
  sample_attempts="${SORASWAP_BLOCK_HEIGHT_SAMPLE_ATTEMPTS:-}"
  torii_base="$(torii_base_from_config "$config")"
  if [[ -z "$sample_attempts" ]]; then
    case "$torii_base" in
      http://127.0.0.1*|http://localhost*|https://127.0.0.1*|https://localhost*)
        sample_attempts=1
        ;;
      *)
        sample_attempts=3
        ;;
    esac
  fi
  soraswap_require_positive_integer_setting "SORASWAP_BLOCK_HEIGHT_SAMPLE_ATTEMPTS" "$sample_attempts" || return 1

  best_height=0
  for (( attempt = 1; attempt <= sample_attempts; attempt++ )); do
    blocks="$(soraswap_curl_for_config "$config" -fsS --max-time "$SORASWAP_TORII_READ_MAX_TIME_SECS" "$torii_base/status/blocks" 2>/dev/null)" || blocks=""
    status_json="$(soraswap_curl_for_config "$config" -fsS --max-time "$SORASWAP_TORII_READ_MAX_TIME_SECS" "$torii_base/status" 2>/dev/null)" || status_json=""
    operator_json=""
    if [[ -n "${SORASWAP_OPERATOR_PRIVATE_KEY_FILE:-}" ]]; then
      operator_json="$(soraswap_operator_cli_json "$config" ops sumeragi status 2>/dev/null)" || operator_json=""
    fi
    # Keep the responses separate so a malformed sample cannot consume another.
    best_height="$(python3 "${SORASWAP_COMMON_SOURCE_FILE:h}/block_height.py" "$best_height" \
      <<<"$blocks" 3<<<"$status_json" 4<<<"$operator_json")" || return 1
  done

  echo "$best_height"
}

soraswap_submit_block_height_tick() {
  local config="$1"
  local label="${2:-block-height-wait}"
  local safe_label

  safe_label="$(printf '%s' "$label" | tr -c 'A-Za-z0-9_.:-' '-' | cut -c1-48)"
  if [[ -z "$safe_label" ]]; then
    safe_label="block-height-wait"
  fi

  iroha_cli_with_authority_fee "$config" tx ping \
    --msg "soraswap-${safe_label}-tick" \
    --no-wait >/dev/null 2>&1
}

soraswap_wait_for_block_height_at_least() {
  local config="$1"
  local target_height="$2"
  local label="${3:-block height}"
  local attempts="${4:-${SORASWAP_BLOCK_WAIT_ATTEMPTS:-120}}"
  local tick_blocks="${5:-${SORASWAP_BLOCK_WAIT_TICK:-0}}"
  local queued_stall_max_ms="${6:-${SORASWAP_BLOCK_WAIT_QUEUED_STALL_MAX_MS:-0}}"
  local height last_tick_height health_snapshot health_summary iteration

  if ! soraswap_block_height_gte 18446744073709551615 "$target_height"; then
    echo "invalid target block height for $label: $target_height" >&2
    return 1
  fi
  soraswap_require_positive_integer_setting "block wait attempts for $label" "$attempts" || return 1
  soraswap_require_nonnegative_integer_setting "queued-write stall threshold for $label" "$queued_stall_max_ms" || return 1
  case "$tick_blocks" in
    0|1|true|false|yes|no|on|off)
      ;;
    *)
      echo "block wait tick flag for $label must be 0, 1, true, false, yes, no, on, or off; got '$tick_blocks'" >&2
      return 1
      ;;
  esac

  last_tick_height=""
  iteration=0
  while (( attempts > 0 )); do
    iteration=$(( iteration + 1 ))
    height="$(soraswap_current_block_height "$config")"
    if soraswap_block_height_gte "$height" "$target_height"; then
      return 0
    fi
    if [[ "$tick_blocks" == "1" || "$tick_blocks" == "true" || "$tick_blocks" == "yes" || "$tick_blocks" == "on" ]]; then
      if [[ -z "$height" || "$height" == "null" || "$height" != <-> || "$height" != "$last_tick_height" ]]; then
        soraswap_submit_block_height_tick "$config" "$label" || true
        last_tick_height="$height"
      fi
    fi
    if (( queued_stall_max_ms > 0 && iteration % 15 == 0 )); then
      health_snapshot="$(soraswap_public_chain_health_snapshot_json "$config" 2>/dev/null || true)"
      if [[ -n "$health_snapshot" && "$health_snapshot" != "null" ]] \
        && soraswap_public_chain_queued_stall_detected "$health_snapshot" "$queued_stall_max_ms"; then
        health_summary="$(soraswap_public_chain_health_summary_text_from_json "$health_snapshot" 2>/dev/null || true)"
        if [[ -n "$health_summary" ]]; then
          echo "queued-write finality stall while waiting for $label block height >= $target_height: $health_summary" >&2
        else
          echo "queued-write finality stall while waiting for $label block height >= $target_height" >&2
        fi
        return 75
      fi
    fi
    attempts=$(( attempts - 1 ))
    sleep 1
  done

  echo "timed out waiting for $label block height >= $target_height; last height=${height:-unknown}" >&2
  health_snapshot="$(soraswap_public_chain_health_snapshot_json "$config" 2>/dev/null || true)"
  if [[ -n "$health_snapshot" && "$health_snapshot" != "null" ]]; then
    health_summary="$(soraswap_public_chain_health_summary_text_from_json "$health_snapshot" 2>/dev/null || true)"
    if [[ -n "$health_summary" ]]; then
      echo "chain health while waiting for $label: $health_summary" >&2
    fi
  fi
  return 1
}

soraswap_oracle_slot_lag_for_config() {
  local config="$1"
  local lag="${SORASWAP_ORACLE_SLOT_LAG:-}"

  if [[ -z "$lag" ]]; then
    if public_env_for_config "$config" >/dev/null 2>&1; then
      lag=2
    else
      lag=0
    fi
  fi
  soraswap_require_nonnegative_integer_setting "SORASWAP_ORACLE_SLOT_LAG" "$lag" || return 1
  printf '%s\n' "$lag"
}

soraswap_observe_oracle_slot() {
  local slot="${1:-}"

  typeset -g SORASWAP_LAST_ORACLE_SLOT="${SORASWAP_LAST_ORACLE_SLOT:-0}"
  if ! soraswap_block_height_gte 18446744073709551615 "$slot"; then
    echo "invalid observed oracle slot: $slot" >&2
    return 1
  fi
  if ! soraswap_block_height_gte "$SORASWAP_LAST_ORACLE_SLOT" "$slot"; then
    SORASWAP_LAST_ORACLE_SLOT="$slot"
  fi
}

# Call directly with a result variable so the last slot survives the next read.
soraswap_next_oracle_slot() {
  local config="$1"
  local result_variable="$2"
  local height attempts lag candidate

  typeset -g SORASWAP_LAST_ORACLE_SLOT="${SORASWAP_LAST_ORACLE_SLOT:-0}"
  soraswap_block_height_gte 18446744073709551615 "$SORASWAP_LAST_ORACLE_SLOT" || return 1
  lag="$(soraswap_oracle_slot_lag_for_config "$config")" || return 1
  attempts=0
  while true; do
    height="$(soraswap_current_block_height "$config")" || return 1
    if soraswap_block_height_gte "$height" 1; then
      candidate="$(soraswap_offset_block_height "$height" "-$lag")" || return 1
      if ! soraswap_block_height_gte "$SORASWAP_LAST_ORACLE_SLOT" "$candidate"; then
        printf -v "$result_variable" '%s' "$candidate" || return 1
        SORASWAP_LAST_ORACLE_SLOT="$candidate"
        return 0
      fi
    fi
    if (( attempts >= 12 )); then
      echo "oracle block height did not advance past $SORASWAP_LAST_ORACLE_SLOT with lag $lag" >&2
      return 1
    fi
    sleep 1
    attempts=$(( attempts + 1 ))
  done
}

strict_chain_fingerprint_json_or_null() {
  local raw="${1:-}"
  local normalized

  normalized="$(normalize_json_or_null "$raw")" || return 1
  if [[ "$normalized" == "null" ]]; then
    echo 'null'
    return 0
  fi

  if ! jq -e '
    ((.torii_url // "") | type == "string" and length > 0)
      and ((.chain // "") | type == "string" and length > 0)
      and ((.block_1_hash // "") | type == "string" and length > 0)
  ' <<<"$normalized" >/dev/null; then
    echo "chain fingerprint JSON must include non-empty torii_url, chain, and block_1_hash" >&2
    return 1
  fi

  jq -c '{torii_url, chain, block_1_hash}' <<<"$normalized"
}

chain_fingerprint_json_or_null() {
  strict_chain_fingerprint_json_or_null "${SORASWAP_CHAIN_FINGERPRINT_JSON:-}"
}

deployment_evidence_requires_chain_fingerprint() {
  local env="$1"

  case "$env" in
    local|testnet|production)
      return 0
      ;;
    *)
      return 1
      ;;
  esac
}

chain_fingerprint_json_is_complete() {
  local fingerprint_json="$1"

  jq -e '
    type == "object"
    and ((.torii_url // "") | type == "string" and length > 0)
    and ((.chain // "") | type == "string" and length > 0)
    and ((.block_1_hash // "") | type == "string" and length > 0)
  ' <<<"$fingerprint_json" >/dev/null 2>&1
}

require_deployment_evidence_chain_fingerprint() {
  local env="$1"
  local fingerprint_json="$2"
  local context="$3"

  if ! deployment_evidence_requires_chain_fingerprint "$env"; then
    return 0
  fi
  if chain_fingerprint_json_is_complete "$fingerprint_json"; then
    return 0
  fi

  echo "${context} for ${env} requires a complete chain fingerprint; call prepare_env_chain_state before writing deployment evidence" >&2
  return 1
}

numeric_gt_zero() {
  local value="${1:-0}"
  /usr/bin/python3 - "$value" <<'PY'
from decimal import Decimal, InvalidOperation
import sys

raw = sys.argv[1].strip() or "0"
try:
    value = Decimal(raw)
except InvalidOperation:
    value = Decimal("0")
sys.exit(0 if value > 0 else 1)
PY
}

numeric_gte() {
  local value="${1:-}"
  local minimum="${2:-}"
  /usr/bin/python3 - "$value" "$minimum" <<'PY'
from decimal import Decimal, InvalidOperation
import sys

try:
    value = Decimal(sys.argv[1].strip())
    minimum = Decimal(sys.argv[2].strip())
except (InvalidOperation, IndexError):
    raise SystemExit(1)
raise SystemExit(0 if value >= minimum else 1)
PY
}

numeric_equal() {
  /usr/bin/python3 - "$1" "$2" <<'PY'
from decimal import Decimal, InvalidOperation
import sys

try:
    left, right = map(Decimal, sys.argv[1:])
except InvalidOperation:
    raise SystemExit(1)
raise SystemExit(0 if left.is_finite() and left == right else 1)
PY
}

soraswap_production_min_fee_balance() {
  local minimum="${SORASWAP_PRODUCTION_MIN_FEE_BALANCE:-}"

  if [[ -z "$minimum" ]]; then
    echo "production requires an independently approved SORASWAP_PRODUCTION_MIN_FEE_BALANCE" >&2
    return 1
  fi
  soraswap_require_nonnegative_number_setting "SORASWAP_PRODUCTION_MIN_FEE_BALANCE" "$minimum" || return 1
  if ! numeric_gt_zero "$minimum"; then
    echo "SORASWAP_PRODUCTION_MIN_FEE_BALANCE must be greater than zero" >&2
    return 1
  fi
  printf '%s\n' "$minimum"
}

fee_asset_definition_id_for_config() {
  local config="$1"
  local public_env override=""

  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  case "$public_env" in
    testnet)
      override="$SORASWAP_TESTNET_FEE_ASSET_DEFINITION_ID"
      ;;
    production)
      override="$SORASWAP_PRODUCTION_FEE_ASSET_DEFINITION_ID"
      if [[ -z "$override" ]]; then
        echo "production requires SORASWAP_PRODUCTION_FEE_ASSET_DEFINITION_ID" >&2
        return 1
      fi
      ;;
  esac

  if [[ -n "$override" ]]; then
    printf '%s\n' "$override"
    return 0
  fi

  if [[ -n "$SORASWAP_LOCAL_FEE_ASSET_DEFINITION_ID" ]]; then
    printf '%s\n' "$SORASWAP_LOCAL_FEE_ASSET_DEFINITION_ID"
    return 0
  fi

  asset_definition_id_for_alias "$config" "$SORASWAP_FEE_ASSET_ALIAS"
}

fee_asset_label_for_config() {
  local config="$1"
  local public_env override=""

  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  case "$public_env" in
    testnet)
      override="$SORASWAP_TESTNET_FEE_ASSET_LABEL"
      ;;
    production)
      override="$SORASWAP_PRODUCTION_FEE_ASSET_LABEL"
      if [[ -z "$override" ]]; then
        override="$SORASWAP_PRODUCTION_FEE_ASSET_DEFINITION_ID"
      fi
      if [[ -z "$override" ]]; then
        echo "production requires SORASWAP_PRODUCTION_FEE_ASSET_DEFINITION_ID" >&2
        return 1
      fi
      ;;
  esac

  if [[ -n "$override" ]]; then
    printf '%s\n' "$override"
    return 0
  fi

  if [[ -z "$public_env" && -n "$SORASWAP_LOCAL_FEE_ASSET_LABEL" ]]; then
    printf '%s\n' "$SORASWAP_LOCAL_FEE_ASSET_LABEL"
    return 0
  fi

  printf '%s\n' "$SORASWAP_FEE_ASSET_ALIAS"
}

path_is_newer_than() {
  local target="$1"
  shift
  local candidate

  if [[ ! -e "$target" ]]; then
    return 0
  fi

  for candidate in "$@"; do
    if [[ ! -e "$candidate" ]]; then
      continue
    fi
    if [[ -d "$candidate" ]]; then
      if find "$candidate" -type f -newer "$target" -print -quit | grep -q .; then
        return 0
      fi
      continue
    fi
    if [[ "$candidate" -nt "$target" ]]; then
      return 0
    fi
  done

  return 1
}

# The account wire format is shared by the compiler, client and node. A
# change in a dependency can precede a Cargo.lock or version change.
soraswap_iroha_sources_newer_than() {
  local bin="$1" crate
  shift
  # Cargo refreshes dep-info after a successful build even when only tests
  # changed and the executable did not need to be relinked.
  if [[ -x "$bin" && -f "$bin.d" && "$bin.d" -nt "$bin" ]]; then
    bin="$bin.d"
  fi
  local -a sources=("$SORASWAP_IROHA_ROOT/Cargo.toml" "$SORASWAP_IROHA_ROOT/Cargo.lock")
  for crate in iroha_data_model iroha_crypto iroha_model_base norito "$@"; do
    sources+=("$SORASWAP_IROHA_ROOT/crates/$crate")
  done
  path_is_newer_than "$bin" "${sources[@]}"
}

soraswap_cli_sources_newer_than() {
  soraswap_iroha_sources_newer_than "$1" iroha_cli iroha iroha_torii_shared iroha_sccp \
    iroha_core iroha_config iroha_deploy iroha_genesis ivm ivm_abi kotodama_lang
}

soraswap_kagami_sources_newer_than() {
  soraswap_iroha_sources_newer_than "$1" iroha_kagami iroha_swarm iroha_test_samples iroha \
    iroha_contract_deploy iroha_core iroha_config iroha_deploy iroha_genesis ivm ivm_abi
}

soraswap_localnet_tools_current() {
  local node="$1" cli="$2" kagami="$3"
  [[ -f "$node" && -x "$node" && -f "$cli" && -x "$cli" && -f "$kagami" && -x "$kagami" ]] || return 1
  ! soraswap_iroha_sources_newer_than "$node" irohad iroha_core iroha_config iroha_genesis \
    iroha_sccp iroha_torii_shared ivm ivm_abi iroha_torii || return 1
  ! soraswap_cli_sources_newer_than "$cli" || return 1
  ! soraswap_kagami_sources_newer_than "$kagami"
}

ensure_iroha_cli_bin() {
  local debug_bin="$SORASWAP_IROHA_ROOT/target/debug/iroha"
  local release_bin="$SORASWAP_IROHA_ROOT/target/release/iroha"
  local bin="$debug_bin"
  local fallback_bin=""
  local rebuild=0
  local rebuild_reason=""

  soraswap_require_binary_integer_setting "SORASWAP_SKIP_IROHA_CLI_BUILD" "${SORASWAP_SKIP_IROHA_CLI_BUILD:-0}" || return 1

  if [[ -n "${SORASWAP_IROHA_CLI_BIN:-}" ]]; then
    if [[ ! -f "$SORASWAP_IROHA_CLI_BIN" || ! -x "$SORASWAP_IROHA_CLI_BIN" ]]; then
      echo "explicit SORASWAP_IROHA_CLI_BIN is missing or not executable: $(soraswap_display_path "$SORASWAP_IROHA_CLI_BIN")" >&2
      return 1
    fi
    SORASWAP_ACTIVE_IROHA_CLI_BIN="$SORASWAP_IROHA_CLI_BIN"
    return 0
  fi
  if [[ -x "$debug_bin" && -x "$release_bin" ]]; then
    if [[ "$debug_bin" -nt "$release_bin" ]]; then
      fallback_bin="$debug_bin"
    else
      fallback_bin="$release_bin"
    fi
  elif [[ -x "$debug_bin" ]]; then
    fallback_bin="$debug_bin"
  elif [[ -x "$release_bin" ]]; then
    fallback_bin="$release_bin"
  fi
  if [[ "${SORASWAP_SKIP_IROHA_CLI_BUILD:-0}" == "1" ]]; then
    if [[ -n "$fallback_bin" ]]; then
      SORASWAP_ACTIVE_IROHA_CLI_BIN="$fallback_bin"
      echo "cli tool: reusing existing iroha binary $(soraswap_display_path "$fallback_bin")" >&2
      return 0
    fi
    echo "missing iroha binary at $(soraswap_display_path "$debug_bin") or $(soraswap_display_path "$release_bin") and SORASWAP_SKIP_IROHA_CLI_BUILD=1" >&2
    return 1
  fi

  if [[ -z "$fallback_bin" ]]; then
    rebuild=1
    rebuild_reason="cli tool: building iroha binary"
  else
    bin="$fallback_bin"
  fi

  if [[ -n "$fallback_bin" ]] && soraswap_cli_sources_newer_than "$fallback_bin"; then
    rebuild=1
    rebuild_reason="cli tool: rebuilding iroha binary because sibling iroha sources are newer"
  fi

  if (( rebuild )); then
    echo "$rebuild_reason" >&2
    (
      cd "$SORASWAP_IROHA_ROOT"
      NORITO_SKIP_BINDINGS_SYNC=1 CARGO_INCREMENTAL=0 cargo build --locked -p iroha_cli --bin iroha
    ) || return 1
    bin="$debug_bin"
  fi

  SORASWAP_ACTIVE_IROHA_CLI_BIN="$bin"
}

ensure_soraswap_contract_deploy_bin() {
  local bin="${SORASWAP_CONTRACT_DEPLOY_BIN:-$SORASWAP_IROHA_ROOT/target/debug/soraswap-contract-deploy}"
  soraswap_require_binary_integer_setting "SORASWAP_SKIP_IROHA_CLI_BUILD" "${SORASWAP_SKIP_IROHA_CLI_BUILD:-0}" || return 1
  if [[ -n "${SORASWAP_CONTRACT_DEPLOY_BIN:-}" || "${SORASWAP_SKIP_IROHA_CLI_BUILD:-0}" == "1" ]]; then
    [[ -x "$bin" ]] || { echo "current contract deploy helper is not executable: $(soraswap_display_path "$bin")" >&2; return 1; }
  else
    bin="$(bash "$SORASWAP_ROOT/tools/contract_deploy/build.sh" "$SORASWAP_IROHA_ROOT")" || return 1
  fi
  SORASWAP_ACTIVE_CONTRACT_DEPLOY_BIN="$bin"
}

ensure_account_literal_reencode_bin() {
  local debug_bin="$SORASWAP_IROHA_ROOT/target/debug/account_literal_reencode"
  local bin="${SORASWAP_ACCOUNT_LITERAL_REENCODE_BIN:-$debug_bin}"

  soraswap_require_binary_integer_setting "SORASWAP_SKIP_IROHA_CLI_BUILD" "${SORASWAP_SKIP_IROHA_CLI_BUILD:-0}" || return 1
  if [[ -n "${SORASWAP_ACCOUNT_LITERAL_REENCODE_BIN:-}" ]]; then
    if [[ ! -x "$bin" ]]; then
      echo "explicit SORASWAP_ACCOUNT_LITERAL_REENCODE_BIN is missing or not executable: $(soraswap_display_path "$bin")" >&2
      return 1
    fi
    SORASWAP_ACTIVE_ACCOUNT_LITERAL_REENCODE_BIN="$bin"
    return 0
  fi
  if [[ "${SORASWAP_SKIP_IROHA_CLI_BUILD:-0}" == "1" ]]; then
    if [[ ! -x "$bin" ]]; then
      echo "missing account_literal_reencode binary at $(soraswap_display_path "$bin") and SORASWAP_SKIP_IROHA_CLI_BUILD=1" >&2
      return 1
    fi
    SORASWAP_ACTIVE_ACCOUNT_LITERAL_REENCODE_BIN="$bin"
    return 0
  fi
  if [[ ! -x "$bin" ]] || soraswap_iroha_sources_newer_than "$bin" \
    iroha_cli/bins/src/bin/account_literal_reencode.rs iroha/src/account_address.rs; then
    (
      cd "$SORASWAP_IROHA_ROOT"
      NORITO_SKIP_BINDINGS_SYNC=1 CARGO_INCREMENTAL=0 cargo build --locked -p iroha_cli --features dev-tools --bin account_literal_reencode
    ) || return 1
  fi
  SORASWAP_ACTIVE_ACCOUNT_LITERAL_REENCODE_BIN="$bin"
}

ensure_localnet_tool_bins() {
  local iroha3d_bin="$SORASWAP_IROHA_ROOT/target/debug/iroha3d"
  local iroha_bin="$SORASWAP_IROHA_ROOT/target/debug/iroha"
  local kagami_bin="$SORASWAP_IROHA_ROOT/target/debug/kagami"

  soraswap_require_binary_integer_setting "SORASWAP_SKIP_LOCALNET_TOOL_BUILD" "${SORASWAP_SKIP_LOCALNET_TOOL_BUILD:-0}" || return 1

  if [[ -n "${IROHA3D_BIN:-}" || -n "${IROHA_BIN:-}" || -n "${KAGAMI_BIN:-}" ]]; then
    iroha3d_bin="${IROHA3D_BIN:-$iroha3d_bin}"
    iroha_bin="${IROHA_BIN:-$iroha_bin}"
    kagami_bin="${KAGAMI_BIN:-$kagami_bin}"
    if [[ -x "$iroha3d_bin" && -x "$iroha_bin" && -x "$kagami_bin" ]]; then
      SORASWAP_ACTIVE_IROHA3D_BIN="$iroha3d_bin"
      SORASWAP_ACTIVE_LOCALNET_IROHA_BIN="$iroha_bin"
      SORASWAP_ACTIVE_LOCALNET_KAGAMI_BIN="$kagami_bin"
      echo "localnet tools: reusing explicit iroha3d/iroha/kagami binary paths" >&2
      return 0
    fi
    echo "localnet tools: one or more explicit binary paths are missing or not executable" >&2
    echo "  IROHA3D_BIN=$iroha3d_bin" >&2
    echo "  IROHA_BIN=$iroha_bin" >&2
    echo "  KAGAMI_BIN=$kagami_bin" >&2
    return 1
  fi

  if [[ "${SORASWAP_SKIP_LOCALNET_TOOL_BUILD:-0}" == "1" ]]; then
    if [[ -x "$iroha3d_bin" && -x "$iroha_bin" && -x "$kagami_bin" ]]; then
      SORASWAP_ACTIVE_IROHA3D_BIN="$iroha3d_bin"
      SORASWAP_ACTIVE_LOCALNET_IROHA_BIN="$iroha_bin"
      SORASWAP_ACTIVE_LOCALNET_KAGAMI_BIN="$kagami_bin"
      echo "localnet tools: reusing existing iroha3d/iroha/kagami binaries" >&2
      return 0
    fi
    echo "missing iroha3d, iroha, or kagami in the selected checkout and SORASWAP_SKIP_LOCALNET_TOOL_BUILD=1" >&2
    return 1
  fi

  if ! soraswap_localnet_tools_current "$iroha3d_bin" "$iroha_bin" "$kagami_bin"; then
    (
      cd "$SORASWAP_IROHA_ROOT"
      NORITO_SKIP_BINDINGS_SYNC=1 CARGO_INCREMENTAL=0 cargo build --locked -p iroha_kagami --bin kagami || exit 1
      NORITO_SKIP_BINDINGS_SYNC=1 CARGO_INCREMENTAL=0 cargo build --locked -p irohad --bin iroha3d || exit 1
      NORITO_SKIP_BINDINGS_SYNC=1 CARGO_INCREMENTAL=0 cargo build --locked -p iroha_cli --bin iroha
    ) || return 1
  fi
  SORASWAP_ACTIVE_IROHA3D_BIN="$iroha3d_bin"
  SORASWAP_ACTIVE_LOCALNET_IROHA_BIN="$iroha_bin"
  SORASWAP_ACTIVE_LOCALNET_KAGAMI_BIN="$kagami_bin"
}

ensure_kagami_bin() {
  local default_bin="$SORASWAP_IROHA_ROOT/target/debug/kagami"
  local bin="${KAGAMI_BIN:-$default_bin}"

  soraswap_require_binary_integer_setting "SORASWAP_SKIP_IROHA_CLI_BUILD" "${SORASWAP_SKIP_IROHA_CLI_BUILD:-0}" || return 1

  if [[ -n "${KAGAMI_BIN:-}" ]]; then
    if [[ ! -x "$bin" ]]; then
      echo "explicit KAGAMI_BIN is missing or not executable: $(soraswap_display_path "$bin")" >&2
      return 1
    fi
    echo "cli tool: reusing explicit kagami binary $(soraswap_display_path "$bin")" >&2
    return 0
  fi

  if [[ "${SORASWAP_SKIP_IROHA_CLI_BUILD:-0}" == "1" && -x "$bin" ]]; then
    echo "cli tool: reusing existing kagami binary" >&2
    return 0
  elif [[ "${SORASWAP_SKIP_IROHA_CLI_BUILD:-0}" == "1" ]]; then
    echo "missing kagami binary at $(soraswap_display_path "$bin") and SORASWAP_SKIP_IROHA_CLI_BUILD=1" >&2
    return 1
  fi
  if [[ ! -x "$bin" ]] || soraswap_kagami_sources_newer_than "$bin"; then
    (
      cd "$SORASWAP_IROHA_ROOT"
      NORITO_SKIP_BINDINGS_SYNC=1 CARGO_INCREMENTAL=0 cargo build --locked -p iroha_kagami --bin kagami
    )
  fi
}

ensure_koto_bin() {
  local default_bin="$SORASWAP_IROHA_ROOT/target/debug/koto"
  local bin="${SORASWAP_KOTO_BIN:-$default_bin}"
  local rebuild=0
  local rebuild_reason=""
  local build_log=""

  soraswap_require_binary_integer_setting "SORASWAP_SKIP_KOTO_TOOL_BUILD" "${SORASWAP_SKIP_KOTO_TOOL_BUILD:-0}" || return 1

  if [[ "${SORASWAP_KOTO_BIN_READY:-0}" == "1" && -x "${SORASWAP_ACTIVE_KOTO_BIN:-}" ]]; then
    return 0
  fi
  if [[ -n "${SORASWAP_KOTO_BIN:-}" && ! -x "$bin" ]]; then
    echo "explicit SORASWAP_KOTO_BIN is missing or not executable: $(soraswap_display_path "$bin")" >&2
    return 1
  fi
  if [[ "${SORASWAP_SKIP_KOTO_TOOL_BUILD:-0}" == "1" ]]; then
    if [[ -x "$bin" ]]; then
      echo "koto tool: reusing existing unified koto binary" >&2
      export SORASWAP_ACTIVE_KOTO_BIN="$bin"
      export SORASWAP_KOTO_BIN_READY=1
      return 0
    fi
    echo "missing unified koto binary at $(soraswap_display_path "$bin") and SORASWAP_SKIP_KOTO_TOOL_BUILD=1" >&2
    return 1
  fi
  if [[ ! -x "$bin" ]]; then
    rebuild=1
    rebuild_reason="koto tool: building unified koto binary"
  elif \
    [[ -z "${SORASWAP_KOTO_BIN:-}" ]] && \
    soraswap_iroha_sources_newer_than "$bin" ivm ivm_abi kotodama_lang kotodama_surface kotodama_toolchain kotodama_verify; then
    rebuild=1
    rebuild_reason="koto tool: rebuilding unified koto binary because sibling iroha sources are newer"
  fi

  if (( rebuild )); then
    echo "$rebuild_reason" >&2
    build_log="$(mktemp "${TMPDIR:-/tmp}/soraswap-koto-build.XXXXXX")"
    if ! (
      cd "$SORASWAP_IROHA_ROOT"
      NORITO_SKIP_BINDINGS_SYNC=1 CARGO_INCREMENTAL=0 cargo build --locked \
        -p kotodama_toolchain \
        --bin koto >"$build_log" 2>&1
    ); then
      cat "$build_log" >&2
      rm -f "$build_log"
      return 1
    fi
    rm -f "$build_log"
    bin="$default_bin"
  fi
  export SORASWAP_ACTIVE_KOTO_BIN="$bin"
  export SORASWAP_KOTO_BIN_READY=1
}

iroha_cli() {
  ensure_iroha_cli_bin || return 1
  local iroha_bin="$SORASWAP_ACTIVE_IROHA_CLI_BIN"
  local -a args
  local idx tmp_config=""

  args=("$@")
  idx=1
  while (( idx <= ${#args[@]} )); do
    case "${args[$idx]}" in
      --config|-c)
        if (( idx < ${#args[@]} )); then
          tmp_config="$(materialize_cli_compatible_config "${args[$(( idx + 1 ))]}")" || return 1
          args[$(( idx + 1 ))]="$tmp_config"
        fi
        break
        ;;
    esac
    idx=$(( idx + 1 ))
  done

  {
    if "$iroha_bin" "${args[@]}"; then
      idx=0
    else
      idx=$?
    fi
  } always {
    if [[ -n "$tmp_config" ]] && ! soraswap_cleanup_owned_file "$tmp_config"; then
      idx=1
    fi
  }
  return "$idx"
}

iroha_cli_json() {
  iroha_cli --machine --output-format json "$@"
}

# Return the data channel on success and both diagnostic channels on failure.
iroha_cli_json_or_diagnostic() {
  local error_file output exit_code
  error_file="$(mktemp "${TMPDIR:-/tmp}/soraswap-cli-error.XXXXXX")" || return 1
  if output="$(iroha_cli_json "$@" 2>"$error_file")"; then
    exit_code=0
  else
    exit_code=$?
    cat "$error_file"
  fi
  rm -f "$error_file"
  print -r -- "$output"
  return "$exit_code"
}

soraswap_operator_cli_json() {
  local config="$1"
  shift
  if [[ -z "${SORASWAP_OPERATOR_PRIVATE_KEY_FILE:-}" ]]; then
    echo "operator reads require SORASWAP_OPERATOR_PRIVATE_KEY_FILE" >&2
    return 1
  fi
  iroha_cli_json --config "$config" --operator-private-key-file "$SORASWAP_OPERATOR_PRIVATE_KEY_FILE" "$@"
}

soraswap_run_external_with_timeout() {
  local timeout_secs="$1"
  shift

  soraswap_require_nonnegative_integer_setting "command timeout seconds" "$timeout_secs" || return 1
  if (( timeout_secs == 0 )); then
    "$@"
  elif (( $+commands[gtimeout] )); then
    gtimeout "$timeout_secs" "$@"
  elif (( $+commands[timeout] )); then
    timeout "$timeout_secs" "$@"
  else
    perl -e 'alarm shift @ARGV; exec @ARGV' "$timeout_secs" "$@"
  fi
}

committed_transaction_lookup_json() {
  local config="$1"
  local tx_hash="$2"
  local timeout_secs="${SORASWAP_TX_LOOKUP_COMMAND_TIMEOUT_SECS:-2}"

  iroha_cli_json_with_config_timeout \
    "$config" \
    "$timeout_secs" \
    tx get \
    --hash "$tx_hash"
}

iroha_cli_json_with_config_timeout() {
  local config="$1"
  local timeout_secs="$2"
  shift 2
  local iroha_bin
  local tmp_config exit_code

  ensure_iroha_cli_bin || return 1
  iroha_bin="$SORASWAP_ACTIVE_IROHA_CLI_BIN"
  soraswap_require_nonnegative_integer_setting "CLI read timeout seconds" "$timeout_secs" || return 1
  tmp_config="$(materialize_cli_compatible_config "$config")" || return 1
  {
    if soraswap_run_external_with_timeout \
      "$timeout_secs" \
      "$iroha_bin" \
      --machine \
      --output-format json \
      --config "$tmp_config" \
      "$@"; then
      exit_code=0
    else
      exit_code=$?
    fi
  } always {
    if ! soraswap_cleanup_owned_file "$tmp_config"; then
      exit_code=1
    fi
  }
  return "$exit_code"
}

iroha_cli_with_authority_fee() {
  local config="$1"
  shift
  local command_timeout_secs exit_code tmp_config iroha_bin
  local -a ledger_command

  ensure_iroha_cli_bin || return 1
  iroha_bin="${SORASWAP_ACTIVE_IROHA_CLI_BIN:-$SORASWAP_IROHA_ROOT/target/debug/iroha}"
  command_timeout_secs="${SORASWAP_LEDGER_COMMAND_TIMEOUT_SECS:-180}"
  soraswap_require_nonnegative_integer_setting "SORASWAP_LEDGER_COMMAND_TIMEOUT_SECS" "$command_timeout_secs" || return 1
  tmp_config="$(materialize_cli_compatible_config "$config")" || return 1
  if (( command_timeout_secs == 0 )); then
    ledger_command=(
      "$iroha_bin"
      --machine
      --config "$tmp_config"
      --fee-payer authority
      "$@"
    )
  elif (( $+commands[gtimeout] )); then
    ledger_command=(
      gtimeout "$command_timeout_secs"
      "$iroha_bin"
      --machine
      --config "$tmp_config"
      --fee-payer authority
      "$@"
    )
  elif (( $+commands[timeout] )); then
    ledger_command=(
      timeout "$command_timeout_secs"
      "$iroha_bin"
      --machine
      --config "$tmp_config"
      --fee-payer authority
      "$@"
    )
  else
    ledger_command=(
      perl -e 'alarm shift @ARGV; exec @ARGV' "$command_timeout_secs"
      "$iroha_bin"
      --machine
      --config "$tmp_config"
      --fee-payer authority
      "$@"
    )
  fi

  {
    if soraswap_invoke_immediate_submit_gate \
      "${SORASWAP_IMMEDIATE_LEDGER_SUBMIT_GATE_FUNCTION:-}" \
      "$config" \
      "${SORASWAP_IMMEDIATE_LEDGER_SUBMIT_GATE_LABEL:-Iroha CLI submission}"; then
      if "${ledger_command[@]}"; then
        exit_code=0
      else
        exit_code=$?
        if (( command_timeout_secs > 0 )); then
          case "$exit_code" in
            124|137|142|143)
              echo "ledger command timed out after ${command_timeout_secs}s" >&2
              ;;
          esac
        fi
      fi
    else
      exit_code=$?
    fi
  } always {
    if ! soraswap_cleanup_owned_file "$tmp_config"; then
      exit_code=1
    fi
  }
  return "$exit_code"
}

iroha_taira_write_canary_with_config_signer() {
  local config="$1"
  local expected_account_id="$2"
  local onboarding_token_file="${SORASWAP_TAIRA_ONBOARDING_TOKEN_FILE:-}"
  local public_root fee_asset_id tmp_config iroha_bin output receipt redacted_output
  local command_status=1
  local -a command

  if ! is_taira_public_config "$config"; then
    echo "Taira write-canary autofunding requires a testnet client config" >&2
    return 1
  fi
  require_public_mutation_consent testnet "Taira signer write canary" || return 1
  if [[ -z "$onboarding_token_file" ]]; then
    echo "SORASWAP_TAIRA_ONBOARDING_TOKEN_FILE is required when Taira signer autofunding is needed" >&2
    echo "set it to the owner-only account-onboarding token file used by the current Iroha CLI" >&2
    return 1
  fi

  # Validate the token file and config before the command can make a network
  # request. The same checker suppresses all command output if it contains the
  # private key, HTTP credentials, or onboarding token in any supported form.
  soraswap_assert_client_output_clean "$config" "$onboarding_token_file" </dev/null || return 1
  ensure_iroha_cli_bin || return 1
  iroha_bin="${SORASWAP_ACTIVE_IROHA_CLI_BIN:-$SORASWAP_IROHA_ROOT/target/debug/iroha}"
  public_root="$(torii_base_from_config "$config")" || return 1
  fee_asset_id="$(fee_asset_definition_id_for_config "$config")" || return 1
  tmp_config="$(materialize_cli_compatible_config "$config")" || return 1
  command=(
    "$iroha_bin"
    --machine
    --output-format json
    --config "$tmp_config"
    --fee-payer authority
    taira write-canary
    --public-root "$public_root"
    --onboarding-token-file "$onboarding_token_file"
    --use-config-signer
    --faucet-asset-id "$fee_asset_id"
    --json
  )

  output=""
  {
    if output="$("${command[@]}" 2>&1)"; then
      command_status=0
    else
      command_status=$?
    fi
  } always {
    if ! soraswap_cleanup_owned_file "$tmp_config"; then
      command_status=1
    fi
  }

  if ! printf '%s' "$output" \
    | soraswap_assert_client_output_clean "$config" "$onboarding_token_file"; then
    echo "Iroha Taira write-canary output contained credential material and was suppressed" >&2
    return 1
  fi
  if (( command_status != 0 )); then
    redacted_output="$(soraswap_redact_sensitive_text "$output")"
    echo "Iroha Taira write canary failed for $expected_account_id" >&2
    [[ -z "$redacted_output" ]] || printf '%s\n' "$redacted_output" >&2
    return "$command_status"
  fi
  if ! receipt="$(jq -cse 'if length == 1 then .[0] else error("expected one JSON value") end' <<<"$output")"; then
    redacted_output="$(soraswap_redact_sensitive_text "$output")"
    echo "Iroha Taira write canary did not return exactly one JSON receipt" >&2
    [[ -z "$redacted_output" ]] || printf '%s\n' "$redacted_output" >&2
    return 1
  fi
  # Current Iroha keeps status=ok when the post-apply transaction query has
  # not indexed the ping yet. Accept that one warning-success shape; the
  # caller still requires the exact faucet asset to become query-visible.
  if ! jq -e \
    --arg expected_account_id "$expected_account_id" \
    --arg fee_asset_id "$fee_asset_id" \
    --arg public_root "$public_root" \
    '
      def exact_keys($expected):
        (keys | sort) == ($expected | sort);
      def integer:
        type == "number" and (floor == .);
      def positive_integer:
        integer and . > 0;
      def positive_quantity:
        type == "string"
        and . != "0"
        and test("^(0|[1-9][0-9]*)(\\.[0-9]{0,27}[1-9])?$");
      def current_charge($asset):
        type == "object"
        and exact_keys(["asset_definition_id", "kind", "max_amount"])
        and .asset_definition_id == $asset
        and (.kind |
          type == "object"
          and exact_keys(["kind", "value"])
          and (.kind == "nexus" or .kind == "pipeline_gas")
          and .value == null)
        and (.max_amount | positive_quantity);
      def current_authority_fee_payment($asset):
        type == "object"
        and exact_keys(["payer", "value"])
        and .payer == "authority"
        and (.value |
          type == "object"
          and exact_keys(["charge_limits", "gas_limit"])
          and .gas_limit == null
          and (.charge_limits |
            type == "array"
            and all(.[]; current_charge($asset))));
      def current_check($name; $statuses):
        type == "object"
        and exact_keys(
          if has("detail")
          then ["detail", "http_status", "name", "ok"]
          else ["http_status", "name", "ok"]
          end
        )
        and .name == $name
        and .ok == true
        and (.http_status | integer)
        and (.http_status as $status | ($statuses | index($status)) != null)
        and ((has("detail") | not) or (.detail | type == "string"));
      def current_authority_fee_quote($fee_payment; $asset; $account):
        type == "object"
        and exact_keys(["capacities", "components", "decision", "intent", "observation"])
        and .intent == $fee_payment
        and (.components |
          type == "array"
          and all(.[]; current_charge($asset)))
        and .components == $fee_payment.value.charge_limits
        and .capacities == []
        and (.observation |
          type == "object"
          and exact_keys(["ledger_time_ms", "next_block_height", "route_dataspace_id"])
          and (.ledger_time_ms | integer and . >= 0)
          and (.next_block_height | positive_integer)
          and .route_dataspace_id == 0)
        and (.decision |
          type == "object"
          and exact_keys(["status", "value"])
          and .status == "accepted"
          and (.value |
            type == "object"
            and exact_keys(["debit_source", "program_revision"])
            and .program_revision == null
            and (.debit_source |
              type == "object"
              and exact_keys(["kind", "value"])
              and .kind == "account"
              and .value == $account)));

      type == "object"
      and exact_keys([
        "account_id",
        "alias",
        "applied_block_height",
        "chain",
        "chain_discriminant",
        "checks",
        "command",
        "failures",
        "faucet_asset_id",
        "faucet_tx_hash",
        "fee_payment",
        "fee_quote",
        "generated_signer",
        "message",
        "ping_tx_hash",
        "public_root",
        "status",
        "terminal_kind",
        "tx_query_verified",
        "warnings"
      ])
      and .command == "taira_write_canary"
      and .status == "ok"
      and .public_root == $public_root
      and .chain == "fc56984b-2be7-431d-840e-21514d1883f0"
      and .chain_discriminant == 369
      and .account_id == $expected_account_id
      and (.alias |
        type == "string"
        and test("^tairarolloutcanary[a-z0-9]+@universal$"))
      and .faucet_asset_id == $fee_asset_id
      and .generated_signer == false
      and (.checks | type == "array" and length == 5)
      and (.checks[0] | current_check("accounts_onboard_plan"; [200]))
      and (.checks[1] | current_check("accounts_onboard"; [200, 202]))
      and (.checks[2] | current_check("accounts_onboard_finality"; [200]))
      and (.checks[3] | current_check("accounts_faucet"; [202]))
      and (.checks[4] | current_check("accounts_faucet_finality"; [200]))
      and (.warnings | type == "array" and all(.[]; type == "string"))
      and .failures == []
      and (.fee_payment | current_authority_fee_payment($fee_asset_id))
      and (.fee_payment as $fee_payment |
        .fee_quote |
        current_authority_fee_quote($fee_payment; $fee_asset_id; $expected_account_id))
      and (.message |
        type == "string"
        and test("^taira-write-canary-[0-9]+$"))
      and (.faucet_tx_hash |
        type == "string"
        and test("^[0-9A-Fa-f]{64}$"))
      and (.ping_tx_hash |
        type == "string"
        and test("^[0-9A-Fa-f]{64}$"))
      and (.applied_block_height == null or (.applied_block_height | positive_integer))
      and .terminal_kind == "Applied"
      and (.tx_query_verified | type == "boolean")
      and (
        if .tx_query_verified
        then .warnings == []
        else (.warnings | length > 0 and any(.[]; test("transaction query")))
        end
      )
    ' >/dev/null <<<"$receipt"; then
    echo "Iroha Taira write-canary receipt did not match the exact current success schema" >&2
    printf '%s\n' "$(soraswap_redact_sensitive_text "$receipt")" >&2
    return 1
  fi

  printf '%s\n' "$receipt"
}

normalize_hash_literal() {
  local value="$1"
  value="${value#hash:}"
  value="${value%%\#*}"
  echo "${value:l}"
}

manifest_code_hash_hex() {
  local manifest_path="$1"
  normalize_hash_literal "$(jq -r '.code_hash' "$manifest_path")"
}

manifest_abi_hash_hex() {
  local manifest_path="$1"
  normalize_hash_literal "$(jq -r '.abi_hash' "$manifest_path")"
}

require_file() {
  local file_path="$1"
  if [[ ! -f "$file_path" ]]; then
    echo "missing required file: $(soraswap_display_path "$file_path")" >&2
    exit 1
  fi
}

configure_cli_account_chain_discriminant() {
  local config="$1"
  local chain_override network_prefix

  chain_override="$(chain_id_override_for_config "$config")"
  if [[ -n "$chain_override" ]]; then
    network_prefix="$(network_prefix_for_config "$config")"
    export CHAIN="$chain_override"
    export ACCOUNT_CHAIN_DISCRIMINANT="$network_prefix"
    export IROHA_ACCOUNT_CHAIN_DISCRIMINANT="$network_prefix"
    return 0
  fi

  unset CHAIN || true
  unset ACCOUNT_CHAIN_DISCRIMINANT || true
  unset IROHA_ACCOUNT_CHAIN_DISCRIMINANT || true
}

public_env_for_config_path() {
  local config="$1"
  local config_abs

  config_abs="${config:A}"
  if [[ "$config_abs" == "$DEFAULT_TESTNET_CLIENT:A" || "$config_abs" == "$SORASWAP_ROOT/config/testnet/"* ]]; then
    echo "testnet"
    return 0
  fi

  if [[ "$config_abs" == "$DEFAULT_PRODUCTION_CLIENT:A" || "$config_abs" == "$SORASWAP_ROOT/config/production/"* ]]; then
    echo "production"
    return 0
  fi

  return 1
}

require_public_client_config_matches_env() {
  local public_env="$1"
  local config="$2"
  local config_env config_abs blocker_message public_label

  config_abs="${config:A}"
  config_env="$(public_env_for_config_path "$config" 2>/dev/null || true)"
  if [[ -z "$config_env" || "$config_env" == "$public_env" ]]; then
    if [[ "$public_env" == "production" ]]; then
      soraswap_require_secure_production_client_config "$config" || return 1
    fi
    case "$public_env" in
      production)
        blocker_message="$(production_client_config_taira_chain_blocker_message "$config" 2>/dev/null || true)"
        ;;
      *)
        blocker_message=""
        ;;
    esac
    if [[ -n "$blocker_message" ]]; then
      echo "$blocker_message" >&2
      return 1
    fi
    if [[ -f "$config" ]] && soraswap_client_config_has_placeholder_values "$config"; then
      case "$public_env" in
        testnet) public_label="Taira" ;;
        production) public_label="production" ;;
        *) public_label="$public_env" ;;
      esac
      echo "$public_label client config still contains example credentials or local endpoints: $(soraswap_display_path "$config_abs")" >&2
      return 1
    fi
    if [[ "$public_env" == "testnet" && -f "$config" ]]; then
      soraswap_require_taira_client_config "$config" || return 1
    fi
    return 0
  fi

  echo "refusing to use a $config_env client config for $public_env public action: $(soraswap_display_path "$config_abs")" >&2
  return 1
}

soraswap_require_taira_client_config() {
  SORASWAP_PUBLIC_ENV=testnet soraswap_inspect_client_config "$1" metadata >/dev/null
}

production_client_config_taira_chain_blocker_message() {
  local config="$1"
  local config_chain chain_env

  if [[ "${SORASWAP_PRODUCTION_CHAIN_ID:-}" == "$SORASWAP_TESTNET_CHAIN_ID_DEFAULT" ]]; then
    echo "SORASWAP_PRODUCTION_CHAIN_ID must not select the canonical Taira chain"
    return 0
  fi
  [[ -z "${SORASWAP_PRODUCTION_CHAIN_ID:-}" ]] || return 1
  chain_env="${CHAIN:-}"
  if [[ "$chain_env" == "$SORASWAP_TESTNET_CHAIN_ID_DEFAULT" ]]; then
    echo "production client config uses the canonical Taira chain id; set a real production chain or SORASWAP_PRODUCTION_CHAIN_ID"
    return 0
  fi

  if [[ -f "$config" ]]; then
    config_chain="$(config_chain_literal_from_config "$config" 2>/dev/null || true)"
  else
    return 1
  fi
  [[ "$config_chain" == "$SORASWAP_TESTNET_CHAIN_ID_DEFAULT" ]] || return 1

  echo "production client config uses the canonical Taira chain id; set a real production chain or SORASWAP_PRODUCTION_CHAIN_ID"
}

config_toml_string_value() {
  local config="$1"
  local key="$2"
  awk -v key="$key" '
    $0 ~ "^[[:space:]]*" key "[[:space:]]*=" {
      line = $0
      sub(/\r$/, "", line)
      sub("^[[:space:]]*" key "[[:space:]]*=[[:space:]]*", "", line)
      quote = substr(line, 1, 1)
      if (quote != "\"" && quote != sprintf("%c", 39)) {
        exit
      }
      value = substr(line, 2)
      for (idx = 1; idx <= length(value); idx++) {
        if (substr(value, idx, 1) == quote) {
          print substr(value, 1, idx - 1)
          exit
        }
      }
      exit
    }
  ' "$config"
}

config_toml_string_value_in_section() {
  local config="$1"
  local section="$2"
  local key="$3"
  awk -v section="$section" -v key="$key" '
    /^[[:space:]]*\[/ {
      in_section = ($0 ~ "^[[:space:]]*\\[[[:space:]]*" section "[[:space:]]*\\][[:space:]]*($|#)")
      next
    }
    in_section && $0 ~ "^[[:space:]]*" key "[[:space:]]*=" {
      line = $0
      sub(/\r$/, "", line)
      sub("^[[:space:]]*" key "[[:space:]]*=[[:space:]]*", "", line)
      quote = substr(line, 1, 1)
      if (quote != "\"" && quote != sprintf("%c", 39)) {
        exit
      }
      value = substr(line, 2)
      for (idx = 1; idx <= length(value); idx++) {
        if (substr(value, idx, 1) == quote) {
          print substr(value, 1, idx - 1)
          exit
        }
      }
      exit
    }
  ' "$config"
}

account_toml_string_value() {
  local config="$1"
  local key="$2"

  config_toml_string_value_in_section "$config" account "$key"
}

config_chain_literal_from_config() {
  local config="$1"
  local metadata

  if public_env_for_config "$config" >/dev/null 2>&1; then
    metadata="$(soraswap_inspect_client_config "$config" metadata)" || return 1
    jq -r '.chain // empty' <<<"$metadata"
    return 0
  fi
  config_toml_string_value "$config" chain
}

client_config_or_default() {
  local mode="$1"
  if [[ -n "${SORASWAP_CLIENT_CONFIG:-}" ]]; then
    case "$mode" in
      testnet|production)
        require_public_client_config_matches_env "$mode" "$SORASWAP_CLIENT_CONFIG" || return 1
        ;;
    esac
    echo "$SORASWAP_CLIENT_CONFIG"
    return
  fi
  case "$mode" in
    local)
      echo "$DEFAULT_LOCAL_CLIENT"
      ;;
    testnet)
      require_public_client_config_matches_env testnet "$DEFAULT_TESTNET_CLIENT" || return 1
      echo "$DEFAULT_TESTNET_CLIENT"
      ;;
    production)
      if [[ -n "${SORASWAP_PRODUCTION_CLIENT_CONFIG:-}" ]]; then
        require_public_client_config_matches_env production "$SORASWAP_PRODUCTION_CLIENT_CONFIG" || return 1
        echo "$SORASWAP_PRODUCTION_CLIENT_CONFIG"
        return 0
      fi
      if [[ -f "$DEFAULT_PRODUCTION_CLIENT" ]]; then
        require_public_client_config_matches_env production "$DEFAULT_PRODUCTION_CLIENT" || return 1
        echo "$DEFAULT_PRODUCTION_CLIENT"
        return 0
      fi
      echo "production requires SORASWAP_CLIENT_CONFIG or SORASWAP_PRODUCTION_CLIENT_CONFIG (or $DEFAULT_PRODUCTION_CLIENT)" >&2
      return 1
      ;;
    *)
      echo "$mode requires an explicit client config via SORASWAP_CLIENT_CONFIG" >&2
      return 1
      ;;
  esac
}

torii_url_from_config() {
  local config="$1"
  local config_metadata config_origin override_origin public_env
  if [[ -n "${SORASWAP_TORII_URL:-}" ]]; then
    public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
    if [[ "$public_env" == "production" ]] \
      && ! soraswap_validate_production_torii_root_url "$SORASWAP_TORII_URL"; then
      echo "production SORASWAP_TORII_URL must be an absolute HTTPS Torii root without userinfo, query, or fragment" >&2
      return 1
    fi
    if [[ -n "$public_env" ]]; then
      config_metadata="$(soraswap_inspect_client_config "$config" metadata)" || return 1
      config_origin="$(jq -r '.torii_origin' <<<"$config_metadata")"
      override_origin="$(soraswap_url_origin "$SORASWAP_TORII_URL")" || return 1
      if [[ "$override_origin" != "$config_origin" ]]; then
        echo "authenticated Torii override must use the configured client origin" >&2
        return 1
      fi
    fi
    echo "$SORASWAP_TORII_URL"
    return
  fi
  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  if [[ -n "$public_env" ]]; then
    config_metadata="$(soraswap_inspect_client_config "$config" metadata)" || return 1
    jq -r '.torii_url // empty' <<<"$config_metadata"
    return 0
  fi
  config_toml_string_value "$config" torii_url
}

torii_base_from_config() {
  local config="$1"
  local torii_url
  torii_url="$(torii_url_from_config "$config")"
  echo "${torii_url%/}"
}

is_taira_public_config() {
  local config="$1"
  [[ "$(public_env_for_config "$config" 2>/dev/null || true)" == "testnet" ]]
}

public_env_for_config() {
  local config="$1"

  case "${SORASWAP_PUBLIC_ENV:-}" in
    testnet|production)
      printf '%s\n' "$SORASWAP_PUBLIC_ENV"
      return 0
      ;;
  esac

  public_env_for_config_path "$config"
}

public_mutation_gate_var_for_env() {
  local public_env="$1"
  case "$public_env" in
    testnet)
      printf '%s\n' "SORASWAP_ALLOW_TESTNET_MUTATIONS"
      ;;
    production)
      printf '%s\n' "SORASWAP_ALLOW_PRODUCTION_MUTATIONS"
      ;;
    *)
      echo "unsupported public environment for mutation gate: $public_env" >&2
      return 1
      ;;
  esac
}

public_mutations_allowed_for_env() {
  local public_env="$1"
  local gate_var gate_value
  gate_var="$(public_mutation_gate_var_for_env "$public_env")" || return 1
  gate_value="${(P)gate_var:-0}"
  [[ "$gate_value" == "1" ]]
}

require_public_mutation_consent() {
  local public_env="$1"
  local action_label="${2:-$public_env public mutation}"
  local gate_var gate_value

  gate_var="$(public_mutation_gate_var_for_env "$public_env")" || return 1
  gate_value="${(P)gate_var:-0}"
  if [[ "$gate_value" != "1" ]]; then
    echo "$action_label is mutation-gated; export $gate_var=1 to continue" >&2
    return 1
  fi
}

chain_id_override_for_config() {
  local config="$1"
  local public_env config_chain

  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  case "$public_env" in
    testnet)
      config_chain="$(config_chain_literal_from_config "$config")"
      if [[ "$config_chain" != "$SORASWAP_TESTNET_CHAIN_ID_DEFAULT" ]]; then
        echo "Taira client config chain ${config_chain:-<missing>} does not match the canonical Taira chain $SORASWAP_TESTNET_CHAIN_ID_DEFAULT" >&2
        return 1
      fi
      printf '%s\n' "$SORASWAP_TESTNET_CHAIN_ID_DEFAULT"
      ;;
    production)
      if [[ -n "${SORASWAP_PRODUCTION_CHAIN_ID:-}" ]]; then
        printf '%s\n' "$SORASWAP_PRODUCTION_CHAIN_ID"
        return 0
      fi
      printf '\n'
      ;;
    *)
      printf '\n'
      ;;
  esac
}

materialize_cli_compatible_config() {
  local source_config="$1"
  local public_key_override="${2:-}"
  local private_key_override="${3:-}"
  local public_env
  local -a production_args

  public_env="$(public_env_for_config "$source_config" 2>/dev/null || true)"
  production_args=()
  [[ "$public_env" != "production" ]] || production_args=(--production)

  if [[ -n "$public_key_override" || -n "$private_key_override" ]]; then
    printf '%s\0%s\0' "$public_key_override" "$private_key_override" \
      | python3 -c '
import json
import sys

parts = sys.stdin.buffer.read().split(b"\0")
if len(parts) != 3 or parts[-1] != b"":
    raise SystemExit("invalid signer override framing")
public_key = parts[0].decode("utf-8")
private_key = parts[1].decode("utf-8")
payload = {}
if public_key:
    payload["public_key"] = public_key
if private_key:
    payload["private_key"] = private_key
json.dump(payload, sys.stdout, separators=(",", ":"))
' \
      | SORASWAP_PUBLIC_ENV="$public_env" \
          soraswap_secure_client_config_tool "$SORASWAP_ROOT" materialize \
            --config "$source_config" \
            "${production_args[@]}" \
            --family cli-config
    return $?
  fi

  printf '{}\n' \
    | SORASWAP_PUBLIC_ENV="$public_env" \
        soraswap_secure_client_config_tool "$SORASWAP_ROOT" materialize \
          --config "$source_config" \
          "${production_args[@]}" \
          --family cli-config
}

uri_encode() {
  local value="$1"
  jq -rn --arg value "$value" '$value|@uri'
}

deployments_dir_for_env() {
  local env="$1"
  echo "$SORASWAP_ROOT/deployments/${env}"
}

chain_snapshot_latest_path_for_env() {
  local env="$1"
  echo "$(deployments_dir_for_env "$env")/chain.latest.json"
}

contracts_snapshot_latest_path_for_env() {
  local env="$1"
  echo "$(deployments_dir_for_env "$env")/contracts.latest.json"
}

contracts_snapshot_timestamped_path_for_env() {
  local env="$1"
  local timestamp="$2"
  echo "$(deployments_dir_for_env "$env")/contracts.${timestamp}.json"
}

current_or_saved_chain_fingerprint_json_for_env() {
  local env="$1"
  local latest

  if [[ -n "${SORASWAP_CHAIN_FINGERPRINT_JSON:-}" ]]; then
    strict_chain_fingerprint_json_or_null "$SORASWAP_CHAIN_FINGERPRINT_JSON"
    return $?
  fi

  latest="$(chain_snapshot_latest_path_for_env "$env")"
  if [[ -f "$latest" ]] \
    && jq -e --arg env "$env" '
      ((.generated_at // "") | type == "string" and length > 0)
      and (.environment // "") == $env
      and ((.torii_url // "") | type == "string" and length > 0)
      and ((.chain // "") | type == "string" and length > 0)
      and ((.block_1_hash // "") | type == "string" and length > 0)
    ' "$latest" >/dev/null 2>&1; then
    jq -c '{torii_url, chain, block_1_hash}' "$latest"
    return 0
  fi

  echo 'null'
}

deployment_records_snapshot_json_for_env() {
  local env="$1"
  local generated_at="${2:-$(utc_timestamp)}"
  local chain_fingerprint_json contracts_json expected_contract_keys_json deploy_scope

  chain_fingerprint_json="$(current_or_saved_chain_fingerprint_json_for_env "$env")" || return 1
  require_deployment_evidence_chain_fingerprint "$env" "$chain_fingerprint_json" "deployment records snapshot" || return 1
  deploy_scope="${SORASWAP_DEPLOY_SCOPE:-full}"
  contracts_json="$(deployment_records_json_for_env "$env")" || return 1
  expected_contract_keys_json="$(expected_contract_ids_for_deploy_scope "$deploy_scope" | json_array_from_lines)" || return 1
  if ! jq -e --argjson expected_contract_keys "$expected_contract_keys_json" '
    def snapshot_keys:
      [.[] | .contract_key];
    ($expected_contract_keys | unique | sort) as $expected
    | snapshot_keys as $actual
    | type == "array"
      and (($expected | length) > 0)
      and (($actual | length) == ($expected | length))
      and (($actual | unique | sort) == $expected)
  ' <<<"$contracts_json" >/dev/null 2>&1; then
    echo "deployment records snapshot for $env does not exactly cover $deploy_scope deploy contract set" >&2
    return 1
  fi
  if [[ "$chain_fingerprint_json" != "null" ]] \
    && ! jq -e --argjson chain "$chain_fingerprint_json" '
      all(.[]; .chain_fingerprint == $chain)
    ' <<<"$contracts_json" >/dev/null 2>&1; then
    echo "deployment records snapshot for $env contains records without the current chain fingerprint" >&2
    return 1
  fi

  jq -cn \
    --arg generated_at "$generated_at" \
    --arg environment "$env" \
    --argjson chain_fingerprint "$chain_fingerprint_json" \
    --argjson contracts "$contracts_json" \
    '{
      generated_at: $generated_at,
      environment: $environment,
      status: "completed",
      chain_fingerprint: $chain_fingerprint,
      contracts: $contracts
    }'
}

refresh_deployment_records_snapshot_latest_for_env() {
  local env="$1"
  local report_dir latest snapshot_json

  report_dir="$(deployments_dir_for_env "$env")"
  latest="$(contracts_snapshot_latest_path_for_env "$env")"
  mkdir -p "$report_dir"
  snapshot_json="$(deployment_records_snapshot_json_for_env "$env")" || return 1

  if [[ -f "$latest" ]] \
    && jq -e --argjson current "$snapshot_json" \
      'del(.generated_at) == ($current | del(.generated_at))' \
      "$latest" >/dev/null 2>&1; then
    cat "$latest"
    return 0
  fi

  soraswap_write_json_file_atomic "$snapshot_json" "$latest" || return 1
  printf '%s\n' "$snapshot_json"
}

public_reusable_contracts_snapshot_check_json() {
  local env="$1"
  local chain_fingerprint_json="$2"
  local contracts_snapshot_path="${3:-$(contracts_snapshot_latest_path_for_env "$env")}"
  local expected_contract_keys_json contracts_generated_at current_snapshot_json output
  local -a issues

  expected_contract_keys_json="$(expected_contract_ids_for_deploy_scope "${SORASWAP_DEPLOY_SCOPE:-full}" | json_array_from_lines)" || expected_contract_keys_json='[]'

  if ! jq -e '
    type == "object"
    and ((.torii_url // "") | type == "string" and length > 0)
    and ((.chain // "") | type == "string" and length > 0)
    and ((.block_1_hash // "") | type == "string" and length > 0)
  ' <<<"$chain_fingerprint_json" >/dev/null 2>&1; then
    issues+=("current chain fingerprint is unavailable")
  fi

  if [[ ! -s "$contracts_snapshot_path" ]]; then
    issues+=("missing contracts snapshot at $(soraswap_display_path "$contracts_snapshot_path")")
  elif ! deployment_records_snapshot_matches_current_schema "$contracts_snapshot_path" "$env"; then
    issues+=("contracts snapshot does not match the closed current deployment-evidence schema")
  elif ! jq -e \
    --argjson chain "$chain_fingerprint_json" \
    --argjson expected_contract_keys "$expected_contract_keys_json" \
    '
      (($expected_contract_keys | type) == "array")
      and (($expected_contract_keys | length) > 0)
      and ([.contracts[].contract_key] | sort) == ($expected_contract_keys | unique | sort)
      and .chain_fingerprint == $chain
      and all(.contracts[]; .chain_fingerprint == $chain)
    ' "$contracts_snapshot_path" >/dev/null 2>&1; then
    issues+=("contracts snapshot is not reusable: expected contract coverage or current chain fingerprint does not match")
  fi

  if (( ${#issues[@]} == 0 )); then
    contracts_generated_at="$(jq -r '.generated_at // empty' "$contracts_snapshot_path" 2>/dev/null || true)"
    if [[ -z "$contracts_generated_at" ]]; then
      issues+=("contracts snapshot is missing generated_at")
    elif ! current_snapshot_json="$(deployment_records_snapshot_json_for_env "$env" "$contracts_generated_at" 2>/dev/null)"; then
      issues+=("current deployment records cannot produce a complete contracts snapshot")
    elif ! jq -n -e \
      --slurpfile contracts "$contracts_snapshot_path" \
      --argjson current "$current_snapshot_json" \
      '($contracts[0] | del(.generated_at)) == ($current | del(.generated_at))' \
      >/dev/null 2>&1; then
      issues+=("contracts snapshot does not match current deployment records")
    fi
  fi

  if (( ${#issues[@]} == 0 )); then
    jq -cn \
      --arg status completed \
      --arg output "current contracts snapshot can be reused for $env" \
      --arg generated_at "$contracts_generated_at" \
      --arg path "$(soraswap_display_path "$contracts_snapshot_path")" \
      --argjson contract_count "$(jq -r '(.contracts // []) | length' "$contracts_snapshot_path")" \
      '{
        status: $status,
        output: $output,
        contracts_snapshot: {
          path: $path,
          generated_at: $generated_at,
          contract_count: $contract_count
        }
      }'
    return
  fi

  output="$(printf '%s\n' "${issues[@]}")"
  output="$(soraswap_redact_sensitive_text "$output")"
  jq -cn --arg status degraded --arg output "$output" '{status: $status, output: $output}'
}

public_current_deploy_snapshot_check_json() {
  local env="$1"
  local chain_fingerprint_json="$2"
  local contracts_snapshot_path="${3:-$(contracts_snapshot_latest_path_for_env "$env")}"
  local deploy_snapshot_path="${4:-$(deploy_report_latest_path_for_env "$env")}"
  local preflight_snapshot_path="${5:-$(deployments_dir_for_env "$env")/preflight.latest.json}"
  local nested_probe_snapshot_path="${6:-${preflight_snapshot_path:h}/nested_call_probe.latest.json}"
  local output expected_contract_keys_json
  local ready_preflight_generated_at deploy_generated_at contracts_generated_at
  local -a issues

  expected_contract_keys_json="$(expected_contract_ids 2>/dev/null | json_array_from_lines)" || expected_contract_keys_json='[]'

  if ! jq -e '
    type == "object"
    and ((.torii_url // "") | type == "string" and length > 0)
    and ((.chain // "") | type == "string" and length > 0)
    and ((.block_1_hash // "") | type == "string" and length > 0)
  ' <<<"$chain_fingerprint_json" >/dev/null 2>&1; then
    issues+=("current chain fingerprint is unavailable")
  fi

  if [[ ! -s "$contracts_snapshot_path" ]]; then
    issues+=("missing contracts snapshot at $(soraswap_display_path "$contracts_snapshot_path")")
  elif ! deployment_records_snapshot_matches_current_schema "$contracts_snapshot_path" "$env"; then
    issues+=("contracts snapshot does not match the closed current deployment-evidence schema")
  elif ! jq -e \
    --argjson chain "$chain_fingerprint_json" \
    --argjson expected_contract_keys "$expected_contract_keys_json" \
    '
      (($expected_contract_keys | type) == "array")
      and (($expected_contract_keys | length) > 0)
      and ([.contracts[].contract_key] | sort) == ($expected_contract_keys | unique | sort)
      and .chain_fingerprint == $chain
      and all(.contracts[]; .chain_fingerprint == $chain)
    ' "$contracts_snapshot_path" >/dev/null 2>&1; then
    issues+=("contracts snapshot does not exactly cover the current contract set and chain fingerprint")
  fi

  if [[ ! -s "$deploy_snapshot_path" ]]; then
    issues+=("missing deploy report at $(soraswap_display_path "$deploy_snapshot_path")")
  elif ! jq -e \
    --arg env "$env" \
    --argjson chain "$chain_fingerprint_json" \
    '
      .status == "completed"
      and ((.generated_at // "") | type == "string" and length > 0)
      and (.environment // "") == $env
      and (.phases.preflight.status // "") == "completed"
      and (.phases.compile.status // "") == "completed"
      and (.phases.nested_call_probe.status // "") == "completed"
      and (.phases.deploy.status // "") == "completed"
      and (.phases.bootstrap_contract_state.status // "") == "completed"
      and (.phases.deployment_records_snapshot.status // "") == "completed"
      and ((.phases.preflight.detail.signer_ready_check.status // "") == "completed")
      and ((.phases.preflight.detail.signer_ready_check.debug_bypass_env // null) == null)
      and ((.chain_fingerprint.torii_url // "") | type == "string" and length > 0)
      and (.chain_fingerprint.torii_url // null) == ($chain.torii_url // null)
      and (.chain_fingerprint.chain // null) == ($chain.chain // null)
      and (.chain_fingerprint.block_1_hash // null) == ($chain.block_1_hash // null)
    ' "$deploy_snapshot_path" >/dev/null 2>&1; then
    issues+=("deploy report is missing completed status, selected environment, current chain fingerprint, completed required deploy phases, or signer readiness proof")
  fi

  if [[ -s "$contracts_snapshot_path" && -s "$deploy_snapshot_path" ]] \
    && ! jq -n -e \
      --slurpfile contracts "$contracts_snapshot_path" \
      --slurpfile deploy "$deploy_snapshot_path" \
      '
        def current_contract_snapshot_path($snapshot; $contracts_generated):
          ($snapshot | type) == "string"
          and ("contracts." + $contracts_generated + ".json") as $contracts_file
          | ($snapshot == $contracts_file or ($snapshot | endswith("/" + $contracts_file)));

        ($contracts[0].generated_at // "") as $contracts_generated
        | (($contracts_generated | type) == "string" and ($contracts_generated | length) > 0)
          and (($deploy[0].generated_at // "") | type == "string" and length > 0)
          and ($contracts_generated >= ($deploy[0].generated_at // ""))
          and current_contract_snapshot_path(($deploy[0].phases.deployment_records_snapshot.detail.snapshot // ""); $contracts_generated)
      ' >/dev/null 2>&1; then
    issues+=("deploy report does not reference the current contracts snapshot")
  fi

  ready_preflight_generated_at=""
  if [[ ! -s "$preflight_snapshot_path" ]]; then
    issues+=("missing release-ready preflight at $(soraswap_display_path "$preflight_snapshot_path")")
  elif ! jq -e \
    --arg env "$env" \
    --argjson chain "$chain_fingerprint_json" \
    '
      .status == "ready"
      and ((.generated_at // "") | type == "string" and length > 0)
      and (.target_environment // "") == $env
      and ((.blockers // []) | length) == 0
      and ((.warnings // []) | length) == 0
      and (.environment.mutations_allowed // false) == true
      and (.environment.oracle_client_config_present // false) == true
      and (.environment.oracle_client_config_valid // false) == true
      and (.environment.oracle_account_derivable // false) == true
      and (.environment.oracle_account_distinct // false) == true
      and ((.environment.oracle_client_config_source // "") | type == "string" and length > 0)
      and ((.endpoint.mcp_http_status // "") | tostring) == "200"
      and .endpoint.mcp.metadata_valid == true
      and .endpoint.mcp.protocol_version == "2026-07-28"
      and (.endpoint.health_issues | type == "array" and length == 0)
      and ((.endpoint.health.status.http_status // "") | tostring) == "200"
      and (.endpoint.health.status.json_available == true)
      and ((.endpoint.health.sumeragi.http_status // "") | tostring) == "200"
      and (.endpoint.health.sumeragi.json_available == true)
      and ((.endpoint.health.sumeragi_diagnostics.http_status // "") | tostring) == "200"
      and (.endpoint.health.sumeragi_diagnostics.json_available == true)
      and (.chain.fingerprint_available // false) == true
      and (.chain.saved_snapshot_exists // false) == true
      and (.chain.saved_snapshot_matches // false) == true
      and (.chain.saved_snapshot_environment // "") == $env
      and ((.chain.fingerprint.torii_url // "") | type == "string" and length > 0)
      and (.chain.fingerprint.torii_url // null) == ($chain.torii_url // null)
      and (.chain.fingerprint.chain // null) == ($chain.chain // null)
      and (.chain.fingerprint.block_1_hash // null) == ($chain.block_1_hash // null)
      and (.nested_call_probe.latest_exists // false) == true
      and (.nested_call_probe.matches_current_chain // false) == true
      and (.nested_call_probe.supported // false) == true
      and (.signer.authority_derivable // false) == true
      and (.signer.account_exists // false) == true
      and (.signer.assets_query_available // false) == true
      and ((try ((.signer.fee_balance // "0") | tonumber) catch -1) > 0)
    ' "$preflight_snapshot_path" >/dev/null 2>&1; then
    issues+=("preflight report is not release-ready for current chain")
  elif [[ ! -s "$nested_probe_snapshot_path" ]]; then
    issues+=("missing current supported nested-call probe at $(soraswap_display_path "$nested_probe_snapshot_path")")
  elif ! jq -n -e \
    --arg env "$env" \
    --argjson chain "$chain_fingerprint_json" \
    --slurpfile preflight "$preflight_snapshot_path" \
    --slurpfile probe "$nested_probe_snapshot_path" \
    '
      (($probe[0].generated_at // "") | type == "string" and length > 0)
      and (($preflight[0].generated_at // "") | type == "string" and length > 0)
      and ($preflight[0].generated_at >= ($probe[0].generated_at // ""))
      and (($probe[0].environment // "") == $env)
      and ($probe[0].supported // false) == true
      and (($probe[0].chain_fingerprint.torii_url // "") | type == "string" and length > 0)
      and ($probe[0].chain_fingerprint.torii_url // null) == ($chain.torii_url // null)
      and ($probe[0].chain_fingerprint.chain // null) == ($chain.chain // null)
      and ($probe[0].chain_fingerprint.block_1_hash // null) == ($chain.block_1_hash // null)
    ' >/dev/null 2>&1; then
    issues+=("nested-call probe is missing current supported evidence or is newer than preflight")
  else
    ready_preflight_generated_at="$(jq -r '.generated_at' "$preflight_snapshot_path")"
  fi

  if [[ -n "$ready_preflight_generated_at" && -s "$deploy_snapshot_path" ]]; then
    deploy_generated_at="$(jq -r '.generated_at // empty' "$deploy_snapshot_path" 2>/dev/null || true)"
    if [[ -n "$deploy_generated_at" && "$deploy_generated_at" < "$ready_preflight_generated_at" ]]; then
      issues+=("deploy report is older than current ready preflight")
    fi
  fi

  if [[ -s "$contracts_snapshot_path" ]]; then
    contracts_generated_at="$(jq -r '.generated_at // empty' "$contracts_snapshot_path" 2>/dev/null || true)"
    if [[ -n "$contracts_generated_at" ]]; then
      if [[ -n "$ready_preflight_generated_at" && "$contracts_generated_at" < "$ready_preflight_generated_at" ]]; then
        issues+=("contracts snapshot is older than current ready preflight")
      elif [[ -s "$deploy_snapshot_path" ]]; then
        deploy_generated_at="$(jq -r '.generated_at // empty' "$deploy_snapshot_path" 2>/dev/null || true)"
        if [[ -n "$deploy_generated_at" && "$contracts_generated_at" < "$deploy_generated_at" ]]; then
          issues+=("contracts snapshot is older than current deploy report")
        fi
      fi
    fi
  fi

  if (( ${#issues[@]} == 0 )); then
    jq -cn --arg status completed --arg output "deploy snapshots are current for $env" \
      '{status: $status, output: $output}'
    return
  fi

  output="$(printf '%s\n' "${issues[@]}")"
  output="$(soraswap_redact_sensitive_text "$output")"
  jq -cn --arg status degraded --arg output "$output" '{status: $status, output: $output}'
}

# A canonical public observation alone is not a release fingerprint.
soraswap_genesis_network_id() {
  python3 -c '
import binascii, json, re, sys
row = json.load(sys.stdin)
if not isinstance(row, dict) or type(row.get("height")) is not int or row["height"] != 1:
    sys.exit("expected genesis block height 1")
observed = row.get("hash")
match = re.fullmatch(r"hash:([0-9A-F]{64})#([0-9A-F]{4})", observed) if isinstance(observed, str) else None
if (not match or int(match[1][-1], 16) & 1 == 0
        or binascii.crc_hqx(observed.split("#")[0].encode("ascii"), 65535) != int(match[2], 16)):
    sys.exit("invalid genesis block hash")
print(observed)'
}

# Only project block 1 into evidence after an exact NetworkId match.
soraswap_genesis_hash_hex() {
  local expected="$1" observed digest
  observed="$(soraswap_genesis_network_id)" || return 1
  if [[ "$observed" != "$expected" ]]; then
    echo "genesis block does not match the selected NetworkId" >&2
    return 1
  fi
  digest="${observed#hash:}"
  printf '%s\n' "${(L)${digest%%\#*}}"
}

current_chain_fingerprint_json() {
  local config="$1"
  local request_config="$config"
  local torii_base torii_base_report chain_id network_id block_hash response
  local attempt=1
  local attempts="${SORASWAP_CHAIN_FINGERPRINT_ATTEMPTS:-15}"
  local sleep_seconds="${SORASWAP_CHAIN_FINGERPRINT_SLEEP_SECS:-1}"

  soraswap_validate_torii_read_max_time || return 1
  soraswap_validate_poll_window "chain fingerprint" "$attempts" "$sleep_seconds" || return 1

  if [[ "$(public_env_for_config "$config" 2>/dev/null || true)" == testnet ]]; then
    soraswap_require_taira_client_config "$config" || return 1
    # Taira exposes block 1 publicly. Verify it before sending credentials.
    request_config=""
  fi
  torii_base="$(torii_base_from_config "$config")" || return 1
  torii_base_report="$(soraswap_redact_sensitive_text "$torii_base")"
  chain_id="$(config_chain_id_from_config "$config")" || return 1
  network_id="$(network_id_from_config "$config")" || return 1
  while (( attempt <= attempts )); do
    if response="$(soraswap_curl_for_config "$request_config" -fsS \
      --max-time "$SORASWAP_TORII_READ_MAX_TIME_SECS" \
      "$torii_base/v1/explorer/blocks/1" \
      2>/dev/null)"; then
      if block_hash="$(soraswap_genesis_hash_hex "$network_id" <<<"$response")" \
        && [[ -n "$block_hash" ]]; then
        break
      fi
    fi
    sleep "$sleep_seconds"
    attempt=$(( attempt + 1 ))
  done

  if [[ -z "${block_hash:-}" ]]; then
    echo "failed to fetch chain fingerprint from $torii_base_report/v1/explorer/blocks/1 after ${attempts} attempts" >&2
    return 1
  fi

  jq -cn \
    --arg torii_url "$torii_base_report" \
    --arg chain "$chain_id" \
    --arg block_1_hash "$block_hash" \
    '{
      torii_url: $torii_url,
      chain: $chain,
      block_1_hash: $block_1_hash
    }'
}

chain_snapshot_matches_json() {
  local snapshot_path="$1"
  local fingerprint_json="$2"
  local expected_env="${3:-}"
  local normalized_fingerprint_json

  if [[ ! -f "$snapshot_path" ]]; then
    return 1
  fi

  normalized_fingerprint_json="$(normalize_json_or_null "$fingerprint_json")" || return 1
  if [[ "$normalized_fingerprint_json" == "null" ]]; then
    return 1
  fi

  jq -e \
    --argjson current "$normalized_fingerprint_json" \
    --arg expected_env "$expected_env" \
    '((.generated_at // "") | type == "string" and length > 0)
      and ((.torii_url // "") | type == "string" and length > 0)
      and ((.chain // "") | type == "string" and length > 0)
      and ((.block_1_hash // "") | type == "string" and length > 0)
      and .torii_url == $current.torii_url
      and .chain == $current.chain
      and .block_1_hash == $current.block_1_hash
      and ($expected_env == "" or (.environment // "") == $expected_env)' \
    "$snapshot_path" >/dev/null
}

write_chain_fingerprint_snapshot() {
  local env="$1"
  local config="$2"
  local report_dir latest timestamp timestamped fingerprint_json snapshot_json

  report_dir="$(deployments_dir_for_env "$env")"
  latest="$(chain_snapshot_latest_path_for_env "$env")"
  timestamp="$(utc_timestamp)"
  timestamped="$report_dir/chain.${timestamp}.json"
  mkdir -p "$report_dir"

  if [[ -z "${SORASWAP_CHAIN_FINGERPRINT_JSON:-}" ]]; then
    SORASWAP_CHAIN_FINGERPRINT_JSON="$(current_chain_fingerprint_json "$config")"
  fi
  fingerprint_json="$SORASWAP_CHAIN_FINGERPRINT_JSON"
  snapshot_json="$(jq -cn \
    --arg generated_at "$timestamp" \
    --arg environment "$env" \
    --argjson fingerprint "$fingerprint_json" \
    '$fingerprint + {generated_at: $generated_at, environment: $environment}')"
  soraswap_write_json_report_pair "$snapshot_json" "$latest" "$timestamped"
}

archive_deployment_evidence_for_chain_reset() {
  local env="$1"
  local config="$2"
  local report_dir latest timestamp archive_dir block_hash entry_path base

  report_dir="$(deployments_dir_for_env "$env")"
  latest="$(chain_snapshot_latest_path_for_env "$env")"
  if [[ ! -f "$latest" ]]; then
    return 0
  fi

  if [[ -z "${SORASWAP_CHAIN_FINGERPRINT_JSON:-}" ]]; then
    SORASWAP_CHAIN_FINGERPRINT_JSON="$(current_chain_fingerprint_json "$config")"
  fi
  if chain_snapshot_matches_json "$latest" "$SORASWAP_CHAIN_FINGERPRINT_JSON" "$env"; then
    return 0
  fi

  timestamp="$(utc_timestamp)"
  block_hash="$(jq -r '.block_1_hash // "unknown-block-1"' <<<"$SORASWAP_CHAIN_FINGERPRINT_JSON")"
  archive_dir="$report_dir/archive/${timestamp}-${block_hash}"
  mkdir -p "$archive_dir"
  for entry_path in "$report_dir"/*; do
    if [[ ! -e "$entry_path" ]]; then
      continue
    fi
    base="$(basename "$entry_path")"
    if [[ "$base" == "archive" ]]; then
      continue
    fi
    mv "$entry_path" "$archive_dir/$base"
  done
  echo "archived stale deployment evidence to $(soraswap_display_path "$archive_dir")" >&2
}

prepare_env_chain_state() {
  local env="$1"
  local config="$2"
  local fingerprint_json

  if [[ "$env" == local && -n "${SORASWAP_CHAIN_FINGERPRINT_JSON:-}" ]]; then
    if ! fingerprint_json="$(strict_chain_fingerprint_json_or_null "$SORASWAP_CHAIN_FINGERPRINT_JSON")" \
      || [[ "$fingerprint_json" == "null" ]]; then
      echo "invalid SORASWAP_CHAIN_FINGERPRINT_JSON for ${env}; expected torii_url, chain, and block_1_hash" >&2
      return 1
    fi
  else
    if ! fingerprint_json="$(current_chain_fingerprint_json "$config")"; then
      echo "unable to derive chain fingerprint for ${env} from $(torii_base_from_config "$config")" >&2
      return 1
    fi
  fi
  SORASWAP_CHAIN_FINGERPRINT_JSON="$fingerprint_json"
  export SORASWAP_CHAIN_FINGERPRINT_JSON
  if [[ "$env" != "local" ]]; then
    archive_deployment_evidence_for_chain_reset "$env" "$config"
  fi
  write_chain_fingerprint_snapshot "$env" "$config"
}

config_chain_id_from_config() {
  local config="$1"
  local chain_override public_env

  chain_override="$(chain_id_override_for_config "$config")"
  if [[ -n "$chain_override" ]]; then
    printf '%s\n' "$chain_override"
    return 0
  fi
  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  case "$public_env" in
    testnet|production)
      config_chain_literal_from_config "$config"
      return 0
      ;;
  esac
  if [[ -n "${CHAIN:-}" ]]; then
    printf '%s\n' "$CHAIN"
    return 0
  fi
  config_chain_literal_from_config "$config"
}

network_id_from_config() {
  local config="$1"
  local metadata

  metadata="$(soraswap_inspect_client_config "$config" metadata)" || return 1
  jq -er '
    if ((.network_id // "") | type) == "string"
      and (.network_id | test("^hash:[0-9A-F]{64}#[0-9A-F]{4}$")) then
      .network_id
    else
      error("client config network_id is missing or non-canonical")
    end
  ' <<<"$metadata"
}

account_private_key_from_config() {
  local config="$1"
  if public_env_for_config "$config" >/dev/null 2>&1; then
    echo "public private keys must be consumed through a secure file-backed interface" >&2
    return 1
  fi
  account_toml_string_value "$config" private_key
}

account_chain_discriminant_from_config() {
  local config="$1"
  local metadata

  metadata="$(soraswap_inspect_client_config "$config" metadata)" || return 1
  jq -er '
    if .chain_discriminant == null then
      ""
    elif ((.chain_discriminant | type) == "number"
      and (.chain_discriminant | floor) == .chain_discriminant
      and .chain_discriminant > 0
      and .chain_discriminant <= 65535) then
      (.chain_discriminant | tostring)
    else
      error("account.chain_discriminant must be a TOML u16 integer")
    end
  ' <<<"$metadata"
}

chain_discriminant_for_env_config() {
  local env="${1:-testnet}"
  local config="${2:-}"
  local config_discriminant override

  case "$env" in
    testnet)
      if [[ -n "$config" && -f "$config" ]]; then
        config_discriminant="$(account_chain_discriminant_from_config "$config")" || return 1
        if [[ -n "$config_discriminant" ]]; then
          if [[ "$config_discriminant" != "$SORASWAP_TESTNET_CHAIN_DISCRIMINANT_DEFAULT" ]]; then
            echo "Taira account.chain_discriminant must be $SORASWAP_TESTNET_CHAIN_DISCRIMINANT_DEFAULT" >&2
            return 1
          fi
          echo "$SORASWAP_TESTNET_CHAIN_DISCRIMINANT_DEFAULT"
          return 0
        fi
      fi
      echo "$SORASWAP_TESTNET_CHAIN_DISCRIMINANT_DEFAULT"
      ;;
    production)
      if [[ -n "${SORASWAP_PRODUCTION_CHAIN_DISCRIMINANT:-}" ]]; then
        soraswap_canonical_account_discriminant "SORASWAP_PRODUCTION_CHAIN_DISCRIMINANT" "$SORASWAP_PRODUCTION_CHAIN_DISCRIMINANT"
        return $?
      fi
      if [[ -n "$config" && -f "$config" ]]; then
        config_discriminant="$(account_chain_discriminant_from_config "$config")" || return 1
        if [[ -n "$config_discriminant" ]]; then
          echo "$config_discriminant"
          return 0
        fi
      fi
      echo "production chain discriminant is required in [account].chain_discriminant or SORASWAP_PRODUCTION_CHAIN_DISCRIMINANT" >&2
      return 1
      ;;
    *)
      override="${SORASWAP_ADDRESS_NETWORK_PREFIX:-${SORASWAP_CHAIN_DISCRIMINANT:-}}"
      if [[ -n "$override" ]]; then
        soraswap_canonical_account_discriminant "local account chain discriminant" "$override" || return 1
      else
        config_discriminant=""
        if [[ -n "$config" && -f "$config" ]]; then
          config_discriminant="$(account_chain_discriminant_from_config "$config")" || return 1
        fi
        echo "${config_discriminant:-753}"
      fi
      ;;
  esac
}

deploy_report_latest_path_for_env() {
  local env="$1"
  echo "$(deployments_dir_for_env "$env")/deploy.latest.json"
}

deploy_report_failed_latest_path_for_env() {
  local env="$1"
  echo "$(deployments_dir_for_env "$env")/deploy.failed.latest.json"
}

deploy_report_failed_timestamped_path_for_env() {
  local env="$1"
  local timestamp="$2"
  echo "$(deployments_dir_for_env "$env")/deploy.failed.${timestamp}.json"
}

deploy_report_restore_previous_completed_latest() {
  local env="$1"
  local previous_json="${2:-null}"
  local latest previous_generated_at previous_timestamped

  if ! jq -e --arg env "$env" '
    type == "object"
    and (.status // "") == "completed"
    and (.environment // "") == $env
    and ((.generated_at // "") | type == "string" and length > 0)
  ' >/dev/null 2>&1 <<<"$previous_json"; then
    return 1
  fi

  latest="$(deploy_report_latest_path_for_env "$env")"
  previous_generated_at="$(jq -r '.generated_at' <<<"$previous_json")"
  previous_timestamped="$(deployments_dir_for_env "$env")/deploy.${previous_generated_at}.json"
  soraswap_write_json_file_atomic "$previous_json" "$latest" || return 1
  if [[ -n "$previous_generated_at" ]]; then
    soraswap_write_json_file_atomic "$previous_json" "$previous_timestamped" || return 1
  fi
}

deploy_report_preserve_failed_latest() {
  local env="$1"
  local previous_json="${2:-null}"
  local latest failed_latest failed_timestamped current_json generated_at

  latest="$(deploy_report_latest_path_for_env "$env")"
  [[ -s "$latest" ]] || return 1
  current_json="$(jq -c . "$latest" 2>/dev/null)" || return 1
  if ! jq -e '(.status // "") == "failed"' >/dev/null 2>&1 <<<"$current_json"; then
    return 1
  fi

  generated_at="$(jq -r '.generated_at // empty' <<<"$current_json" 2>/dev/null || true)"
  failed_latest="$(deploy_report_failed_latest_path_for_env "$env")"
  if [[ -n "$generated_at" ]]; then
    failed_timestamped="$(deploy_report_failed_timestamped_path_for_env "$env" "$generated_at")"
  else
    failed_timestamped=""
  fi
  soraswap_write_json_report_pair "$current_json" "$failed_latest" "$failed_timestamped" || return 1
  deploy_report_restore_previous_completed_latest "$env" "$previous_json" || true
}

deploy_report_mark_interrupted_if_running() {
  local env="$1"
  local latest timestamp generated_at timestamped interrupted_json

  latest="$(deploy_report_latest_path_for_env "$env")"
  if [[ ! -f "$latest" ]]; then
    return 0
  fi
  if ! jq -e '(.status // "") == "running"' "$latest" >/dev/null 2>&1; then
    return 0
  fi

  timestamp="$(utc_timestamp)"
  if ! interrupted_json="$(jq -c \
    --arg interrupted_at "$timestamp" \
    --arg observer_pid "$$" \
    '
      (.phases // {} | to_entries | map(select((.value.status // "") == "running")) | last | .key) as $phase
      | .status = "failed"
      | .finished_at = (now | floor)
      | .interrupted_at = $interrupted_at
      | .error = ({
        code: "interrupted",
        message: "previous deploy report was still running when a new deploy report started",
        observed_by_pid: ($observer_pid | tonumber)
      } + (if $phase == null then {} else {phase: $phase} end))
    ' "$latest" 2>/dev/null)"; then
    return 0
  fi

  soraswap_write_json_file_atomic "$interrupted_json" "$latest" || return 1
  generated_at="$(jq -r '.generated_at // empty' <<<"$interrupted_json" 2>/dev/null || true)"
  if [[ -n "$generated_at" ]]; then
    timestamped="$(deployments_dir_for_env "$env")/deploy.${generated_at}.json"
    if [[ -f "$timestamped" ]]; then
      soraswap_write_json_file_atomic "$interrupted_json" "$timestamped" || return 1
    fi
  fi
  echo "marked interrupted deploy report before starting a new one: $(soraswap_display_path "$latest")" >&2
}

deploy_report_update() {
  local env="$1"
  shift
  local latest timestamped tmp filter
  local -a jq_args

  latest="$(deploy_report_latest_path_for_env "$env")"
  timestamped="${SORASWAP_DEPLOY_REPORT_TIMESTAMPED:-}"
  tmp="$(mktemp "${latest}.XXXXXX")" || return 1
  jq_args=("$@")
  filter="${jq_args[-1]}"
  jq_args=("${jq_args[@]:0:${#jq_args[@]}-1}")
  if ! jq "${jq_args[@]}" "$filter" "$latest" > "$tmp"; then
    rm -f "$tmp"
    return 1
  fi
  if ! jq -e . "$tmp" >/dev/null 2>&1; then
    rm -f "$tmp"
    echo "refusing to publish invalid deploy report: $latest" >&2
    return 1
  fi
  if ! mv "$tmp" "$latest"; then
    rm -f "$tmp"
    return 1
  fi
  if [[ -n "$timestamped" ]]; then
    soraswap_write_json_file_atomic "$(cat "$latest")" "$timestamped" || return 1
  fi
}

deploy_report_init() {
  local env="$1"
  local config="$2"
  local report_dir latest timestamped timestamp report_json
  local chain_fingerprint_json

  report_dir="$(deployments_dir_for_env "$env")"
  latest="$(deploy_report_latest_path_for_env "$env")"
  timestamp="$(utc_timestamp)"
  timestamped="$report_dir/deploy.${timestamp}.json"
  mkdir -p "$report_dir"
  deploy_report_mark_interrupted_if_running "$env"
  SORASWAP_DEPLOY_REPORT_TIMESTAMPED="$timestamped"
  chain_fingerprint_json="$(chain_fingerprint_json_or_null)"
  report_json="$(jq -n \
    --arg generated_at "$timestamp" \
    --arg environment "$env" \
    --arg authority "${SORASWAP_AUTHORITY:-}" \
    --arg client_config "$(soraswap_display_path "$config")" \
    --arg torii_url "$(torii_base_from_config "$config")" \
    --arg pid "$$" \
    --argjson chain_fingerprint "$chain_fingerprint_json" \
    '{
      generated_at: $generated_at,
      environment: $environment,
      authority: $authority,
      client_config: $client_config,
      torii_url: $torii_url,
      chain_fingerprint: $chain_fingerprint,
      process: {
        pid: ($pid | tonumber)
      },
      status: "running",
      phases: {},
      contracts: {}
    }')"
  soraswap_write_json_report_pair "$report_json" "$latest" "$timestamped"
}

deploy_report_set_phase() {
  local env="$1"
  local phase="$2"
  local phase_status="$3"
  local detail_json="${4:-null}"

  deploy_report_update "$env" \
    --arg phase "$phase" \
    --arg status "$phase_status" \
    --argjson detail "$detail_json" \
    '.phases[$phase] = {
      status: $status,
      detail: (if $detail == null then null else $detail end),
      updated_at: now | floor
    }'
}

deploy_report_phase_failure_detail_json() {
  local config="$1"
  local exit_status="$2"
  local command_display="$3"
  local output_path="${4:-}"
  local output_tail=""
  local redacted_command
  local public_env=""
  local health_snapshot='null'
  local health_issues='[]'

  soraswap_require_nonnegative_integer_setting "deploy phase exit status" "$exit_status" || return 1
  redacted_command="$(soraswap_redact_sensitive_text "$command_display")"
  if [[ -n "$output_path" && -f "$output_path" ]]; then
    output_tail="$(tail -n 80 "$output_path" | soraswap_redact_sensitive_text)"
  fi

  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  if [[ -n "$public_env" ]]; then
    health_snapshot="$(soraswap_public_chain_health_snapshot_json "$config" 2>/dev/null || true)"
    if [[ -z "$health_snapshot" || "$health_snapshot" == "null" ]]; then
      health_snapshot='null'
      health_issues='["unable to sample public chain health"]'
    elif ! health_issues="$(soraswap_public_write_health_issues_json "$health_snapshot" 2>/dev/null)"; then
      health_issues='["unable to evaluate public chain health"]'
    fi
  fi

  jq -cn \
    --argjson exit_status "$exit_status" \
    --arg command "$redacted_command" \
    --arg output_tail "$output_tail" \
    --argjson public_write_health_snapshot "$health_snapshot" \
    --argjson public_write_health_issues "$health_issues" \
    '{
      exit_status: $exit_status,
      command: $command,
      output_tail: (if $output_tail == "" then null else $output_tail end),
      public_write_health: (
        if $public_write_health_snapshot == null and ($public_write_health_issues | length) == 0 then
          null
        else
          {
            snapshot: $public_write_health_snapshot,
            issues: $public_write_health_issues
          }
        end
      )
    }'
}

deploy_report_mark_running_phase_failed() {
  local env="$1"
  local config="${2:-}"
  local exit_status="${3:-1}"
  local message="${4:-deploy report stopped before completion}"
  local latest normalized_status detail_json failed_at redacted_message

  latest="$(deploy_report_latest_path_for_env "$env")"
  [[ -s "$latest" ]] || return 0
  if ! jq -e '((.phases // {} | to_entries | map(select((.value.status // "") == "running")) | length) > 0)' \
    "$latest" >/dev/null 2>&1; then
    return 0
  fi

  normalized_status="$exit_status"
  soraswap_require_nonnegative_integer_setting "deploy cleanup exit status" "$normalized_status" || normalized_status=1
  if (( normalized_status == 0 )); then
    normalized_status=1
  fi
  redacted_message="$(soraswap_redact_sensitive_text "$message")"
  failed_at="$(utc_timestamp)"
  if [[ -n "$config" ]]; then
    detail_json="$(deploy_report_phase_failure_detail_json "$config" "$normalized_status" "$redacted_message" 2>/dev/null \
      || jq -cn --argjson exit_status "$normalized_status" --arg command "$redacted_message" '{exit_status: $exit_status, command: $command}')"
  else
    detail_json="$(jq -cn --argjson exit_status "$normalized_status" --arg command "$redacted_message" '{exit_status: $exit_status, command: $command}')"
  fi

  deploy_report_update "$env" \
    --arg failed_at "$failed_at" \
    --arg message "$redacted_message" \
    --argjson exit_status "$normalized_status" \
    --argjson detail "$detail_json" \
    '
      (.phases // {} | to_entries | map(select((.value.status // "") == "running")) | last | .key) as $phase
      | if $phase == null then
          .
        else
          .phases[$phase] = ((.phases[$phase] // {}) + {
            status: "failed",
            detail: $detail,
            updated_at: (now | floor)
          })
        end
      | .failed_at = $failed_at
      | .error = ({
        code: (if ($exit_status == 129 or $exit_status == 130 or $exit_status == 143) then "interrupted" else "failed" end),
        message: $message,
        exit_status: $exit_status
      } + (if $phase == null then {} else {phase: $phase} end))
    '
}

deploy_report_run_phase_command() {
  local env="$1"
  local config="$2"
  local phase="$3"
  shift 3
  local output_path command_display command_status had_errexit=0
  local -a pipeline_status

  output_path="$(mktemp "${TMPDIR:-/tmp}/soraswap-${env}-${phase}.XXXXXX")" || return 1
  command_display="$*"
  [[ -o errexit ]] && had_errexit=1
  set +e
  "$@" 2>&1 | tee "$output_path"
  pipeline_status=("${pipestatus[@]}")
  if (( had_errexit == 1 )); then
    set -e
  else
    set +e
  fi
  command_status="${pipeline_status[1]:-1}"
  if (( command_status != 0 )); then
    local detail_json
    detail_json="$(deploy_report_phase_failure_detail_json "$config" "$command_status" "$command_display" "$output_path" 2>/dev/null || jq -cn --argjson exit_status "$command_status" '{exit_status: $exit_status}')"
    deploy_report_set_phase "$env" "$phase" failed "$detail_json" || true
    rm -f "$output_path"
    return "$command_status"
  fi
  rm -f "$output_path"
  return 0
}

deploy_report_set_contract() {
  local env="$1"
  local contract_key="$2"
  local contract_status="$3"
  local detail_json="${4:-null}"

  deploy_report_update "$env" \
    --arg contract_key "$contract_key" \
    --arg status "$contract_status" \
    --argjson detail "$detail_json" \
    '.contracts[$contract_key] = {
      status: $status,
      detail: (if $detail == null then null else $detail end),
      updated_at: now | floor
    }'
}

deploy_report_finish() {
  local env="$1"
  local report_status="$2"

  deploy_report_update "$env" \
    --arg status "$report_status" \
    '.status = $status | .finished_at = (now | floor)'
}

nested_call_probe_latest_path_for_env() {
  local env="$1"
  echo "$(deployments_dir_for_env "$env")/nested_call_probe.latest.json"
}

nested_call_probe_matches_current_chain() {
  local report_path="$1"
  local chain_fingerprint_json="${2:-null}"
  local expected_env="${3:-}"

  [[ -f "$report_path" ]] || return 1
  jq -e \
    --argjson chain "$chain_fingerprint_json" \
    --arg expected_env "$expected_env" \
    '
      ($chain != null)
      and ((.generated_at // "") | type == "string" and length > 0)
      and (
        ($expected_env == "")
        or (((.environment // "") | type == "string") and .environment == $expected_env)
      )
      and (.chain_fingerprint != null)
      and ((.chain_fingerprint.torii_url // "") | type == "string" and length > 0)
      and .chain_fingerprint.torii_url == $chain.torii_url
      and .chain_fingerprint.chain == $chain.chain
      and .chain_fingerprint.block_1_hash == $chain.block_1_hash
    ' \
    "$report_path" >/dev/null
}

extract_probe_tx_hash() {
  local output="${1:-}"
  local tx_hash

  tx_hash="$(LC_ALL=C sed -n 's/.* transaction \([0-9a-f]\{64\}\).*/\1/p' <<<"$output" | tail -n 1)"
  if [[ -n "$tx_hash" ]]; then
    printf '%s\n' "$tx_hash"
  fi
}

torii_json_endpoint_snapshot() {
  local config="$1"
  local url="$2"
  local tmp http_status body body_json

  tmp="$(mktemp "${TMPDIR:-/tmp}/soraswap_torii_json.XXXXXX")"
  http_status="$(soraswap_curl_for_config "$config" -sS \
    -H 'Accept: application/json' \
    --max-time "$SORASWAP_TORII_READ_MAX_TIME_SECS" \
    -o "$tmp" \
    -w '%{http_code}' \
    "$url" 2>/dev/null || true)"
  if [[ -z "$http_status" ]]; then
    http_status="000"
  fi
  body="$(cat "$tmp" 2>/dev/null || true)"
  rm -f "$tmp"

  if jq -e . >/dev/null 2>&1 <<<"$body"; then
    body_json="$(jq -c . <<<"$body")"
  else
    body_json='null'
  fi

  jq -cn \
    --arg url "$url" \
    --arg http_status "$http_status" \
    --argjson body "$body_json" \
    '{
      url: $url,
      http_status: $http_status,
      json_available: ($body != null),
      json: $body
    }'
}

torii_json_endpoint_snapshot_with_resolve() {
  local url="$1"
  local resolve_host="$2"
  local resolve_ip="$3"
  local resolve_port="${4:-443}"
  local display_url="${5:-$url}"
  local display_host="${6:-$resolve_host}"
  local tmp http_status body body_json

  tmp="$(mktemp "${TMPDIR:-/tmp}/soraswap_torii_json.XXXXXX")"
  http_status="$(soraswap_curl_for_config "" -sS \
    -H 'Accept: application/json' \
    --insecure \
    --resolve "$resolve_host:$resolve_port:$resolve_ip" \
    --max-time "$SORASWAP_TORII_READ_MAX_TIME_SECS" \
    -o "$tmp" \
    -w '%{http_code}' \
    "$url" 2>/dev/null || true)"
  if [[ -z "$http_status" ]]; then
    http_status="000"
  fi
  body="$(cat "$tmp" 2>/dev/null || true)"
  rm -f "$tmp"

  if jq -e . >/dev/null 2>&1 <<<"$body"; then
    body_json="$(jq -c . <<<"$body")"
  else
    body_json='null'
  fi

  jq -cn \
    --arg url "$display_url" \
    --arg host "$display_host" \
    --arg http_status "$http_status" \
    --argjson body "$body_json" \
    '{
      url: $url,
      host: $host,
      tls_verified: false,
      http_status: $http_status,
      json_available: ($body != null),
      json: $body
    }'
}

torii_json_endpoint_snapshot_with_display_url() {
  local url="$1"
  local display_url="$2"
  local tmp http_status body body_json

  tmp="$(mktemp "${TMPDIR:-/tmp}/soraswap_torii_json.XXXXXX")"
  http_status="$(soraswap_curl_for_config "" -sS \
    -H 'Accept: application/json' \
    --max-time "$SORASWAP_TORII_READ_MAX_TIME_SECS" \
    -o "$tmp" \
    -w '%{http_code}' \
    "$url" 2>/dev/null || true)"
  if [[ -z "$http_status" ]]; then
    http_status="000"
  fi
  body="$(cat "$tmp" 2>/dev/null || true)"
  rm -f "$tmp"

  if jq -e . >/dev/null 2>&1 <<<"$body"; then
    body_json="$(jq -c . <<<"$body")"
  else
    body_json='null'
  fi

  jq -cn \
    --arg url "$display_url" \
    --arg http_status "$http_status" \
    --argjson body "$body_json" \
    '{
      url: $url,
      http_status: $http_status,
      json_available: ($body != null),
      json: $body
    }'
}

soraswap_chain_health_snapshot_from_endpoint_snapshots_json() {
  local status_snapshot="$1"
  local sumeragi_snapshot="$2"
  local sumeragi_diagnostics_snapshot="$3"

  jq -cn \
    --argjson status_snapshot "$status_snapshot" \
    --argjson sumeragi_snapshot "$sumeragi_snapshot" \
    --argjson sumeragi_diagnostics_snapshot "$sumeragi_diagnostics_snapshot" \
    '
    {
      status: {
        url: $status_snapshot.url,
        tls_verified: (if ($status_snapshot | has("tls_verified")) then $status_snapshot.tls_verified else null end),
        http_status: $status_snapshot.http_status,
        json_available: $status_snapshot.json_available,
        summary: (
          if $status_snapshot.http_status != "200" or ($status_snapshot.json | type) != "object" then null else {
            blocks: $status_snapshot.json.blocks,
            peers: $status_snapshot.json.peers,
            queue_size: $status_snapshot.json.queue_size,
            queue_queued: $status_snapshot.json.queue_queued,
            queue_inflight: $status_snapshot.json.queue_inflight,
            time_since_last_block_ms: $status_snapshot.json.time_since_last_block_ms,
            time_since_last_non_empty_block_ms: $status_snapshot.json.time_since_last_non_empty_block_ms,
            last_block_committed_at_ms: $status_snapshot.json.last_block_committed_at_ms,
            view_changes: $status_snapshot.json.view_changes,
            teu_backlog_total: (([$status_snapshot.json.teu_dataspace_backlog[]?.backlog] | add) // 0)
          } end
        )
      },
      sumeragi: {
        url: $sumeragi_snapshot.url,
        tls_verified: (if ($sumeragi_snapshot | has("tls_verified")) then $sumeragi_snapshot.tls_verified else null end),
        http_status: $sumeragi_snapshot.http_status,
        json_available: $sumeragi_snapshot.json_available,
        summary: (
          if $sumeragi_snapshot.http_status != "200" or ($sumeragi_snapshot.json | type) != "object" then null else {
            protocol_version: $sumeragi_snapshot.json.protocol_version,
            height: $sumeragi_snapshot.json.height,
            view: $sumeragi_snapshot.json.view,
            stage: $sumeragi_snapshot.json.stage,
            committed_height: $sumeragi_snapshot.json.committed_height,
            applied_height: $sumeragi_snapshot.json.applied_height,
            awaiting: $sumeragi_snapshot.json.awaiting,
            abstaining: $sumeragi_snapshot.json.abstaining,
            unanchored: $sumeragi_snapshot.json.unanchored,
            halted: $sumeragi_snapshot.json.halted,
            pending_apply: $sumeragi_snapshot.json.footprint.pending_apply
          } end
        )
      },
      sumeragi_diagnostics: {
        url: $sumeragi_diagnostics_snapshot.url,
        tls_verified: (if ($sumeragi_diagnostics_snapshot | has("tls_verified")) then $sumeragi_diagnostics_snapshot.tls_verified else null end),
        http_status: $sumeragi_diagnostics_snapshot.http_status,
        json_available: $sumeragi_diagnostics_snapshot.json_available,
        summary: (
          if $sumeragi_diagnostics_snapshot.http_status != "200" or ($sumeragi_diagnostics_snapshot.json | type) != "object" then null else {
            tx_queue_depth: $sumeragi_diagnostics_snapshot.json.tx_queue_depth,
            tx_queue_capacity: $sumeragi_diagnostics_snapshot.json.tx_queue_capacity,
            tx_queue_retained_bytes: $sumeragi_diagnostics_snapshot.json.tx_queue_retained_bytes,
            tx_queue_max_retained_bytes: $sumeragi_diagnostics_snapshot.json.tx_queue_max_retained_bytes,
            tx_queue_saturated: $sumeragi_diagnostics_snapshot.json.tx_queue_saturated,
            tx_queue_saturated_by_count: $sumeragi_diagnostics_snapshot.json.tx_queue_saturated_by_count,
            tx_queue_saturated_by_bytes: $sumeragi_diagnostics_snapshot.json.tx_queue_saturated_by_bytes,
            tx_queue_saturated_by_age: $sumeragi_diagnostics_snapshot.json.tx_queue_saturated_by_age,
            tx_queue_oldest_queued_age_ms: $sumeragi_diagnostics_snapshot.json.tx_queue_oldest_queued_age_ms
          } end
        )
      }
    }'
}

soraswap_consensus_endpoint_snapshot() {
  local config="$1" torii_base="$2" operation="$3" body http_status
  if body="$(soraswap_operator_cli_json "$config" ops sumeragi "$operation")"; then
    http_status=200
  else
    http_status=000
    body=null
  fi
  jq -cn --arg url "$torii_base/v1/sumeragi/$operation" --arg http_status "$http_status" \
    --argjson body "$body" '{url: $url, http_status: $http_status, json_available: ($body != null), json: $body}'
}

soraswap_public_chain_health_snapshot_json() {
  local config="$1"
  local torii_base status_snapshot sumeragi_snapshot sumeragi_diagnostics_snapshot

  torii_base="$(torii_base_from_config "$config")"
  status_snapshot="$(torii_json_endpoint_snapshot "$config" "$torii_base/status")"
  sumeragi_snapshot="$(soraswap_consensus_endpoint_snapshot "$config" "$torii_base" status)"
  sumeragi_diagnostics_snapshot="$(soraswap_consensus_endpoint_snapshot "$config" "$torii_base" diagnostics)"
  soraswap_chain_health_snapshot_from_endpoint_snapshots_json "$status_snapshot" "$sumeragi_snapshot" "$sumeragi_diagnostics_snapshot"
}

soraswap_taira_direct_validator_health_json() {
  local dns_records_path="${1:-${SORASWAP_TAIRA_DNS_RECORDS_JSON:-$SORASWAP_IROHA_ROOT/configs/soranexus/taira/dns_records.json}}"
  local records_json validators_json host ip status_snapshot sumeragi_snapshot sumeragi_diagnostics_snapshot health_json validator_json validator_index validator_label

  if [[ ! -s "$dns_records_path" ]]; then
    jq -cn '{available: false, reason: "dns_records_json_missing", validator_count: 0, validators: []}'
    return 0
  fi

  if ! records_json="$(jq -c '
    [(.records // [])[]?
      | select((.type // "") == "A")
      | select((.name // "") | test("^taira-validator-[0-9]+\\.sora\\.org$"))
      | select((.value // "") | type == "string" and length > 0)
      | {host: .name, ip: .value}]
    | sort_by(.host)
    | unique_by(.host)
  ' "$dns_records_path" 2>/dev/null)"; then
    jq -cn '{available: false, reason: "dns_records_json_invalid", validator_count: 0, validators: []}'
    return 0
  fi

  if [[ "$(jq -r 'length' <<<"$records_json" 2>/dev/null || echo 0)" == "0" ]]; then
    jq -cn '{available: false, reason: "no_validator_records", validator_count: 0, validators: []}'
    return 0
  fi

  validators_json='[]'
  validator_index=1
  while IFS=$'\t' read -r host ip; do
    [[ -n "$host" && -n "$ip" ]] || continue
    validator_label="direct-validator-$validator_index"
    status_snapshot="$(torii_json_endpoint_snapshot_with_resolve "https://$host/status" "$host" "$ip" 443 "$validator_label/status" "[redacted-host]")"
    sumeragi_snapshot="$(torii_json_endpoint_snapshot_with_resolve "https://$host/v1/sumeragi/status" "$host" "$ip" 443 "$validator_label/v1/sumeragi/status" "[redacted-host]")"
    sumeragi_diagnostics_snapshot="$(torii_json_endpoint_snapshot_with_resolve "https://$host/v1/sumeragi/diagnostics" "$host" "$ip" 443 "$validator_label/v1/sumeragi/diagnostics" "[redacted-host]")"
    health_json="$(soraswap_chain_health_snapshot_from_endpoint_snapshots_json "$status_snapshot" "$sumeragi_snapshot" "$sumeragi_diagnostics_snapshot")"
    validator_json="$(jq -cn \
      --arg host "$validator_label" \
      --argjson source_index "$validator_index" \
      --argjson health "$health_json" \
      '{host: $host, source_index: $source_index, health: $health}')"
    validators_json="$(jq -c --argjson validator "$validator_json" '. + [$validator]' <<<"$validators_json")"
    (( validator_index += 1 ))
  done < <(jq -r '.[] | [.host, .ip] | @tsv' <<<"$records_json")

  jq -cn \
    --argjson validators "$validators_json" \
    '{
      available: true,
      source: "sibling_iroha_dns_records",
      validator_count: ($validators | length),
      validators: $validators
    }'
}

soraswap_taira_direct_torii_port_health_json() {
  local torii_host="${1:-${SORASWAP_TAIRA_DIRECT_TORII_HOST:-}}"
  local torii_ports="${2:-${SORASWAP_TAIRA_DIRECT_TORII_PORTS:-}}"
  local validators_json port status_snapshot sumeragi_snapshot sumeragi_diagnostics_snapshot health_json validator_json

  if [[ -z "$torii_host" ]]; then
    jq -cn '{available: false, reason: "direct_torii_host_missing", validator_count: 0, validators: []}'
    return 0
  fi
  if [[ -z "$torii_ports" ]]; then
    jq -cn '{available: false, reason: "direct_torii_ports_missing", validator_count: 0, validators: []}'
    return 0
  fi

  validators_json='[]'
  for port in ${(s:,:)torii_ports}; do
    port="${port//[[:space:]]/}"
    [[ -n "$port" ]] || continue
    if [[ "$port" != <-> ]]; then
      jq -cn --arg port "$port" '{available: false, reason: "invalid_direct_torii_port", invalid_port: $port, validator_count: 0, validators: []}'
      return 0
    fi
    status_snapshot="$(torii_json_endpoint_snapshot_with_display_url "http://$torii_host:$port/status" "direct-torii-port-$port/status")"
    sumeragi_snapshot="$(torii_json_endpoint_snapshot_with_display_url "http://$torii_host:$port/v1/sumeragi/status" "direct-torii-port-$port/v1/sumeragi/status")"
    sumeragi_diagnostics_snapshot="$(torii_json_endpoint_snapshot_with_display_url "http://$torii_host:$port/v1/sumeragi/diagnostics" "direct-torii-port-$port/v1/sumeragi/diagnostics")"
    health_json="$(soraswap_chain_health_snapshot_from_endpoint_snapshots_json "$status_snapshot" "$sumeragi_snapshot" "$sumeragi_diagnostics_snapshot")"
    validator_json="$(jq -cn \
      --arg host "port-$port" \
      --argjson port "$port" \
      --argjson health "$health_json" \
      '{host: $host, port: $port, health: $health}')"
    validators_json="$(jq -c --argjson validator "$validator_json" '. + [$validator]' <<<"$validators_json")"
  done

  jq -cn \
    --argjson validators "$validators_json" \
    '{
      available: true,
      source: "direct_torii_ports",
      host: "[redacted-host]",
      validator_count: ($validators | length),
      validators: $validators
    }'
}

soraswap_direct_validator_health_summary_text_from_json() {
  local direct_health_json="$1"

  jq -r '
    def value($v): if $v == null then "unknown" else ($v | tostring) end;
    (.validators // [])[]?
    | (.host // "unknown") as $host
    | (.health.status // {}) as $status
    | (.health.sumeragi // {}) as $sumeragi
    | (.health.sumeragi_diagnostics // {}) as $diagnostics
    | ($sumeragi.summary // {}) as $summary
    | ($diagnostics.summary // {}) as $diagnostics_summary
    | if $sumeragi.http_status != "200" or $diagnostics.http_status != "200" then
        "direct-validator \($host): status_http=\(value($status.http_status)) blocks=\(value($status.summary.blocks)) queue=\(value($status.summary.queue_size)) sumeragi_http=\(value($sumeragi.http_status)) diagnostics_http=\(value($diagnostics.http_status))"
      else
        "direct-validator \($host): status_http=\(value($status.http_status)) sumeragi_http=\(value($sumeragi.http_status)) diagnostics_http=\(value($diagnostics.http_status)) height=\(value($summary.height)) last_committed=\(value($summary.committed_height)) stage=\(value($summary.stage)) applied=\(value($summary.applied_height)) pending_apply=\(value($summary.pending_apply)) awaiting=\(value($summary.awaiting)) abstaining=\(value($summary.abstaining)) unanchored=\(value($summary.unanchored)) halted=\($summary.halted.reason // "none") tx_queue_depth=\(value($diagnostics_summary.tx_queue_depth)) saturated=\(value($diagnostics_summary.tx_queue_saturated)) saturated_by_age=\(value($diagnostics_summary.tx_queue_saturated_by_age)) oldest_queued_age_ms=\(value($diagnostics_summary.tx_queue_oldest_queued_age_ms))"
      end
  ' <<<"$direct_health_json"
}

soraswap_direct_validator_health_diagnosis_text_from_json() {
  local direct_health_json="$1"
  local age_max_ms="${2:-$SORASWAP_PUBLIC_WRITE_HEALTH_AGE_MAX_MS}"

  soraswap_require_nonnegative_integer_setting "direct-validator age-saturation threshold" "$age_max_ms" || return 1

  jq -r --argjson age_max_ms "$age_max_ms" '
    def num($v):
      if $v == null then null else ($v | tonumber? // null) end;
    def bool($v):
      $v == true or (($v | tostring | ascii_downcase) == "true");

    (.validators // []) as $validators
    | [ $validators[]?
        | select(((.health.status.http_status // "") | tostring) == "200")
        | select(.health.status.json_available == true)
        | select(((.health.sumeragi.http_status // "") | tostring) == "200")
        | select(.health.sumeragi.json_available == true)
        | select(((.health.sumeragi_diagnostics.http_status // "") | tostring) == "200")
        | select(.health.sumeragi_diagnostics.json_available == true)
      ] as $ready
    | [ $ready[]?
        | {
            status: (.health.sumeragi.summary // {}),
            diagnostics: (.health.sumeragi_diagnostics.summary // {})
          }
      ] as $summaries
    | ($validators | length) as $validator_count
    | ($ready | length) as $ready_count
    | [ $summaries[]?
        | select(
            ((num(.diagnostics.tx_queue_depth) // 0) > 0)
            or bool(.diagnostics.tx_queue_saturated)
            or bool(.diagnostics.tx_queue_saturated_by_age)
          )
      ] as $queued
    | [ $summaries[]?
        | select(
            bool(.diagnostics.tx_queue_saturated_by_age)
            and (
              ($age_max_ms == 0)
              or ((num(.diagnostics.tx_queue_oldest_queued_age_ms) // 0) >= $age_max_ms)
            )
          )
      ] as $age_saturated
    | [ $summaries[]?
        | select(.status.awaiting == true or .status.abstaining == true or .status.unanchored == true)
      ] as $liveness_blocked
    | [ $summaries[]?
        | select(.status.halted != null)
      ] as $restart_required
    | if (
        $validator_count > 0
        and $ready_count == $validator_count
        and (
          ($queued | length) > 0
          or ($age_saturated | length) > 0
          or ($liveness_blocked | length) > 0
          or ($restart_required | length) > 0
        )
      ) then
        "direct-validator diagnosis: sampled validators report \($liveness_blocked | length) liveness-blocked peer(s), \($queued | length) queued/saturated peer(s), \($age_saturated | length) age-saturated peer(s), and \($restart_required | length) restart-required peer(s); pause SoraSwap signed writes and use the Taira operator finality recovery runbook before retrying release evidence"
      else
        empty
      end
  ' <<<"$direct_health_json"
}

soraswap_public_chain_health_summary_text_from_json() {
  local health_json="$1"

  jq -r '
    def value($v): if $v == null then "unknown" else ($v | tostring) end;
    (.status.summary // {}) as $status
    | (.sumeragi.summary // {}) as $sumeragi
    | (.sumeragi_diagnostics.summary // {}) as $diagnostics
    | "blocks=\(value($status.blocks)) sumeragi_height=\(value($sumeragi.height)) last_committed=\(value($sumeragi.committed_height)) queue=\(value($status.queue_size)) tx_queue_depth=\(value($diagnostics.tx_queue_depth)) tx_queue_saturated=\(value($diagnostics.tx_queue_saturated)) saturated_by_age=\(value($diagnostics.tx_queue_saturated_by_age)) oldest_queued_age_ms=\(value($diagnostics.tx_queue_oldest_queued_age_ms)) time_since_last_block_ms=\(value($status.time_since_last_block_ms)) stage=\(value($sumeragi.stage)) applied=\(value($sumeragi.applied_height)) pending_apply=\(value($sumeragi.pending_apply)) awaiting=\(value($sumeragi.awaiting)) abstaining=\(value($sumeragi.abstaining)) unanchored=\(value($sumeragi.unanchored)) halted=\($sumeragi.halted.reason // "none")"
  ' <<<"$health_json"
}

soraswap_public_chain_queued_stall_detected() {
  local health_json="$1"
  local max_stall_ms="$2"

  if [[ -z "$health_json" || "$health_json" == "null" ]]; then
    return 1
  fi
  soraswap_require_nonnegative_integer_setting "queued-write stall threshold" "$max_stall_ms" || return 2
  if (( max_stall_ms <= 0 )); then
    return 1
  fi

  jq -e --argjson max_stall_ms "$max_stall_ms" '
    def num($v): ($v | tonumber? // 0);
    def bool($v): if $v == true then true else false end;
    (.status.summary // {}) as $status
    | (.sumeragi_diagnostics.summary // {}) as $diagnostics
    | ($diagnostics.tx_queue_oldest_queued_age_ms // null) as $oldest_queued_age_ms
    | (num($status.queue_size) > 0
        or bool($diagnostics.tx_queue_saturated)
        or bool($diagnostics.tx_queue_saturated_by_age)) as $has_queued_or_saturated_write
    | (num($oldest_queued_age_ms) >= $max_stall_ms
        or ($oldest_queued_age_ms == null and num($status.time_since_last_block_ms) >= $max_stall_ms)
        or ($oldest_queued_age_ms == null and bool($diagnostics.tx_queue_saturated_by_age))) as $stale
    | $has_queued_or_saturated_write and $stale
  ' >/dev/null <<<"$health_json"
}

soraswap_public_write_health_issues_json() {
  local health_json="$1"
  local queue_max="${2:-$SORASWAP_PUBLIC_WRITE_HEALTH_QUEUE_MAX}"
  local age_max_ms="${3:-$SORASWAP_PUBLIC_WRITE_HEALTH_AGE_MAX_MS}"

  if [[ -z "$health_json" || "$health_json" == "null" ]]; then
    printf '%s\n' '["public chain health snapshot is empty"]'
    return 0
  fi

  jq -c \
    --argjson queue_max "$queue_max" \
    --argjson age_max_ms "$age_max_ms" \
    '
      def num($v):
        if ($v | type) == "number" then $v else null end;
      def bool($v):
        $v == true;

      (.status.summary // {}) as $status
      | (.sumeragi.summary // {}) as $sumeragi
      | (.sumeragi_diagnostics.summary // {}) as $diagnostics
      | (num($status.blocks)) as $blocks
      | (num($sumeragi.height)) as $height
      | (num($sumeragi.committed_height)) as $committed_height
      | (num($status.queue_size)) as $queue_size
      | (num($status.queue_queued)) as $queue_queued
      | (num($status.queue_inflight)) as $queue_inflight
      | (num($status.time_since_last_block_ms)) as $time_since_last_block_ms
      | (num($diagnostics.tx_queue_depth)) as $diagnostics_queue_depth
      | (num($diagnostics.tx_queue_oldest_queued_age_ms)) as $oldest_queued_age_ms
      | (bool($diagnostics.tx_queue_saturated) or bool($diagnostics.tx_queue_saturated_by_age)) as $queue_saturated
      | (
          ($queue_size != null and $queue_size > 0)
          or ($queue_queued != null and $queue_queued > 0)
          or ($queue_inflight != null and $queue_inflight > 0)
          or ($diagnostics_queue_depth != null and $diagnostics_queue_depth > 0)
          or $queue_saturated
        ) as $queue_pressure
      | ($sumeragi.awaiting == true or $sumeragi.abstaining == true or $sumeragi.unanchored == true) as $liveness_blocked
      | ($sumeragi.halted != null) as $restart_required
      | (($sumeragi.pending_apply // 0) > 0 or ($sumeragi.applied_height < $committed_height)) as $pending_apply
      | [
          if ((.status.http_status // "") != "200") then
            "status endpoint returned HTTP \(.status.http_status // "unknown")"
          else empty end,
          if ((.sumeragi.http_status // "") != "200") then
            "sumeragi endpoint returned HTTP \(.sumeragi.http_status // "unknown")"
          else empty end,
          if ((.sumeragi_diagnostics.http_status // "") != "200") then
            "sumeragi diagnostics endpoint returned HTTP \(.sumeragi_diagnostics.http_status // "unknown")"
          else empty end,
          if (.status.json_available != true) then
            "status endpoint did not return JSON"
          else empty end,
          if (.sumeragi.json_available != true) then
            "sumeragi endpoint did not return JSON"
          else empty end,
          if (.sumeragi_diagnostics.json_available != true) then
            "sumeragi diagnostics endpoint did not return JSON"
          else empty end,
          if (num($sumeragi.protocol_version)) != 1 then
            "sumeragi protocol_version is \($sumeragi.protocol_version // "missing"); expected 1"
          else empty end,
          if $blocks == null then
            "status summary is missing committed block height"
          elif $blocks < 1 then
            "status blocks is \($blocks); public Torii status is not reporting committed blocks"
          else empty end,
          if $height == null then
            "sumeragi status is missing height"
          elif $height < 1 then
            "sumeragi height is \($height)"
          else empty end,
          if $committed_height == null then
            "sumeragi status is missing committed_height"
          elif $committed_height < 1 then
            "sumeragi committed_height is \($committed_height)"
          else empty end,
          if $blocks != null and $committed_height != null and $blocks != $committed_height then
            "status blocks \($blocks) does not match sumeragi committed_height \($committed_height)"
          else empty end,
          if ($sumeragi | ((.applied_height | type) != "number" or (.pending_apply | type) != "number"
              or (.stage | type) != "number" or .stage < 0 or .stage > 2
              or (.awaiting | type) != "boolean" or (.abstaining | type) != "boolean"
              or (.unanchored | type) != "boolean")) then
            "sumeragi status is missing current application or signing state"
          else empty end,
          if $restart_required then
            "sumeragi halted: \($sumeragi.halted.reason // "unknown")"
          else empty end,
          if $liveness_blocked then
            "sumeragi is awaiting configuration, abstaining, or unanchored"
          else empty end,
          if $time_since_last_block_ms != null
              and ($age_max_ms == 0 or $time_since_last_block_ms >= $age_max_ms)
              and (
                ($blocks == null or $blocks < 1)
                or $queue_pressure
                or $restart_required
                or $liveness_blocked
                or $pending_apply
              ) then
            "latest committed block is stale at \($time_since_last_block_ms)ms, at or above SORASWAP_PUBLIC_WRITE_HEALTH_AGE_MAX_MS=\($age_max_ms)"
          else empty end,
          if $queue_size != null and $queue_size > $queue_max then
            "transaction queue size \($queue_size) exceeds SORASWAP_PUBLIC_WRITE_HEALTH_QUEUE_MAX=\($queue_max)"
          else empty end,
          if $diagnostics_queue_depth == null then
            "sumeragi diagnostics is missing tx_queue_depth"
          elif $diagnostics_queue_depth > $queue_max then
            "sumeragi transaction queue depth \($diagnostics_queue_depth) exceeds SORASWAP_PUBLIC_WRITE_HEALTH_QUEUE_MAX=\($queue_max)"
          else empty end,
          if bool($diagnostics.tx_queue_saturated) then
            "transaction queue is saturated"
          else empty end,
          if bool($diagnostics.tx_queue_saturated_by_age) and ($age_max_ms == 0 or ($oldest_queued_age_ms != null and $oldest_queued_age_ms >= $age_max_ms)) then
            "transaction queue is age-saturated with oldest queued age \($oldest_queued_age_ms // "unknown")ms, at or above SORASWAP_PUBLIC_WRITE_HEALTH_AGE_MAX_MS=\($age_max_ms)"
          elif bool($diagnostics.tx_queue_saturated_by_age) and $oldest_queued_age_ms == null then
            "transaction queue is age-saturated and oldest queued age is unavailable"
          else empty end
        ]
    ' <<<"$health_json"
}

soraswap_require_public_write_health_ready() {
  local public_env="$1"
  local config="$2"
  local label="${3:-public mutation}"
  local health_snapshot issues_json issue_count health_summary
  local retry_count="$SORASWAP_PUBLIC_WRITE_HEALTH_RETRY_COUNT"
  local retry_delay_secs="$SORASWAP_PUBLIC_WRITE_HEALTH_RETRY_DELAY_SECS"
  local attempt=0 last_failure="degraded"

  soraswap_validate_torii_read_max_time || return 1
  soraswap_validate_public_write_health_settings || return 1

  while (( attempt <= retry_count )); do
    health_snapshot="$(soraswap_public_chain_health_snapshot_json "$config" 2>/dev/null || true)"
    if [[ -z "$health_snapshot" || "$health_snapshot" == "null" ]]; then
      last_failure="sample"
    elif ! issues_json="$(soraswap_public_write_health_issues_json "$health_snapshot")"; then
      last_failure="evaluate"
    else
      issue_count="$(jq -r 'length' <<<"$issues_json" 2>/dev/null || echo 1)"
      if [[ -z "$issue_count" || "$issue_count" != <-> ]]; then
        issue_count=1
      fi
      if (( issue_count == 0 )); then
        return 0
      fi
      last_failure="degraded"
    fi

    if (( attempt < retry_count )); then
      sleep "$retry_delay_secs"
    fi
    attempt=$(( attempt + 1 ))
  done

  case "$last_failure" in
    sample)
      echo "$label blocked: unable to sample public $public_env chain health after $(( retry_count + 1 )) attempt(s)" >&2
      return 75
      ;;
    evaluate)
      echo "$label blocked: unable to evaluate public $public_env chain health after $(( retry_count + 1 )) attempt(s)" >&2
      return 75
      ;;
    *)
      ;;
  esac

  if [[ -n "$issues_json" ]]; then
    echo "$label blocked: public $public_env write health is degraded" >&2
    jq -r '.[] | "  - " + .' <<<"$issues_json" | soraswap_redact_sensitive_text >&2
    health_summary="$(soraswap_public_chain_health_summary_text_from_json "$health_snapshot" 2>/dev/null || true)"
    if [[ -n "$health_summary" ]]; then
      echo "  health: $(soraswap_redact_sensitive_text "$health_summary")" >&2
    fi
    return 75
  fi

  echo "$label blocked: public $public_env write health is degraded" >&2
  return 75
}

soraswap_require_public_write_health_ready_for_config() {
  local config="$1"
  local label="${2:-public mutation}"
  local public_env

  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  [[ -z "$public_env" ]] && return 0

  soraswap_require_public_write_health_ready "$public_env" "$config" "$label"
}

soraswap_require_public_submit_health_ready_for_config() {
  local config="$1"
  local label="${2:-public mutation submit}"
  local public_env

  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  [[ -z "$public_env" ]] && return 0

  soraswap_validate_public_write_health_settings || return 1
  (
    export SORASWAP_PUBLIC_WRITE_HEALTH_RETRY_COUNT="$SORASWAP_PUBLIC_SUBMIT_HEALTH_RETRY_COUNT"
    export SORASWAP_PUBLIC_WRITE_HEALTH_RETRY_DELAY_SECS="$SORASWAP_PUBLIC_SUBMIT_HEALTH_RETRY_DELAY_SECS"
    soraswap_require_public_write_health_ready "$public_env" "$config" "$label"
  )
}

soraswap_print_public_write_health_wait_context() {
  local config="$1"
  local label="${2:-public transaction wait}"
  local public_env health_snapshot issues_json issue_count health_summary

  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  [[ -z "$public_env" ]] && return 0

  health_snapshot="$(soraswap_public_chain_health_snapshot_json "$config" 2>/dev/null || true)"
  if [[ -z "$health_snapshot" || "$health_snapshot" == "null" ]]; then
    echo "$label health at timeout: unable to sample public $public_env write health" >&2
    return 0
  fi

  if ! issues_json="$(soraswap_public_write_health_issues_json "$health_snapshot" 2>/dev/null)"; then
    echo "$label health at timeout: unable to evaluate public $public_env write health" >&2
    return 0
  fi

  issue_count="$(jq -r 'length' <<<"$issues_json" 2>/dev/null || echo 1)"
  if [[ -z "$issue_count" || "$issue_count" != <-> ]]; then
    issue_count=1
  fi

  if (( issue_count > 0 )); then
    echo "$label health at timeout: public $public_env write health is degraded" >&2
    jq -r '.[] | "  - " + .' <<<"$issues_json" | soraswap_redact_sensitive_text >&2
  else
    echo "$label health at timeout: public $public_env write health is ready" >&2
  fi

  health_summary="$(soraswap_public_chain_health_summary_text_from_json "$health_snapshot" 2>/dev/null || true)"
  if [[ -n "$health_summary" ]]; then
    echo "  health: $(soraswap_redact_sensitive_text "$health_summary")" >&2
  fi
}

nested_call_probe_health_snapshot_json() {
  soraswap_public_chain_health_snapshot_json "$1"
}

nested_call_probe_health_summary_text() {
  local report_path="$1"

  [[ -s "$report_path" ]] || return 1
  jq -r '
    def field($object; $key):
      if (($object // {}) | has($key)) then $object[$key] else "unknown" end;
    .health_snapshot.sumeragi.summary? as $status
    | .health_snapshot.sumeragi_diagnostics.summary? as $diagnostics
    | if $status == null or $diagnostics == null then empty else
        "height=\($status.height // "unknown") last_committed=\($status.committed_height // "unknown") queue_depth=\($diagnostics.tx_queue_depth // "unknown") saturated=\(field($diagnostics; "tx_queue_saturated")) saturated_by_age=\(field($diagnostics; "tx_queue_saturated_by_age")) halted=\($status.halted.reason // "none")"
      end
  ' "$report_path"
}

write_nested_call_probe_failure_report() {
  local env="$1"
  local config="$2"
  local timestamp="$3"
  local latest_report="$4"
  local timestamped_report="$5"
  local chain_fingerprint_json="$6"
  local compiler_bin="$7"
  local probe_dir="$8"
  local stage="$9"
  local output="${10:-}"
  local summary blocked_reason health_snapshot_json report_json redacted_output

  summary="nested-call runtime probe failed during $stage"
  blocked_reason="public runtime probe could not complete $stage; see stages.$stage.output"
  redacted_output="$(soraswap_redact_sensitive_text "$output")"
  health_snapshot_json="$(nested_call_probe_health_snapshot_json "$config")"
  report_json="$(jq -n \
    --arg generated_at "$timestamp" \
    --arg environment "$env" \
    --arg authority "${SORASWAP_AUTHORITY:-}" \
    --arg client_config "$(soraswap_display_path "$config")" \
    --arg torii_url "$(torii_base_from_config "$config")" \
    --arg compiler_bin "$(soraswap_display_path "$compiler_bin")" \
    --arg probe_dir "$(soraswap_display_path "$probe_dir")" \
    --arg summary "$summary" \
    --arg blocked_reason "$blocked_reason" \
    --arg stage "$stage" \
    --arg output "$redacted_output" \
    --argjson chain_fingerprint "$chain_fingerprint_json" \
    --argjson health_snapshot "$health_snapshot_json" \
    '{
      generated_at: $generated_at,
      environment: $environment,
      authority: $authority,
      client_config: $client_config,
      torii_url: $torii_url,
      chain_fingerprint: $chain_fingerprint,
      state_bytes_roundtrip_supported: false,
      nested_call_supported: false,
      nested_asset_ops_supported: false,
      supported: false,
      summary: $summary,
      blocked_reason: $blocked_reason,
      health_snapshot: $health_snapshot,
      compiler_bin: $compiler_bin,
      probe_dir: $probe_dir,
      contracts: {},
      stages: {
        ($stage): {
          status: "failed",
          output: $output
        }
      }
    }')"

  soraswap_write_json_report_pair "$report_json" "$latest_report" "$timestamped_report" || return 1
  printf '%s\n' "$report_json"
}

run_nested_call_probe() {
  local env="$1"
  local config="$2"
  local timestamp report_dir latest_report timestamped_report
  local chain_fingerprint_json compiler_bin stamp probe_dir
  local bytes_probe_src callee_src caller_src asset_callee_src asset_middle_src asset_caller_src
  local bytes_probe_to callee_to caller_to asset_callee_to asset_middle_to asset_caller_to
  local bytes_probe_manifest callee_manifest caller_manifest asset_callee_manifest asset_middle_manifest asset_caller_manifest
  local bytes_probe_code_hash callee_code_hash caller_code_hash asset_callee_code_hash asset_middle_code_hash asset_caller_code_hash
  local bytes_probe_alias callee_alias caller_alias asset_callee_alias asset_middle_alias asset_caller_alias
  local bytes_probe_response callee_response caller_response asset_callee_response asset_middle_response asset_caller_response
  local confirm_output
  local bytes_probe_contract callee_contract caller_contract asset_callee_contract asset_middle_contract asset_caller_contract
  local asset_callee_subject asset_middle_subject asset_caller_subject
  local bytes_bind_output bytes_bind_status bytes_bind_tx_hash
  local bytes_view_output bytes_view_status bytes_view_result_hex
  local bind_output bind_status ping_output ping_status bind_tx_hash ping_tx_hash
  local asset_bind_callee_output asset_bind_callee_status asset_bind_callee_tx_hash
  local asset_bind_middle_output asset_bind_middle_status asset_bind_middle_tx_hash
  local asset_bind_caller_output asset_bind_caller_status asset_bind_caller_tx_hash
  local asset_relay_output asset_relay_status asset_relay_tx_hash
  local asset_permission_output asset_probe_subject asset_probe_account_readback_json
  local asset_permission_receipt_json asset_permission_subjects_json operator_account_readback_json
  local asset_balance_check_status asset_balance_check_output
  local probe_asset_alias probe_asset_id probe_amount
  local asset_callee_balance asset_middle_balance asset_caller_balance
  local state_bytes_roundtrip_supported nested_call_supported nested_asset_ops_supported supported
  local summary blocked_reason report_json

  ensure_client "$config"
  ensure_authority "$config"
  ensure_koto_bin >/dev/null
  compiler_bin="$SORASWAP_ACTIVE_KOTO_BIN"
  timestamp="$(utc_timestamp)"
  stamp="$(env TZ=UTC date '+%Y%m%d%H%M%S')$(od -An -tx1 -N4 /dev/urandom | tr -d ' \n')"
  report_dir="$(deployments_dir_for_env "$env")"
  latest_report="$(nested_call_probe_latest_path_for_env "$env")"
  timestamped_report="$report_dir/nested_call_probe.${timestamp}.json"
  chain_fingerprint_json="$(chain_fingerprint_json_or_null)"
  mkdir -p "$SORASWAP_ROOT/artifacts/runtime_probes"
  probe_dir="$(mktemp -d "$SORASWAP_ROOT/artifacts/runtime_probes/probe.XXXXXX")"
  mkdir -p "$report_dir"

  bytes_probe_src="$probe_dir/bytes_probe.ko"
  callee_src="$probe_dir/callee.ko"
  caller_src="$probe_dir/caller.ko"
  asset_callee_src="$probe_dir/asset_callee.ko"
  asset_middle_src="$probe_dir/asset_middle.ko"
  asset_caller_src="$probe_dir/asset_caller.ko"
  bytes_probe_to="$probe_dir/bytes_probe.to"
  callee_to="$probe_dir/callee.to"
  caller_to="$probe_dir/caller.to"
  asset_callee_to="$probe_dir/asset_callee.to"
  asset_middle_to="$probe_dir/asset_middle.to"
  asset_caller_to="$probe_dir/asset_caller.to"
  bytes_probe_manifest="$probe_dir/bytes_probe.manifest.json"
  callee_manifest="$probe_dir/callee.manifest.json"
  caller_manifest="$probe_dir/caller.manifest.json"
  asset_callee_manifest="$probe_dir/asset_callee.manifest.json"
  asset_middle_manifest="$probe_dir/asset_middle.manifest.json"
  asset_caller_manifest="$probe_dir/asset_caller.manifest.json"

  cp "$SORASWAP_ROOT"/tests/fixtures/nested_probe/*.ko "$probe_dir/"
  local probe_name probe_chain_discriminant
  probe_chain_discriminant="$(chain_discriminant_for_env_config "$env" "$config")" || return 1
  for probe_name in bytes_probe callee caller asset_callee asset_middle asset_caller; do
    "$compiler_bin" build "$probe_dir/$probe_name.ko" --host-profile iroha.ivm.c10.v1 \
      --source-root "$probe_dir" --chain-discriminant "$probe_chain_discriminant" \
      --out "$probe_dir/$probe_name.to" --manifest-out "$probe_dir/$probe_name.manifest.json" >/dev/null
  done
  bytes_probe_code_hash="$(manifest_code_hash_hex "$bytes_probe_manifest")"
  callee_code_hash="$(manifest_code_hash_hex "$callee_manifest")"
  caller_code_hash="$(manifest_code_hash_hex "$caller_manifest")"
  asset_callee_code_hash="$(manifest_code_hash_hex "$asset_callee_manifest")"
  asset_middle_code_hash="$(manifest_code_hash_hex "$asset_middle_manifest")"
  asset_caller_code_hash="$(manifest_code_hash_hex "$asset_caller_manifest")"

  bytes_probe_alias="npb${stamp}::soraswap.universal"
  callee_alias="npc${stamp}::soraswap.universal"
  caller_alias="npr${stamp}::soraswap.universal"
  asset_callee_alias="nac${stamp}::soraswap.universal"
  asset_middle_alias="nam${stamp}::soraswap.universal"
  asset_caller_alias="nar${stamp}::soraswap.universal"
  local probe_alias
  for probe_alias in "$bytes_probe_alias" "$callee_alias" "$caller_alias" \
    "$asset_callee_alias" "$asset_middle_alias" "$asset_caller_alias"; do
    if ! confirm_output="$(ensure_contract_alias_namespace "$config" "$probe_alias" 2>&1)"; then
      write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "provision_probe_alias_namespace" "$confirm_output"
      return 0
    fi
  done
  probe_asset_alias="$SORASWAP_BASE_ASSET_ALIAS"
  if ! probe_asset_id="$(asset_definition_id_for_alias "$config" "$probe_asset_alias" 2>/dev/null)"; then
    write_nested_call_probe_failure_report \
      "$env" \
      "$config" \
      "$timestamp" \
      "$latest_report" \
      "$timestamped_report" \
      "$chain_fingerprint_json" \
      "$compiler_bin" \
      "$probe_dir" \
      "resolve_probe_asset_alias" \
      "base asset alias $probe_asset_alias is not query-visible"
    return 0
  fi
  probe_amount=1
  if ! bytes_probe_response="$(submit_contract_deploy_file "$config" "$bytes_probe_to" "$bytes_probe_alias" 2>&1)"; then
    write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "deploy_bytes_probe" "$bytes_probe_response"
    return 0
  fi
  if ! confirm_output="$(confirm_contract_deploy_response "$config" "$bytes_probe_response" "nested_probe.bytes" "$bytes_probe_code_hash" 2>&1)"; then
    write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "confirm_deploy_bytes_probe" "$confirm_output"
    return 0
  fi
  bytes_probe_response="$(normalize_contract_deploy_response_json "$bytes_probe_response")"

  if ! callee_response="$(submit_contract_deploy_file "$config" "$callee_to" "$callee_alias" 2>&1)"; then
    write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "deploy_callee" "$callee_response"
    return 0
  fi
  if ! confirm_output="$(confirm_contract_deploy_response "$config" "$callee_response" "nested_probe.callee" "$callee_code_hash" 2>&1)"; then
    write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "confirm_deploy_callee" "$confirm_output"
    return 0
  fi
  callee_response="$(normalize_contract_deploy_response_json "$callee_response")"

  if ! caller_response="$(submit_contract_deploy_file "$config" "$caller_to" "$caller_alias" 2>&1)"; then
    write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "deploy_caller" "$caller_response"
    return 0
  fi
  if ! confirm_output="$(confirm_contract_deploy_response "$config" "$caller_response" "nested_probe.caller" "$caller_code_hash" 2>&1)"; then
    write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "confirm_deploy_caller" "$confirm_output"
    return 0
  fi
  caller_response="$(normalize_contract_deploy_response_json "$caller_response")"

  if ! asset_callee_response="$(submit_contract_deploy_file "$config" "$asset_callee_to" "$asset_callee_alias" 2>&1)"; then
    write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "deploy_asset_callee" "$asset_callee_response"
    return 0
  fi
  if ! confirm_output="$(confirm_contract_deploy_response "$config" "$asset_callee_response" "nested_probe.asset_callee" "$asset_callee_code_hash" 2>&1)"; then
    write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "confirm_deploy_asset_callee" "$confirm_output"
    return 0
  fi
  asset_callee_response="$(normalize_contract_deploy_response_json "$asset_callee_response")"

  if ! asset_middle_response="$(submit_contract_deploy_file "$config" "$asset_middle_to" "$asset_middle_alias" 2>&1)"; then
    write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "deploy_asset_middle" "$asset_middle_response"
    return 0
  fi
  if ! confirm_output="$(confirm_contract_deploy_response "$config" "$asset_middle_response" "nested_probe.asset_middle" "$asset_middle_code_hash" 2>&1)"; then
    write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "confirm_deploy_asset_middle" "$confirm_output"
    return 0
  fi
  asset_middle_response="$(normalize_contract_deploy_response_json "$asset_middle_response")"

  if ! asset_caller_response="$(submit_contract_deploy_file "$config" "$asset_caller_to" "$asset_caller_alias" 2>&1)"; then
    write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "deploy_asset_caller" "$asset_caller_response"
    return 0
  fi
  if ! confirm_output="$(confirm_contract_deploy_response "$config" "$asset_caller_response" "nested_probe.asset_caller" "$asset_caller_code_hash" 2>&1)"; then
    write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "confirm_deploy_asset_caller" "$confirm_output"
    return 0
  fi
  asset_caller_response="$(normalize_contract_deploy_response_json "$asset_caller_response")"
  bytes_probe_contract="$(jq -r '.receipt.contract_address' <<<"$bytes_probe_response")"
  callee_contract="$(jq -r '.receipt.contract_address' <<<"$callee_response")"
  caller_contract="$(jq -r '.receipt.contract_address' <<<"$caller_response")"
  asset_callee_contract="$(jq -r '.receipt.contract_address' <<<"$asset_callee_response")"
  asset_middle_contract="$(jq -r '.receipt.contract_address' <<<"$asset_middle_response")"
  asset_caller_contract="$(jq -r '.receipt.contract_address' <<<"$asset_caller_response")"
  asset_callee_subject="$(contract_subject_account_for_literal "$config" "$asset_callee_contract")"
  asset_middle_subject="$(contract_subject_account_for_literal "$config" "$asset_middle_contract")"
  asset_caller_subject="$(contract_subject_account_for_literal "$config" "$asset_caller_contract")"

  local probe_contract probe_permission probe_permissions_json
  probe_permissions_json="$(jq -cn \
    --arg operator "$SORASWAP_AUTHORITY" \
    --arg caller "$asset_caller_subject" --arg middle "$asset_middle_subject" \
    --arg caller_contract "$asset_caller_contract" --arg middle_contract "$asset_middle_contract" \
    --arg callee_contract "$asset_callee_contract" \
    --argjson transfer_permission "$(contract_transfer_permission_json "$config" "$SORASWAP_AUTHORITY" "$probe_asset_id")" '
    [
      {account:$operator, permission:{name:"CanUseContractPermission",payload:{contract:$caller_contract,permission:"AssetOps"}}},
      {account:$caller, permission:{name:"CanUseContractPermission",payload:{contract:$middle_contract,permission:"AssetOps"}}},
      {account:$middle, permission:{name:"CanUseContractPermission",payload:{contract:$callee_contract,permission:"AssetOps"}}},
      {account:$caller, permission:$transfer_permission}
    ]')"
  if ! asset_permission_output="$(
    {
      for probe_contract in "$bytes_probe_contract" "$caller_contract" "$asset_callee_contract" "$asset_middle_contract" "$asset_caller_contract"; do
        ensure_contract_lifecycle_permission "$config" "$SORASWAP_AUTHORITY" "$probe_contract" hajimari || return 1
      done
      for asset_probe_subject in "$asset_caller_subject" "$asset_middle_subject" "$asset_callee_subject"; do
        ensure_account_registered "$config" "$asset_probe_subject" || return 1
      done
      while IFS= read -r probe_permission; do
        ensure_exact_account_permission_json "$config" \
          "$(jq -r .account <<<"$probe_permission")" "$(jq -c .permission <<<"$probe_permission")" || return 1
      done < <(jq -c '.[]' <<<"$probe_permissions_json")
    } 2>&1
  )"; then
    write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "prepare_asset_ops_permissions" "$asset_permission_output"
    return 0
  fi
  asset_permission_subjects_json='[]'
  for asset_probe_subject in "$SORASWAP_AUTHORITY" "$asset_caller_subject" "$asset_middle_subject" "$asset_callee_subject"; do
    asset_probe_account_readback_json="$(exact_account_readback_json "$config" "$asset_probe_subject")" || return 1
    if ! jq -e '.query_available == true and .matched == true' >/dev/null <<<"$asset_probe_account_readback_json"; then
      write_nested_call_probe_failure_report "$env" "$config" "$timestamp" "$latest_report" "$timestamped_report" "$chain_fingerprint_json" "$compiler_bin" "$probe_dir" "verify_asset_ops_permissions" "probe subject account is not query-visible"
      return 0
    fi
    while IFS= read -r probe_permission; do
      account_has_exact_permission_json "$config" "$asset_probe_subject" "$probe_permission" || return 1
    done < <(jq -c --arg account "$asset_probe_subject" '.[] | select(.account == $account) | .permission' <<<"$probe_permissions_json")
    asset_permission_subjects_json="$(jq -cn --argjson current "$asset_permission_subjects_json" \
      --arg account "$asset_probe_subject" --argjson account_readback "$asset_probe_account_readback_json" \
      --argjson permissions "$probe_permissions_json" '
      $current + [{account:$account,account_present:true,account_readback:$account_readback,
        required_permissions:[$permissions[]|select(.account==$account)|.permission],permissions_present:true}]')"
  done
  asset_permission_receipt_json="$(jq -cn \
    --arg generated_at "$(utc_timestamp)" --arg environment "$env" \
    --argjson subjects "$asset_permission_subjects_json" \
    '{status:"completed", generated_at:$generated_at,environment:$environment,
      subject_grants:{expected_count:4,verified_count:($subjects|length),readback:$subjects}}')"

  if bytes_bind_output="$(
    call_contract_and_wait \
      "$config" \
      "$bytes_probe_contract" \
      "hajimari" \
      "$(jq -cn --arg value "noop" '{ value: $value }')" "$SORASWAP_SMOKE_GAS_LIMIT" "$bytes_probe_to" 2>&1
  )"; then
    bytes_bind_status="completed"
    bytes_bind_tx_hash="$bytes_bind_output"
  else
    bytes_bind_status="failed"
    bytes_bind_tx_hash="$(extract_probe_tx_hash "$bytes_bind_output")"
  fi

  if [[ "$bytes_bind_status" == "completed" ]]; then
    if bytes_view_output="$(submit_contract_view "$config" "$bytes_probe_contract" "get_value" 2>&1)"; then
      bytes_view_result_hex="$(jq -r '.result // empty' <<<"$bytes_view_output" 2>/dev/null || true)"
      if [[ "$bytes_view_result_hex" == "0x6e6f6f70" ]]; then
        bytes_view_status="completed"
      else
        bytes_view_status="failed"
        bytes_view_output="unexpected bytes roundtrip result: ${bytes_view_result_hex:-<empty>} response=$bytes_view_output"
      fi
    else
      bytes_view_status="failed"
      bytes_view_result_hex=""
    fi
  else
    bytes_view_status="skipped"
    bytes_view_output="probe skipped because bind_value failed"
    bytes_view_result_hex=""
  fi

  state_bytes_roundtrip_supported=false
  if [[ "$bytes_bind_status" == "completed" && "$bytes_view_status" == "completed" ]]; then
    state_bytes_roundtrip_supported=true
  fi

  if bind_output="$(
    call_contract_and_wait \
      "$config" \
      "$caller_contract" \
      "hajimari" \
      "$(jq -cn \
        --arg callee_contract "$callee_contract" \
        '{ callee_contract: $callee_contract }')" "$SORASWAP_SMOKE_GAS_LIMIT" "$caller_to" 2>&1
  )"; then
    bind_status="completed"
    bind_tx_hash="$bind_output"
  else
    bind_status="failed"
    bind_tx_hash="$(extract_probe_tx_hash "$bind_output")"
  fi

  if [[ "$bind_status" == "completed" ]]; then
    if ping_output="$(call_contract_and_wait "$config" "$caller_contract" "ping" null "$SORASWAP_SMOKE_GAS_LIMIT" "$caller_to" 2>&1)"; then
      ping_status="completed"
      ping_tx_hash="$ping_output"
    else
      ping_status="failed"
      ping_tx_hash="$(extract_probe_tx_hash "$ping_output")"
    fi
  else
    ping_status="skipped"
    ping_output="probe skipped because bind_target failed"
    ping_tx_hash=""
  fi

  nested_call_supported=false
  if [[ "$bind_status" == "completed" && "$ping_status" == "completed" ]]; then
    nested_call_supported=true
  fi

  if asset_bind_callee_output="$(
    call_contract_and_wait \
      "$config" \
      "$asset_callee_contract" \
      "hajimari" \
      "$(jq -cn \
        --arg asset "$probe_asset_id" \
        '{ asset: $asset }')" "$SORASWAP_SMOKE_GAS_LIMIT" "$asset_callee_to" 2>&1
  )"; then
    asset_bind_callee_status="completed"
    asset_bind_callee_tx_hash="$asset_bind_callee_output"
  else
    asset_bind_callee_status="failed"
    asset_bind_callee_tx_hash="$(extract_probe_tx_hash "$asset_bind_callee_output")"
  fi

  if [[ "$asset_bind_callee_status" == "completed" ]]; then
    if asset_bind_middle_output="$(
      call_contract_and_wait \
        "$config" \
        "$asset_middle_contract" \
        "hajimari" \
        "$(jq -cn \
          --argjson transfer_permission "$(contract_transfer_permission_json "$config" "$asset_middle_subject" "$probe_asset_id")" \
          --arg callee_contract "$asset_callee_contract" \
          --arg asset "$probe_asset_id" \
          '{ callee_contract: $callee_contract, asset: $asset, transfer_permission: $transfer_permission }')" "$SORASWAP_SMOKE_GAS_LIMIT" "$asset_middle_to" 2>&1
    )"; then
      asset_bind_middle_status="completed"
      asset_bind_middle_tx_hash="$asset_bind_middle_output"
    else
      asset_bind_middle_status="failed"
      asset_bind_middle_tx_hash="$(extract_probe_tx_hash "$asset_bind_middle_output")"
    fi
  else
    asset_bind_middle_status="skipped"
    asset_bind_middle_output="probe skipped because asset callee bind failed"
    asset_bind_middle_tx_hash=""
  fi

  if [[ "$asset_bind_middle_status" == "completed" ]]; then
    if asset_bind_caller_output="$(
      call_contract_and_wait \
        "$config" \
        "$asset_caller_contract" \
        "hajimari" \
        "$(jq -cn \
          --argjson transfer_permission "$(contract_transfer_permission_json "$config" "$asset_caller_subject" "$probe_asset_id")" \
          --arg middle_contract "$asset_middle_contract" \
          --arg asset "$probe_asset_id" \
          '{ middle_contract: $middle_contract, asset: $asset, transfer_permission: $transfer_permission }')" "$SORASWAP_SMOKE_GAS_LIMIT" "$asset_caller_to" 2>&1
    )"; then
      asset_bind_caller_status="completed"
      asset_bind_caller_tx_hash="$asset_bind_caller_output"
    else
      asset_bind_caller_status="failed"
      asset_bind_caller_tx_hash="$(extract_probe_tx_hash "$asset_bind_caller_output")"
    fi
  else
    asset_bind_caller_status="skipped"
    asset_bind_caller_output="probe skipped because asset middle bind failed"
    asset_bind_caller_tx_hash=""
  fi

  if [[ "$asset_bind_caller_status" == "completed" ]]; then
    if asset_relay_output="$(
      call_contract_and_wait \
        "$config" \
        "$asset_caller_contract" \
        "relay" \
        "$(jq -cn --arg amount "$probe_amount" '{ amount: $amount }')" "$SORASWAP_SMOKE_GAS_LIMIT" "$asset_caller_to" 2>&1
    )"; then
      asset_relay_status="completed"
      asset_relay_tx_hash="$asset_relay_output"
    else
      asset_relay_status="failed"
      asset_relay_tx_hash="$(extract_probe_tx_hash "$asset_relay_output")"
    fi
  else
    asset_relay_status="skipped"
    asset_relay_output="probe skipped because asset caller bind failed"
    asset_relay_tx_hash=""
  fi

  if [[ "$asset_relay_status" == "completed" ]]; then
    asset_callee_balance="$(asset_value_for_account_id "$config" "$probe_asset_id" "$asset_callee_subject")"
    asset_middle_balance="$(asset_value_for_account_id "$config" "$probe_asset_id" "$asset_middle_subject")"
    asset_caller_balance="$(asset_value_for_account_id "$config" "$probe_asset_id" "$asset_caller_subject")"
    if [[ "$asset_callee_balance" == "$probe_amount" \
      && "$asset_middle_balance" == "0" \
      && "$asset_caller_balance" == "0" ]]; then
      asset_balance_check_status="completed"
      asset_balance_check_output="multi-hop nested asset relay moved ${probe_amount} of ${probe_asset_alias} into callee subject ${asset_callee_subject}"
    else
      asset_balance_check_status="failed"
      asset_balance_check_output="unexpected multi-hop nested asset relay balances: callee=${asset_callee_balance:-<empty>} middle=${asset_middle_balance:-<empty>} caller=${asset_caller_balance:-<empty>} expected callee=${probe_amount} middle=0 caller=0"
    fi
  else
    asset_callee_balance="0"
    asset_middle_balance="0"
    asset_caller_balance="0"
    asset_balance_check_status="skipped"
    asset_balance_check_output="probe skipped because nested asset relay failed"
  fi

  nested_asset_ops_supported=false
  if [[ "$asset_bind_callee_status" == "completed" \
    && "$asset_bind_middle_status" == "completed" \
    && "$asset_bind_caller_status" == "completed" \
    && "$asset_relay_status" == "completed" \
    && "$asset_balance_check_status" == "completed" ]]; then
    nested_asset_ops_supported=true
  fi

  supported=false
  if [[ "$state_bytes_roundtrip_supported" == true \
    && "$nested_call_supported" == true \
    && "$nested_asset_ops_supported" == true ]]; then
    supported=true
  fi

  if [[ "$supported" == true ]]; then
    summary="state bytes roundtrip, minimal nested typed contract calls, and multi-hop nested AssetOps relay all succeeded"
    blocked_reason=""
  elif [[ "$state_bytes_roundtrip_supported" == true && "$nested_call_supported" == false ]]; then
    summary="state bytes roundtrip succeeded but minimal nested typed contract calls failed"
    blocked_reason="public Taira runtime still rejects nested typed contract calls even though persisted bytes state roundtrip works"
  elif [[ "$state_bytes_roundtrip_supported" == true \
    && "$nested_call_supported" == true \
    && "$nested_asset_ops_supported" == false ]]; then
    summary="state bytes roundtrip and minimal nested typed contract calls succeeded but multi-hop nested AssetOps relay failed"
    blocked_reason="public Taira runtime still rejects or mis-executes multi-hop nested AssetOps transfers across typed contract calls boundaries"
  elif [[ "$state_bytes_roundtrip_supported" == false && "$nested_call_supported" == false ]]; then
    summary="state bytes roundtrip failed and minimal nested typed contract calls failed"
    blocked_reason="public Taira runtime did not satisfy the prerequisite bytes-state roundtrip or nested typed contract calls capability"
  elif [[ "$state_bytes_roundtrip_supported" == false ]]; then
    summary="minimal nested typed contract calls succeeded but bytes state roundtrip failed"
    blocked_reason="probe evidence is inconsistent: nested call passed without a successful bytes-state roundtrip"
  else
    summary="probe ended in an unknown state"
    blocked_reason="probe ended in an unknown state"
  fi

  report_json="$(jq -n \
    --arg generated_at "$timestamp" \
    --arg environment "$env" \
    --arg authority "${SORASWAP_AUTHORITY:-}" \
    --arg client_config "$(soraswap_display_path "$config")" \
    --arg torii_url "$(torii_base_from_config "$config")" \
    --arg compiler_bin "$(soraswap_display_path "$compiler_bin")" \
    --arg probe_dir "$(soraswap_display_path "$probe_dir")" \
    --arg bytes_probe_alias "$bytes_probe_alias" \
    --arg callee_alias "$callee_alias" \
    --arg caller_alias "$caller_alias" \
    --arg bytes_probe_contract "$bytes_probe_contract" \
    --arg callee_contract "$callee_contract" \
    --arg caller_contract "$caller_contract" \
    --argjson chain_fingerprint "$chain_fingerprint_json" \
    --argjson state_bytes_roundtrip_supported "$state_bytes_roundtrip_supported" \
    --argjson nested_call_supported "$nested_call_supported" \
    --argjson nested_asset_ops_supported "$nested_asset_ops_supported" \
    --argjson permission_provisioning "$asset_permission_receipt_json" \
    --argjson supported "$supported" \
    --arg summary "$summary" \
    --arg blocked_reason "$blocked_reason" \
    --arg bytes_bind_status "$bytes_bind_status" \
    --arg bytes_bind_output "$(soraswap_redact_sensitive_text "$bytes_bind_output")" \
    --arg bytes_bind_tx_hash "$bytes_bind_tx_hash" \
    --arg bytes_view_status "$bytes_view_status" \
    --arg bytes_view_output "$(soraswap_redact_sensitive_text "$bytes_view_output")" \
    --arg bytes_view_result_hex "$bytes_view_result_hex" \
    --arg bind_status "$bind_status" \
    --arg bind_output "$(soraswap_redact_sensitive_text "$bind_output")" \
    --arg bind_tx_hash "$bind_tx_hash" \
    --arg ping_status "$ping_status" \
    --arg ping_output "$(soraswap_redact_sensitive_text "$ping_output")" \
    --arg ping_tx_hash "$ping_tx_hash" \
    --arg probe_asset_alias "$probe_asset_alias" \
    --arg probe_asset_id "$probe_asset_id" \
    --arg asset_callee_alias "$asset_callee_alias" \
    --arg asset_middle_alias "$asset_middle_alias" \
    --arg asset_caller_alias "$asset_caller_alias" \
    --arg asset_callee_contract "$asset_callee_contract" \
    --arg asset_middle_contract "$asset_middle_contract" \
    --arg asset_caller_contract "$asset_caller_contract" \
    --arg asset_callee_subject "$asset_callee_subject" \
    --arg asset_middle_subject "$asset_middle_subject" \
    --arg asset_caller_subject "$asset_caller_subject" \
    --argjson probe_amount "$probe_amount" \
    --arg asset_bind_callee_status "$asset_bind_callee_status" \
    --arg asset_bind_callee_output "$(soraswap_redact_sensitive_text "$asset_bind_callee_output")" \
    --arg asset_bind_callee_tx_hash "$asset_bind_callee_tx_hash" \
    --arg asset_bind_middle_status "$asset_bind_middle_status" \
    --arg asset_bind_middle_output "$(soraswap_redact_sensitive_text "$asset_bind_middle_output")" \
    --arg asset_bind_middle_tx_hash "$asset_bind_middle_tx_hash" \
    --arg asset_bind_caller_status "$asset_bind_caller_status" \
    --arg asset_bind_caller_output "$(soraswap_redact_sensitive_text "$asset_bind_caller_output")" \
    --arg asset_bind_caller_tx_hash "$asset_bind_caller_tx_hash" \
    --arg asset_relay_status "$asset_relay_status" \
    --arg asset_relay_output "$(soraswap_redact_sensitive_text "$asset_relay_output")" \
    --arg asset_relay_tx_hash "$asset_relay_tx_hash" \
    --arg asset_balance_check_status "$asset_balance_check_status" \
    --arg asset_balance_check_output "$(soraswap_redact_sensitive_text "$asset_balance_check_output")" \
    --arg asset_callee_balance "$asset_callee_balance" \
    --arg asset_middle_balance "$asset_middle_balance" \
    --arg asset_caller_balance "$asset_caller_balance" \
    '{
      generated_at: $generated_at,
      environment: $environment,
      authority: $authority,
      client_config: $client_config,
      torii_url: $torii_url,
      chain_fingerprint: $chain_fingerprint,
      state_bytes_roundtrip_supported: $state_bytes_roundtrip_supported,
      nested_call_supported: $nested_call_supported,
      nested_asset_ops_supported: $nested_asset_ops_supported,
      permission_provisioning: $permission_provisioning,
      supported: $supported,
      summary: $summary,
      blocked_reason: (if $blocked_reason == "" then null else $blocked_reason end),
      compiler_bin: $compiler_bin,
      probe_dir: $probe_dir,
      probe_asset: {
        alias: $probe_asset_alias,
        asset_definition_id: $probe_asset_id,
        relay_amount: $probe_amount
      },
      contracts: {
        bytes_probe: {
          alias: $bytes_probe_alias,
          contract_address: $bytes_probe_contract
        },
        callee: {
          alias: $callee_alias,
          contract_address: $callee_contract
        },
        caller: {
          alias: $caller_alias,
          contract_address: $caller_contract
        },
        asset_callee: {
          alias: $asset_callee_alias,
          contract_address: $asset_callee_contract,
          subject_account: $asset_callee_subject
        },
        asset_middle: {
          alias: $asset_middle_alias,
          contract_address: $asset_middle_contract,
          subject_account: $asset_middle_subject
        },
        asset_caller: {
          alias: $asset_caller_alias,
          contract_address: $asset_caller_contract,
          subject_account: $asset_caller_subject
        }
      },
      stages: {
        bytes_bind_value: {
          status: $bytes_bind_status,
          tx_hash: (if $bytes_bind_tx_hash == "" then null else $bytes_bind_tx_hash end),
          output: $bytes_bind_output
        },
        bytes_view_get_value: {
          status: $bytes_view_status,
          result_hex: (if $bytes_view_result_hex == "" then null else $bytes_view_result_hex end),
          output: $bytes_view_output
        },
        bind_target: {
          status: $bind_status,
          tx_hash: (if $bind_tx_hash == "" then null else $bind_tx_hash end),
          output: $bind_output
        },
        ping: {
          status: $ping_status,
          tx_hash: (if $ping_tx_hash == "" then null else $ping_tx_hash end),
          output: $ping_output
        },
        asset_bind_callee: {
          status: $asset_bind_callee_status,
          tx_hash: (if $asset_bind_callee_tx_hash == "" then null else $asset_bind_callee_tx_hash end),
          output: $asset_bind_callee_output
        },
        asset_bind_middle: {
          status: $asset_bind_middle_status,
          tx_hash: (if $asset_bind_middle_tx_hash == "" then null else $asset_bind_middle_tx_hash end),
          output: $asset_bind_middle_output
        },
        asset_bind_caller: {
          status: $asset_bind_caller_status,
          tx_hash: (if $asset_bind_caller_tx_hash == "" then null else $asset_bind_caller_tx_hash end),
          output: $asset_bind_caller_output
        },
        asset_relay: {
          status: $asset_relay_status,
          tx_hash: (if $asset_relay_tx_hash == "" then null else $asset_relay_tx_hash end),
          output: $asset_relay_output
        },
        asset_balance_check: {
          status: $asset_balance_check_status,
          output: $asset_balance_check_output,
          callee_balance: $asset_callee_balance,
          middle_balance: $asset_middle_balance,
          caller_balance: $asset_caller_balance
        }
      }
    }')"

  soraswap_write_json_report_pair "$report_json" "$latest_report" "$timestamped_report" || return 1
  printf '%s\n' "$report_json"
}

ensure_nested_call_runtime_supported() {
  local env="$1"
  local config="$2"
  local latest_report chain_fingerprint_json probe_json
  local force_probe="${SORASWAP_FORCE_NESTED_CALL_PROBE:-0}"

  soraswap_require_binary_integer_setting "SORASWAP_FORCE_NESTED_CALL_PROBE" "$force_probe" || return 1

  latest_report="$(nested_call_probe_latest_path_for_env "$env")"
  chain_fingerprint_json="$(chain_fingerprint_json_or_null)"
  if [[ "$force_probe" != "1" ]] \
    && nested_call_probe_matches_current_chain "$latest_report" "$chain_fingerprint_json" "$env" \
    && jq -e '.supported == true' "$latest_report" >/dev/null 2>&1; then
    cat "$latest_report"
    return 0
  fi

  probe_json="$(run_nested_call_probe "$env" "$config")"
  if jq -e '.supported == true' <<<"$probe_json" >/dev/null; then
    printf '%s\n' "$probe_json"
    return 0
  fi

  if jq -e '.state_bytes_roundtrip_supported == true and .nested_call_supported == false' <<<"$probe_json" >/dev/null 2>&1; then
    echo "nested call runtime probe failed for $env: state bytes roundtrip passed but minimal nested typed contract calls still failed; see $(soraswap_display_path "$(nested_call_probe_latest_path_for_env "$env")")" >&2
  elif jq -e '.state_bytes_roundtrip_supported == true and .nested_call_supported == true and .nested_asset_ops_supported == false' <<<"$probe_json" >/dev/null 2>&1; then
    echo "nested call runtime probe failed for $env: basic nested typed contract calls passed but nested AssetOps relay failed; see $(soraswap_display_path "$(nested_call_probe_latest_path_for_env "$env")")" >&2
  else
    echo "nested call runtime probe failed for $env; see $(soraswap_display_path "$(nested_call_probe_latest_path_for_env "$env")")" >&2
  fi
  return 1
}

account_public_key_from_config() {
  local config="$1"
  local metadata

  metadata="$(soraswap_inspect_client_config "$config" metadata)" || return 1
  jq -r '.account_public_key // empty' <<<"$metadata"
}

network_prefix_for_config() {
  local config="$1"
  local public_env

  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  chain_discriminant_for_env_config "${public_env:-local}" "$config"
}

account_for_public_key() {
  local config="$1"
  local public_key="$2" network_prefix
  [[ -n "$public_key" ]] || return 1
  network_prefix="$(network_prefix_for_config "$config")" || return 1

  iroha_cli --config "$config" --output-format text tools address convert \
    --network-prefix "$network_prefix" \
    "$public_key" 2>/dev/null \
    | tail -n 1 \
    | tr -d '\r\n'
}

authority_from_config() {
  local config="$1" public_key
  public_key="$(account_public_key_from_config "$config")" || return 1
  account_for_public_key "$config" "$public_key"
}

ensure_authority() {
  local config="$1"
  if [[ -n "${SORASWAP_AUTHORITY:-}" ]]; then
    return 0
  fi

  if SORASWAP_AUTHORITY="$(authority_from_config "$config")"; [[ -n "$SORASWAP_AUTHORITY" ]]; then
    export SORASWAP_AUTHORITY
    return 0
  fi

  cat >&2 <<'EOF'
SORASWAP_AUTHORITY is not set and could not be derived from the client config.
Set it to the canonical I105 account id used for deploy and mint flows. Example:
  export SORASWAP_AUTHORITY='i105...'
EOF
  exit 1
}

# Sign treasury balance grants with a separate local key. The operator cannot
# authorize transfers from another account, even for contracts it deployed.
soraswap_prepare_local_treasury() {
  local config="$1" treasury_config="$DEFAULT_LOCALNET_DIR/treasury.client.toml"
  if [[ -z "${SORASWAP_TREASURY_ACCOUNT:-}${SORASWAP_LOCAL_TREASURY_CLIENT_CONFIG:-}" ]] &&
     is_generated_local_client "$config"; then
    if [[ ! -e "$treasury_config" && ! -L "$treasury_config" ]]; then
      soraswap_local_keypair_json |
        soraswap_secure_client_config_tool "$SORASWAP_ROOT" local-treasury --config "$config" --create || return 1
    fi
    export SORASWAP_LOCAL_TREASURY_CLIENT_CONFIG="$treasury_config"
  fi
  # Check explicit overrides too, before issuing the first permission grant.
  soraswap_select_treasury local
}

# Resolve the owner and its grant signer together, including when bootstrap
# runs separately from deploy. Account-only overrides keep operator grants.
soraswap_select_treasury() {
  local mode="$1" config public_key owner
  local treasury="${SORASWAP_TREASURY_ACCOUNT:-}" grant_config=""
  local signer="${SORASWAP_LOCAL_TREASURY_CLIENT_CONFIG:-}"
  local generated="$DEFAULT_LOCALNET_DIR/treasury.client.toml"

  if [[ "$mode" == local || -z "$treasury" ]]; then
    config="$(client_config_or_default "$mode")" || return 1
  fi
  if [[ "$mode" == local && -z "$signer$treasury" && "$config" == "$DEFAULT_LOCAL_CLIENT" &&
        ( -e "$generated" || -L "$generated" ) ]]; then
    signer="$generated"
  fi
  if [[ "$mode" == local && -n "$signer" ]]; then
    if [[ "$signer" != "$generated" ]] || ! is_generated_local_client "$config"; then
      echo "local treasury signer must use the generated loopback network's treasury.client.toml" >&2
      return 1
    fi
    public_key="$(soraswap_secure_client_config_tool "$SORASWAP_ROOT" local-treasury --config "$config")" || return 1
    grant_config="$generated"
    owner="$(account_for_public_key "$grant_config" "$public_key")" || return 1
    if [[ -n "$treasury" && "$treasury" != "$owner" ]]; then
      echo "local treasury signer must own the selected treasury" >&2
      return 1
    fi
    treasury="$owner"
  elif [[ -z "$treasury" ]]; then
    treasury="$(account_for_public_key "$config" "$SORASWAP_TREASURY_PUBLIC_KEY_DEFAULT")" || return 1
  fi

  if [[ -z "$treasury" ]]; then
    echo "no treasury account for $mode: set SORASWAP_TREASURY_ACCOUNT" >&2
    return 1
  fi
  if [[ -n "${SORASWAP_AUTHORITY:-}" && "$treasury" == "$SORASWAP_AUTHORITY" ]]; then
    echo "SORASWAP_TREASURY_ACCOUNT must differ from the signing authority for $mode: farms, referral and the bridge vault refuse transfers from an account to itself" >&2
    return 1
  fi
  typeset -g SORASWAP_ACTIVE_TREASURY_ACCOUNT="$treasury"
  typeset -g SORASWAP_ACTIVE_TREASURY_GRANT_CONFIG="$grant_config"
}

treasury_account_for_mode() {
  soraswap_select_treasury "$1" || return 1
  print -r -- "$SORASWAP_ACTIVE_TREASURY_ACCOUNT"
}

account_exists() {
  local config="$1"
  local account_id="$2"

  soraswap_validate_torii_read_max_time || return 1
  account_readback_matches_exact_id "$config" "$account_id"
}

exact_account_readback_json() {
  local config="$1"
  local account_id="$2"
  local response

  if ! response="$(iroha_cli_json --config "$config" account get --id "$account_id" 2>/dev/null)" \
    || ! jq -se 'length == 1' >/dev/null 2>&1 <<<"$response"; then
    jq -cn --arg requested_id "$account_id" '{
      requested_id: $requested_id,
      query_available: false,
      observed_ids: [],
      matched: false
    }'
    return 0
  fi

  jq -c --arg requested_id "$account_id" '
    (if type == "object" and (.account_id | type) == "string" and (.account_id | length) > 0
      then [.account_id]
      else []
    end) as $observed
    | {
        requested_id: $requested_id,
        query_available: true,
        observed_ids: $observed,
        matched: (($observed | length) > 0 and all($observed[]; . == $requested_id))
      }
  ' <<<"$response"
}

account_readback_matches_exact_id() {
  local readback

  readback="$(exact_account_readback_json "$1" "$2")" || return 1
  jq -e '.query_available == true and .matched == true' >/dev/null <<<"$readback"
}

wait_for_account_exists() {
  local config="$1"
  local account_id="$2"
  local attempts="${3:-15}"
  local sleep_seconds="${4:-1}"
  local attempt=1

  soraswap_validate_poll_window "account existence wait" "$attempts" "$sleep_seconds" || return 1

  while (( attempt <= attempts )); do
    if account_exists "$config" "$account_id"; then
      return 0
    fi
    sleep "$sleep_seconds"
    attempt=$(( attempt + 1 ))
  done

  return 1
}


ensure_account_registered() {
  local config="$1"
  local account_id="$2"
  local max_attempts retry_delay attempt output output_status public_env

  if account_exists "$config" "$account_id"; then
    echo "account already present: $account_id"
    return 0
  fi

  max_attempts="${SORASWAP_LEDGER_SUBMIT_RETRY_ATTEMPTS:-6}"
  retry_delay="${SORASWAP_LEDGER_SUBMIT_RETRY_DELAY_SECS:-3}"
  soraswap_require_positive_integer_setting "SORASWAP_LEDGER_SUBMIT_RETRY_ATTEMPTS" "$max_attempts" || return 1
  soraswap_require_nonnegative_number_setting "SORASWAP_LEDGER_SUBMIT_RETRY_DELAY_SECS" "$retry_delay" || return 1

  echo "register account: $account_id"
  attempt=1
  while (( attempt <= max_attempts )); do
    public_env="${SORASWAP_PUBLIC_ENV:-}"
    case "$public_env" in
      testnet|production)
        soraswap_require_public_submit_health_ready_for_config \
          "$config" \
          "account register $account_id" || return 75
        ;;
    esac

    output_status=0
    if output="$(
      iroha_cli_with_authority_fee "$config" account register \
        --id "$account_id" 2>&1
    )"; then
      printf '%s\n' "$(soraswap_redact_sensitive_text "$output")"
      return 0
    else
      output_status="$?"
      case "$output_status" in
        124|137|142|143)
          output="${output:-account register timed out after ${SORASWAP_LEDGER_COMMAND_TIMEOUT_SECS:-180}s}"
          ;;
      esac
    fi

    if account_exists "$config" "$account_id"; then
      echo "account already present after register response failure: $account_id"
      return 0
    fi

    if soraswap_ledger_submit_error_retryable "$output" && (( attempt < max_attempts )); then
      echo "account register submit failed transiently for $account_id; retrying ($attempt/$max_attempts)" >&2
      sleep "$retry_delay"
      attempt=$(( attempt + 1 ))
      continue
    fi

    echo "failed to register account: $account_id" >&2
    printf '%s\n' "$(soraswap_redact_sensitive_text "$output")" >&2
    return 1
  done

  echo "failed to register account after $max_attempts attempts: $account_id" >&2
  return 1
}

soraswap_ledger_submit_error_retryable() {
  local output="$1"

  soraswap_public_transport_error_needs_health_gate "$output" && return 0
  return 1
}

soraswap_public_transport_error_needs_health_gate() {
  local output="${1:-}"

  [[ -n "$output" ]] || return 1
  [[ "$output" == *"502 Bad Gateway"* ]] && return 0
  [[ "$output" == *"503 Service Unavailable"* ]] && return 0
  [[ "$output" == *"504 Gateway Timeout"* ]] && return 0
  [[ "$output" == *"HTTP 502"* ]] && return 0
  [[ "$output" == *"HTTP 503"* ]] && return 0
  [[ "$output" == *"HTTP 504"* ]] && return 0
  [[ "$output" == *"status: 502"* ]] && return 0
  [[ "$output" == *"status: 503"* ]] && return 0
  [[ "$output" == *"status: 504"* ]] && return 0
  [[ "$output" == *"Can't assign requested address"* ]] && return 0
  [[ "$output" == *"EADDRNOTAVAIL"* ]] && return 0
  [[ "$output" == *"bind failed with errno 49"* ]] && return 0
  [[ "$output" == *"no live upstreams"* ]] && return 0
  [[ "$output" == *"No live upstreams"* ]] && return 0
  [[ "$output" == *"Failed to connect"* ]] && return 0
  [[ "$output" == *"Connection refused"* ]] && return 0
  [[ "$output" == *"connection reset"* ]] && return 0
  [[ "$output" == *"Connection reset"* ]] && return 0
  [[ "$output" == *"operation timed out"* ]] && return 0
  [[ "$output" == *"Operation timed out"* ]] && return 0
  [[ "$output" == *"request timed out"* ]] && return 0
  [[ "$output" == *"deadline has elapsed"* ]] && return 0
  return 1
}

soraswap_stop_if_public_transport_health_degraded() {
  local config="$1"
  local label="${2:-public transport}"
  local output="${3:-}"
  local public_env health_status

  soraswap_public_transport_error_needs_health_gate "$output" || return 0
  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  case "$public_env" in
    testnet|production) ;;
    *) return 0 ;;
  esac
  health_status=0
  soraswap_require_public_write_health_ready "$public_env" "$config" "$label" || health_status=$?
  if (( health_status != 0 )); then
    return "$health_status"
  fi
  return 0
}

wait_for_positive_asset_balance_id() {
  local config="$1"
  local asset_id="$2"
  local account="$3"
  local attempts="${4:-60}"
  local sleep_seconds="${5:-1}"
  local attempt=1
  local current="0"

  soraswap_validate_poll_window "positive asset id balance wait" "$attempts" "$sleep_seconds" || return 1

  while (( attempt <= attempts )); do
    current="$(asset_value_for_account_id "$config" "$asset_id" "$account")"
    if numeric_gt_zero "$current"; then
      printf '%s\n' "$current"
      return 0
    fi
    sleep "$sleep_seconds"
    attempt=$(( attempt + 1 ))
  done

  printf '%s\n' "$current"
  return 1
}

account_assets_json() {
  local config="$1"
  local account_id="$2"
  local filter='scope = "global"' response
  if [[ -n "${3:-}" ]]; then
    filter+=" and $3"
  fi
  response="$(iroha_cli_json --config "$config" ledger asset list --account "$account_id" \
    --filter "$filter" --select asset,asset_alias,asset_name,scope,quantity --all)" || return 1
  jq -cse '
    select(length == 1) | .[0]
    | select(type == "object" and has("next_cursor") and .next_cursor == null)
    | select(.items | type == "array" and all(.[];
        .scope == "global" and (.asset | type == "string" and length > 0)
        and (.quantity | type == "string" and test("^[0-9]+(\\.[0-9]+)?$"))))
    | select((.items | map(.asset) | unique | length) == (.items | length))
  ' <<<"$response"
}

asset_value_from_account_assets_json() {
  local assets_json="$1"
  local asset_id="$2"

  jq -r \
    --arg asset_id "$asset_id" \
    '
      (.items // [])
      | map(select((.asset // "") == $asset_id))
      | if length == 0 then "0" else (.[0].quantity // "0") end
    ' <<<"$assets_json"
}

positive_asset_balances_from_account_assets_json() {
  local assets_json="$1"

  jq -c '
    (.items // [])
    | map(select(((.quantity | tonumber?) // 0) > 0))
    | map({
        asset: (.asset // ""),
        asset_alias: (.asset_alias // ""),
        asset_name: (.asset_name // ""),
        quantity: (.quantity // "0")
      })
  ' <<<"$assets_json"
}

warn_if_public_tx_gossip_cap_low() {
  local config="$1"
  local torii_base frame_cap

  soraswap_validate_torii_read_max_time || return 1
  soraswap_require_positive_integer_setting "SORASWAP_RECOMMENDED_TX_GOSSIP_FRAME_CAP" "$SORASWAP_RECOMMENDED_TX_GOSSIP_FRAME_CAP" || return 1
  torii_base="$(torii_base_from_config "$config")"
  frame_cap="$(soraswap_curl_for_config "$config" -sS --max-time "$SORASWAP_TORII_READ_MAX_TIME_SECS" "$torii_base/status" 2>/dev/null | jq -r '.tx_gossip.caps.frame_cap_bytes // 0' 2>/dev/null || true)"
  if [[ -z "$frame_cap" || "$frame_cap" == "null" ]]; then
    return 0
  fi
  if (( frame_cap < SORASWAP_RECOMMENDED_TX_GOSSIP_FRAME_CAP )); then
    echo "warning: live tx_gossip frame cap is $frame_cap bytes; recommended minimum is $SORASWAP_RECOMMENDED_TX_GOSSIP_FRAME_CAP bytes for routine SoraSwap deploys" >&2
  fi
}

asset_definition_alias_exists() {
  local config="$1"
  local alias="$2"
  local torii_base http_status attempt=1

  soraswap_validate_torii_read_max_time || return 1
  torii_base="$(torii_base_from_config "$config")"
  while (( attempt <= 3 )); do
    http_status="$(soraswap_curl_for_config "$config" -sS --max-time "$SORASWAP_TORII_READ_MAX_TIME_SECS" -o /dev/null -w '%{http_code}' \
      "$torii_base/v1/assets/definitions/$(uri_encode "$alias")" 2>/dev/null || true)"
    case "$http_status" in
      200)
        return 0
        ;;
      404)
        return 1
        ;;
    esac
    sleep 1
    attempt=$(( attempt + 1 ))
  done
  return 1
}

asset_definition_id_for_alias() {
  local config="$1"
  local alias="$2"
  local torii_base response resolved_id public_env expected_id="" expected_scale="" attempt=1

  soraswap_validate_torii_read_max_time || return 1
  torii_base="$(torii_base_from_config "$config")"
  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  if [[ "$public_env" == "testnet" && "$alias" == "$SORASWAP_TAIRA_XOR_ASSET_ALIAS" ]]; then
    expected_id="$SORASWAP_TAIRA_XOR_ASSET_DEFINITION_ID"
    expected_scale="$SORASWAP_TAIRA_XOR_ASSET_SCALE"
  fi
  while (( attempt <= 3 )); do
    if response="$(soraswap_curl_for_config "$config" -fsS --max-time "$SORASWAP_TORII_READ_MAX_TIME_SECS" "$torii_base/v1/assets/definitions/$(uri_encode "$alias")" 2>/dev/null)"; then
      if resolved_id="$(jq -er \
        --arg alias "$alias" \
        --arg expected_id "$expected_id" \
        --argjson expected_scale "${expected_scale:-null}" '
        select(
          type == "object"
          and ((.id // null) | type) == "string"
          and (.id | length) > 0
          and .alias == $alias
          and ((.alias_binding // null) | type) == "object"
          and .alias_binding.alias == $alias
          and (
            ($expected_id != "" and .alias_binding.status == "permanent")
            or (
              $expected_id == ""
              and (.alias_binding.status == "permanent" or .alias_binding.status == "leased_active")
            )
          )
          and (
            $expected_id == ""
            or (
              .id == $expected_id
              and ((.spec // null) | type) == "object"
              and .spec.scale == $expected_scale
            )
          )
        )
        | .id
      ' <<<"$response" 2>/dev/null)"; then
        printf '%s\n' "$resolved_id"
        return 0
      fi
    fi
    sleep 1
    attempt=$(( attempt + 1 ))
  done

  if [[ -n "$expected_id" ]]; then
    echo "Taira XOR must resolve as alias $SORASWAP_TAIRA_XOR_ASSET_ALIAS, definition $expected_id, scale $expected_scale" >&2
  fi
  return 1
}

require_asset_definition_alias() {
  local config="$1" asset_id="$2" alias="$3" existing_id
  existing_id="$(asset_definition_id_for_alias "$config" "$alias")" || return 1
  if [[ "$existing_id" != "$asset_id" ]]; then
    echo "asset alias $alias is bound to unexpected definition id $existing_id" >&2
    return 1
  fi
}

ensure_asset_definition_alias() {
  local config="$1"
  local asset_id="$2"
  local name="$3"
  local alias="$4"
  local scale="$5"
  local owning_domain="$6"
  local output definition_json

  if [[ -z "$owning_domain" || "${alias#*#}" != "$owning_domain" ]]; then
    echo "helper asset alias $alias must belong to its explicit owning domain $owning_domain" >&2
    return 1
  fi

  if asset_definition_alias_exists "$config" "$alias"; then
    require_asset_definition_alias "$config" "$asset_id" "$alias" || return 1
  else
    ensure_asset_definition_alias_namespace "$config" "$owning_domain" || return 1
    echo "register asset definition alias: $alias -> $asset_id"
    if ! output="$(
    iroha_cli_with_authority_fee "$config" ledger asset definition register \
      --id "$asset_id" \
      --name "$name" \
      --domain "$owning_domain" \
      --balance-policy global \
      --alias "$alias" \
      --scale "$scale" 2>&1
    )"; then
      printf '%s\n' "$(soraswap_redact_sensitive_text "$output")" >&2
      return 1
    fi
    printf '%s\n' "$(soraswap_redact_sensitive_text "$output")"
    require_asset_definition_alias "$config" "$asset_id" "$alias" || return 1
  fi

  definition_json="$(iroha_cli_json --config "$config" ledger asset definition get --id "$asset_id")" || return 1
  if ! jq -e --arg id "$asset_id" --arg domain "$owning_domain" --argjson scale "$scale" \
    '.id == $id and .owning_domain == $domain and .balance_scope_policy == "Global" and .spec.scale == $scale' \
    <<<"$definition_json" >/dev/null; then
    echo "helper asset $alias does not match its immutable home, balance policy, and scale" >&2
    return 1
  fi
}

ensure_asset_definition_alias_namespace() {
  local config="$1" namespace="$2" namespace_permission namespace_readback

  if ! [[ "$namespace" =~ '^[a-z][a-z0-9-]*\.universal$' ]]; then
    echo "helper asset namespace requires a canonical domain in universal: $namespace" >&2
    return 1
  fi
  namespace_permission="$(jq -cn --arg domain "$namespace" \
    '{name:"CanManageAssetDefinitionAlias",payload:{scope:{scope:"domain",value:$domain}}}')" || return 1
  account_has_exact_permission_json "$config" "$SORASWAP_AUTHORITY" "$namespace_permission" && return 0
  if soraswap_production_operator_permission_grant_forbidden "$config" "$SORASWAP_AUTHORITY"; then
    echo "production asset namespace $namespace requires a preprovisioned CanManageAssetDefinitionAlias grant" >&2
    return 1
  fi

  # Asset-definition aliases have an independent capability. A new alias has no
  # live exact binding to grant, so use only its verified owned parent domain.
  namespace_readback="$(iroha_cli_json --config "$config" ledger domain get --id "$namespace")" || return 1
  if ! jq -e --arg domain "$namespace" --arg authority "$SORASWAP_AUTHORITY" \
    '.id == $domain and .owned_by == $authority' <<<"$namespace_readback" >/dev/null; then
    echo "asset namespace $namespace is not owned by the configured authority; obtain its scoped alias grant before registration" >&2
    return 1
  fi
  ensure_exact_account_permission_json "$config" "$SORASWAP_AUTHORITY" "$namespace_permission"
}

public_helper_asset_bootstrap_needed() {
  local config="$1"
  local domain_id="soraswap.universal"
  local alias contract contract_alias alias_name alias_domain permissions_json

  public_env_for_config "$config" >/dev/null 2>&1 || return 1

  if ! iroha_cli_json --config "$config" ledger domain get --id "$domain_id" >/dev/null 2>&1; then
    return 0
  fi

  for alias in \
    usdt#soraswap.universal \
    usdc#soraswap.universal \
    kusd#soraswap.universal \
    n3x#soraswap.universal; do
    if ! asset_definition_alias_exists "$config" "$alias"; then
      return 0
    fi
  done

  # Native deployment requires an effective exact alias or applicable domain
  # grant, even when the helper assets and domain ownership already exist.
  permissions_json="$(account_permissions_json "$config" "$SORASWAP_AUTHORITY")" || return 0
  while IFS= read -r contract; do
    contract_alias="$(contract_alias_for "$contract")"
    alias_name="${contract_alias%%::*}"
    alias_domain="${contract_alias#*::}"
    [[ "$alias_domain" == *.universal ]] || return 0
    if ! jq -e --arg label "$alias_name" --arg domain "${alias_domain%.universal}" \
      --arg namespace "$alias_domain" '
      type == "array" and any(.[];
        .name == "CanManageAccountAlias" and (
          .payload == {scope:{scope:"domain",value:$namespace}}
          or .payload == {scope:{scope:"alias",value:{canonical_name:{label:$label,domain:$domain,dataspace:"universal"},dataspace_id:0}}}
        ))' <<<"$permissions_json" >/dev/null; then
      return 0
    fi
  done < <(list_contracts)

  return 1
}

asset_value_for_account_query() {
  local config="$1"
  local query_key="$2"
  local asset_ref="$3"
  local account="$4"
  local field filter response
  case "$query_key" in
    asset_id) field=asset ;;
    asset) field=asset_alias ;;
    *) return 1 ;;
  esac
  filter="$field = $(jq -cn --arg ref "$asset_ref" '$ref')" || return 1
  response="$(account_assets_json "$config" "$account" "$filter")" || return 1
  jq -er --arg field "$field" --arg ref "$asset_ref" '
    .items | select(length <= 1)
    | if length == 0 then "0" else .[0] | select(.[$field] == $ref) | .quantity end
  ' <<<"$response"
}

asset_value_for_account() {
  local config="$1"
  local alias="$2"
  local account="$3"
  asset_value_for_account_query "$config" asset "$alias" "$account"
}

asset_value_for_account_id() {
  local config="$1"
  local asset_id="$2"
  local account="$3"

  asset_value_for_account_query "$config" asset_id "$asset_id" "$account"
}

wait_for_asset_balance() {
  local config="$1"
  local alias="$2"
  local account="$3"
  local expected="$4"
  local attempts="${5:-15}"
  local sleep_seconds="${6:-1}"
  local attempt=1
  local current

  soraswap_validate_poll_window "asset balance wait" "$attempts" "$sleep_seconds" || return 1

  while (( attempt <= attempts )); do
    current="$(asset_value_for_account "$config" "$alias" "$account")"
    # The account endpoint can preserve trailing fractional zeroes.
    if [[ "$current" == "$expected" ]] || numeric_equal "$current" "$expected"; then
      echo "$current"
      return 0
    fi
    sleep "$sleep_seconds"
    attempt=$(( attempt + 1 ))
  done

  echo "$current"
  return 1
}

is_generated_local_client() {
  local config="$1"
  [[ "$config" == "$DEFAULT_LOCAL_CLIENT" && -z "${SORASWAP_TORII_URL:-}${TORII_URL:-}" ]] || return 1
  [[ -z "${CHAIN:-}${NETWORK_ID:-}${ACCOUNT_PROFILE:-}${ACCOUNT_CHAIN_DISCRIMINANT:-}${IROHA_ACCOUNT_CHAIN_DISCRIMINANT:-}" &&
     -z "${ACCOUNT_PUBLIC_KEY:-}${ACCOUNT_PRIVATE_KEY:-}${ACCOUNT_PRIVATE_KEY_FILE:-}" &&
     -z "${SORASWAP_ADDRESS_NETWORK_PREFIX:-}${SORASWAP_CHAIN_DISCRIMINANT:-}" ]] || return 1
  if public_env_for_config "$config" >/dev/null; then
    return 1
  fi
  [[ "$(config_toml_string_value "$config" chain)" == "00000000-0000-0000-0000-000000000000" \
    && "$(config_toml_string_value "$config" torii_url)" =~ '^http://127\.0\.0\.1:[0-9]+/?$' ]]
}

ensure_asset_balance_min() {
  local config="$1"
  local alias="$2"
  local account="$3"
  local minimum="$4"
  local treasury_mode="${5:-}"
  local current delta asset_id

  # Use one resolved ID for the read and the write. An unresolved alias
  # cannot establish that the mint target is distinct from the base asset.
  asset_id="$(asset_definition_id_for_alias "$config" "$alias")" || return 1
  [[ -n "$asset_id" ]] || return 1
  if [[ "$alias" == "$SORASWAP_BASE_ASSET_ALIAS" && "$asset_id" != "$SORASWAP_XOR_ASSET_DEFINITION_ID" ]]; then
    echo "base asset alias resolved to an unexpected definition" >&2
    return 1
  fi
  current="$(asset_value_for_account_id "$config" "$asset_id" "$account")" || return 1
  delta="$(soraswap_asset_shortfall "$minimum" "$current")" || return 1
  if [[ "$delta" == 0 ]]; then
    echo "asset balance already sufficient: $alias -> $current"
    return 0
  fi

  if [[ "$alias" == "$SORASWAP_BASE_ASSET_ALIAS" ]]; then
    # Kagami funds the client and grants the default treasury only a small
    # genesis fee balance. Seed any shortfall from the generated local client.
    if [[ "$treasury_mode" == local && "$account" != "$SORASWAP_AUTHORITY" \
      && "$asset_id" == "$SORASWAP_XOR_ASSET_DEFINITION_ID" ]] && is_generated_local_client "$config"; then
      transfer_asset_balance_between_accounts "$config" "$SORASWAP_AUTHORITY" "$account" "$asset_id" "$delta" || return 1
      current="$(asset_value_for_account_id "$config" "$asset_id" "$account")" || return 1
      delta="$(soraswap_asset_shortfall "$minimum" "$current")" || return 1
      [[ "$delta" == 0 ]] && return 0
    fi
    echo "$account requires at least $minimum funded $alias; its current balance is $current" >&2
    return 1
  fi

  if [[ "$asset_id" == "$SORASWAP_XOR_ASSET_DEFINITION_ID" \
    || "$asset_id" == "$SORASWAP_TAIRA_XOR_ASSET_DEFINITION_ID" || "$alias" == "$SORASWAP_TAIRA_XOR_ASSET_ALIAS" ]]; then
    echo "refusing to mint the DEX base asset" >&2
    return 1
  fi
  echo "mint asset balance: $alias +$delta -> $account"
  iroha_cli_with_authority_fee "$config" ledger asset mint \
    --definition "$asset_id" \
    --account "$account" \
    --quantity "$delta"
}


contract_code_bytes_visible_by_code_hash() {
  local config="$1"
  local code_hash_hex="$2"
  local dataspace_id="$3"
  local output_path exit_code=1

  soraswap_require_nonnegative_integer_setting "contract code data space ID" "$dataspace_id" || return 1
  if [[ "${#code_hash_hex}" != "64" || ! "$code_hash_hex" =~ '^[0-9a-f]{64}$' ]]; then
    echo "contract code hash must be exactly 32 lowercase hexadecimal bytes" >&2
    return 1
  fi
  output_path="$(mktemp "${TMPDIR:-/tmp}/soraswap-contract-code.XXXXXX")" || return 1
  rm -f "$output_path"
  {
    if iroha_cli --config "$config" contract code get \
      --dataspace-id "$dataspace_id" \
      --code-hash "$code_hash_hex" \
      --out "$output_path" >/dev/null 2>&1 \
      && [[ -f "$output_path" ]]; then
      exit_code=0
    fi
  } always {
    rm -f "$output_path"
  }
  return "$exit_code"
}



soraswap_require_canonical_contract_payload_json() {
  local context="$1"
  local payload_json="${2:-null}"
  local numeric_fields

  if ! jq -e '
      . == null
      or (
        type == "object"
        and all(to_entries[]; (.value | type) != "number")
      )
    ' >/dev/null 2>&1 <<<"$payload_json"; then
    if ! jq -e '. == null or type == "object"' >/dev/null 2>&1 <<<"$payload_json"; then
      echo "$context contract payload must be a JSON object or null" >&2
      return 1
    fi
    numeric_fields="$(jq -r '
      to_entries
      | map(select((.value | type) == "number") | .key)
      | sort
      | join(", ")
    ' <<<"$payload_json")" || return 1
    echo "$context contract numeric arguments must use canonical JSON strings; JSON numbers found for: $numeric_fields" >&2
    return 1
  fi
}

soraswap_normalize_current_contract_view_response_json() {
  local contract_id="$1"
  local entrypoint="$2"
  local response_json="$3"

  if [[ ! -f "$SORASWAP_CONTRACT_VIEW_NORMALIZER" ]]; then
    echo "current contract view normalizer is missing" >&2
    return 1
  fi
  printf '%s\n' "$response_json" \
    | command python3 "$SORASWAP_CONTRACT_VIEW_NORMALIZER" \
      --repo-root "$SORASWAP_ROOT" \
      --contract-address "$contract_id" \
      --entrypoint "$entrypoint"
}

submit_contract_call() {
  local config="$1"
  local contract_id="$2"
  local entrypoint="$3"
  local gas_limit="${4:-$SORASWAP_SMOKE_GAS_LIMIT}"
  local payload_json="${5:-null}"
  local creation_time_ms="${6:-}"
  local authority torii_base environment request response helper_error helper_error_file redacted_error
  local retry_count retry_delay max_time_secs transaction_ttl_ms attempt=1 invoke_status

  local -a artifact_args=()
  if [[ -n "${7:-}" ]]; then
    artifact_args=(--artifact "$7")
  fi

  retry_count="$SORASWAP_CONTRACT_CALL_RETRY_COUNT"
  retry_delay="$SORASWAP_CONTRACT_CALL_RETRY_DELAY_SECS"
  max_time_secs="$SORASWAP_CONTRACT_CALL_MAX_TIME_SECS"
  soraswap_require_positive_integer_setting "contract call gas limit" "$gas_limit" || return 1
  soraswap_require_positive_integer_setting "SORASWAP_CONTRACT_CALL_RETRY_COUNT" "$retry_count" || return 1
  soraswap_require_nonnegative_number_setting "SORASWAP_CONTRACT_CALL_RETRY_DELAY_SECS" "$retry_delay" || return 1
  soraswap_require_positive_integer_setting "SORASWAP_CONTRACT_CALL_MAX_TIME_SECS" "$max_time_secs" || return 1
  soraswap_require_canonical_contract_payload_json "$contract_id.$entrypoint" "$payload_json" || return 1
  transaction_ttl_ms="$(soraswap_contract_call_transaction_ttl_ms_for_config "$config")" || return 1
  if [[ -z "$creation_time_ms" ]]; then
    creation_time_ms="$(soraswap_next_contract_call_creation_time_ms)" || return 1
  fi
  soraswap_require_nonnegative_integer_setting "contract call creation_time_ms" "$creation_time_ms" || return 1
  if ! is_contract_address_literal "$contract_id"; then
    echo "contract call requires a canonical contract address, got: $contract_id" >&2
    return 1
  fi

  authority="$(authority_from_config "$config" 2>/dev/null || true)"
  if [[ -z "$authority" ]]; then
    ensure_authority "$config"
    authority="$SORASWAP_AUTHORITY"
  fi
  torii_base="$(torii_base_from_config "$config")" || return 1
  environment="$(public_env_for_config "$config" 2>/dev/null || echo local)"
  case "$environment" in
    local|testnet|production) ;;
    *)
      echo "unsupported contract call environment: $environment" >&2
      return 1
      ;;
  esac
  if [[ ! -f "$SORASWAP_ROOT/scripts/current_torii_contract.py" ]]; then
    echo "current Torii contract transport helper is missing" >&2
    return 1
  fi

  request="$(jq -cn \
    --arg authority "$authority" \
    --arg contract_address "$contract_id" \
    --arg entrypoint "$entrypoint" \
    --argjson gas_limit "$gas_limit" \
    --argjson creation_time_ms "$creation_time_ms" \
    --argjson transaction_ttl_ms "$transaction_ttl_ms" \
    --argjson payload "$payload_json" \
    '{
      authority: $authority,
      contract_address: $contract_address,
      entrypoint: $entrypoint,
      fee_payment: {
        payer: "authority",
        value: {
          charge_limits: [],
          gas_limit: $gas_limit
        }
      },
      creation_time_ms: $creation_time_ms
    }
    + (if $transaction_ttl_ms > 0 then {transaction_ttl_ms: $transaction_ttl_ms} else {} end)
    + (if $payload == null then {} else {payload: $payload} end)')" || return 1

  helper_error_file="$(mktemp "${TMPDIR:-/tmp}/soraswap-contract-call.XXXXXX")" || return 1
  while (( attempt <= retry_count )); do
    : > "$helper_error_file"
    soraswap_invoke_immediate_submit_gate \
      "${SORASWAP_IMMEDIATE_SUBMIT_GATE_FUNCTION:-}" \
      "$config" \
      "$contract_id.$entrypoint submit" || {
        rm -f "$helper_error_file"
        return 1
      }
    if response="$(
      printf '%s\n' "$request" \
        | python3 "$SORASWAP_ROOT/scripts/current_torii_contract.py" \
          --config "$config" \
          --environment "$environment" \
          --authority "$authority" \
          --torii-url "$torii_base" \
          --timeout "$max_time_secs" \
          "${artifact_args[@]}" \
          call \
          2>"$helper_error_file"
    )"; then
      rm -f "$helper_error_file"
      if jq -ce \
        --arg contract_address "$contract_id" \
        --arg entrypoint "$entrypoint" \
        --argjson gas_limit "$gas_limit" \
        --argjson creation_time_ms "$creation_time_ms" \
        --argjson transaction_ttl_ms "$transaction_ttl_ms" \
        '
          def lower_hash: type == "string" and test("^[0-9a-f]{64}$");
          def integer: type == "number" and floor == .;
          def fee_kind:
            type == "object"
            and keys == ["kind", "value"]
            and (.kind == "nexus" or .kind == "pipeline_gas")
            and .value == null;
          def fee_limit:
            type == "object"
            and keys == ["asset_definition_id", "kind", "max_amount"]
            and (.kind | fee_kind)
            and ((.asset_definition_id | type) == "string" and .asset_definition_id != "")
            and (
              (.max_amount | type) == "string"
              and (.max_amount | test("^(0\\.[0-9]{0,27}[1-9]|[1-9][0-9]{0,153}(\\.[0-9]{0,27}[1-9])?)$"))
              and ((.max_amount | gsub("\\."; "") | length) <= 154)
            );
          (type == "object")
          and (
            keys == ([
              "abi_hash_hex",
              "code_hash_hex",
              "contract_address",
              "creation_time_ms",
              "dataspace",
              "entrypoint",
              "entrypoint_hash_hex",
              "ok",
              "operation_receipt",
              "pipeline_status",
              "signing_message_b64",
              "submitted",
              "transaction_payload_b64",
              "transaction_ttl_ms",
              "tx_hash_hex"
            ] | sort)
          )
          and .ok == true
          and .submitted == true
          and ((.dataspace | type) == "string" and .dataspace != "")
          and .contract_address == $contract_address
          and (.code_hash_hex | lower_hash)
          and (.abi_hash_hex | lower_hash)
          and (.creation_time_ms | integer)
          and .creation_time_ms == $creation_time_ms
          and (
            if $transaction_ttl_ms > 0 then
              (.transaction_ttl_ms | integer) and .transaction_ttl_ms == $transaction_ttl_ms
            else
              .transaction_ttl_ms == null
            end
          )
          and (.tx_hash_hex | lower_hash)
          and (.entrypoint_hash_hex | lower_hash)
          and .transaction_payload_b64 == null
          and .signing_message_b64 == null
          and .entrypoint == $entrypoint
          and .tx_hash_hex == .entrypoint_hash_hex
          and .pipeline_status == null
          and ((.operation_receipt | type) == "object")
          and (.operation_receipt | keys) == [
            "abi_hash_hex",
            "code_hash_hex",
            "contract_address",
            "contract_alias",
            "dataspace",
            "entrypoint",
            "entrypoint_hash_hex",
            "fee_payment",
            "gas_limit",
            "gas_used",
            "operation_kind",
            "payload_digest_hex",
            "status",
            "transport",
            "tx_hash_hex"
          ]
          and .operation_receipt.operation_kind == "contract_call"
          and .operation_receipt.contract_alias == null
          and .operation_receipt.gas_used == null
          and .operation_receipt.status == "submitted"
          and .operation_receipt.transport == "torii"
          and .operation_receipt.dataspace == .dataspace
          and .operation_receipt.contract_address == $contract_address
          and .operation_receipt.code_hash_hex == .code_hash_hex
          and .operation_receipt.abi_hash_hex == .abi_hash_hex
          and .operation_receipt.tx_hash_hex == .tx_hash_hex
          and .operation_receipt.entrypoint == $entrypoint
          and .operation_receipt.entrypoint_hash_hex == .entrypoint_hash_hex
          and (.operation_receipt.gas_limit | integer)
          and .operation_receipt.gas_limit == $gas_limit
          and (.operation_receipt.payload_digest_hex | lower_hash)
          and ((.operation_receipt.fee_payment | type) == "object")
          and (.operation_receipt.fee_payment | keys) == ["payer", "value"]
          and .operation_receipt.fee_payment.payer == "authority"
          and ((.operation_receipt.fee_payment.value | type) == "object")
          and (.operation_receipt.fee_payment.value | keys) == ["charge_limits", "gas_limit"]
          and ((.operation_receipt.fee_payment.value.charge_limits | type) == "array")
          and (.operation_receipt.fee_payment.value.charge_limits | length) <= 2
          and all(.operation_receipt.fee_payment.value.charge_limits[]; fee_limit)
          and (
            [.operation_receipt.fee_payment.value.charge_limits[].kind.kind]
            | . == []
              or . == ["nexus"]
              or . == ["pipeline_gas"]
              or . == ["nexus", "pipeline_gas"]
          )
          and (.operation_receipt.fee_payment.value.gas_limit | integer)
          and .operation_receipt.fee_payment.value.gas_limit == $gas_limit
        ' <<<"$response" >/dev/null 2>&1; then
        printf '%s\n' "$response"
        return 0
      fi
      echo "contract call response did not match the exact submitted current Torii DTO for $contract_id.$entrypoint" >&2
      return 1
    else
      invoke_status=$?
    fi

    helper_error="$(<"$helper_error_file")"
    redacted_error="$(soraswap_redact_sensitive_text "$helper_error")"
    if (( invoke_status != 75 )) && soraswap_ledger_submit_error_retryable "$helper_error" && (( attempt < retry_count )); then
      echo "contract call submit failed transiently for $contract_id.$entrypoint; retrying the same creation_time_ms=$creation_time_ms ($attempt/$retry_count): $redacted_error" >&2
      sleep "$retry_delay"
      attempt=$(( attempt + 1 ))
      continue
    fi
    rm -f "$helper_error_file"
    echo "current Torii contract call failed for $contract_id.$entrypoint: $redacted_error" >&2
    return "$invoke_status"
  done

  rm -f "$helper_error_file"
  echo "current Torii contract call failed for $contract_id.$entrypoint after $retry_count attempts" >&2
  return 1
}

submit_contract_view() {
  local config="$1"
  local contract_id="$2"
  local entrypoint="$3"
  local gas_limit="${4:-$SORASWAP_SMOKE_GAS_LIMIT}"
  local payload_json="${5:-null}"
  local authority torii_base environment request response normalized_response helper_error helper_error_file redacted_error
  local max_attempts retry_delay max_time_secs attempt=1 invoke_status retryable_http_code

  max_attempts="$SORASWAP_TORII_READ_RETRY_COUNT"
  retry_delay="$SORASWAP_TORII_READ_RETRY_DELAY_SECS"
  max_time_secs="$SORASWAP_CONTRACT_VIEW_MAX_TIME_SECS"
  soraswap_require_positive_integer_setting "contract view gas limit" "$gas_limit" || return 1
  soraswap_require_positive_integer_setting "SORASWAP_CONTRACT_VIEW_MAX_TIME_SECS" "$max_time_secs" || return 1
  soraswap_require_canonical_contract_payload_json "$contract_id.$entrypoint" "$payload_json" || return 1
  soraswap_validate_torii_read_retry_settings || return 1
  if ! is_contract_address_literal "$contract_id"; then
    echo "contract view requires a canonical contract address, got: $contract_id" >&2
    return 1
  fi

  authority="$(authority_from_config "$config" 2>/dev/null || true)"
  if [[ -z "$authority" ]]; then
    ensure_authority "$config"
    authority="$SORASWAP_AUTHORITY"
  fi
  torii_base="$(torii_base_from_config "$config")" || return 1
  environment="$(public_env_for_config "$config" 2>/dev/null || echo local)"
  case "$environment" in
    local|testnet|production) ;;
    *)
      echo "unsupported contract view environment: $environment" >&2
      return 1
      ;;
  esac
  if [[ ! -f "$SORASWAP_ROOT/scripts/current_torii_contract.py" ]]; then
    echo "current Torii contract transport helper is missing" >&2
    return 1
  fi

  request="$(jq -cn \
    --arg authority "$authority" \
    --arg contract_address "$contract_id" \
    --arg entrypoint "$entrypoint" \
    --argjson gas_limit "$gas_limit" \
    --argjson payload "$payload_json" \
    '{
      authority: $authority,
      contract_address: $contract_address,
      entrypoint: $entrypoint,
      gas_limit: $gas_limit
    }
    + (if $payload == null then {} else {payload: $payload} end)')" || return 1

  helper_error_file="$(mktemp "${TMPDIR:-/tmp}/soraswap-contract-view.XXXXXX")" || return 1
  while (( attempt <= max_attempts )); do
    : > "$helper_error_file"
    if response="$(
      printf '%s\n' "$request" \
        | python3 "$SORASWAP_ROOT/scripts/current_torii_contract.py" \
          --config "$config" \
          --environment "$environment" \
          --authority "$authority" \
          --torii-url "$torii_base" \
          --timeout "$max_time_secs" \
          view \
          2>"$helper_error_file"
    )"; then
      rm -f "$helper_error_file"
      if jq -ce \
        --arg contract_address "$contract_id" \
        --arg entrypoint "$entrypoint" \
        '
          def lower_hash: type == "string" and test("^[0-9a-f]{64}$");
          (type == "object")
          and (keys == ["abi_hash_hex", "code_hash_hex", "contract_address", "dataspace", "entrypoint", "ok", "result"])
          and .ok == true
          and ((.dataspace | type) == "string" and .dataspace != "")
          and .contract_address == $contract_address
          and (.code_hash_hex | lower_hash)
          and (.abi_hash_hex | lower_hash)
          and .entrypoint == $entrypoint
        ' <<<"$response" >/dev/null 2>&1; then
        if ! normalized_response="$(
          soraswap_normalize_current_contract_view_response_json \
            "$contract_id" \
            "$entrypoint" \
            "$response"
        )"; then
          echo "contract view response did not match the current compiled return schema for $contract_id.$entrypoint" >&2
          return 1
        fi
        printf '%s\n' "$normalized_response"
        return 0
      fi
      echo "contract view response did not match the exact successful current Torii DTO for $contract_id.$entrypoint" >&2
      return 1
    else
      invoke_status=$?
    fi

    helper_error="$(<"$helper_error_file")"
    redacted_error="$(soraswap_redact_sensitive_text "$helper_error")"
    retryable_http_code="$(sed -nE 's/.*Torii HTTP (000|408|425|429|500|502|503|504).*/\1/p' <<<"$helper_error" | head -n 1)"
    if (( attempt < max_attempts )) \
      && { soraswap_ledger_submit_error_retryable "$helper_error" \
        || { [[ -n "$retryable_http_code" ]] && soraswap_torii_read_retryable_http_code "$retryable_http_code"; }; }; then
      sleep "$retry_delay"
      attempt=$(( attempt + 1 ))
      continue
    fi
    rm -f "$helper_error_file"
    echo "current Torii contract view failed for $contract_id.$entrypoint: $redacted_error" >&2
    return "$invoke_status"
  done

  rm -f "$helper_error_file"
  echo "current Torii contract view failed for $contract_id.$entrypoint after $max_attempts attempts" >&2
  return 1
}

submit_contract_view_expect() {
  local config="$1"
  local contract_id="$2"
  local entrypoint="$3"
  local gas_limit="${4:-$SORASWAP_SMOKE_GAS_LIMIT}"
  local payload_json="${5:-null}"
  local expect_jq="${6:-.ok == true}"
  local context="${7:-$contract_id.$entrypoint view expectation}"
  local attempts="${8:-$SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT}"
  local sleep_seconds="${9:-$SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_DELAY_SECS}"
  local attempt=1 response expectation_response latest_response=""

  soraswap_require_positive_integer_setting "SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_COUNT" "$attempts" || return 1
  soraswap_require_nonnegative_number_setting "SORASWAP_CONTRACT_VIEW_EXPECT_RETRY_DELAY_SECS" "$sleep_seconds" || return 1

  while (( attempt <= attempts )); do
    if response="$(submit_contract_view "$config" "$contract_id" "$entrypoint" "$gas_limit" "$payload_json")"; then
      latest_response="$response"
      expectation_response="$(jq -ce '
        if .ok == true and has("normalized_result") then
          .wire_result = .result | .result = .normalized_result
        else
          error("current normalized contract view result is missing")
        end
      ' <<<"$response")" || return 1
      if jq -e "$expect_jq" >/dev/null 2>&1 <<<"$expectation_response"; then
        printf '%s\n' "$response"
        return 0
      fi
    else
      latest_response="$response"
    fi

    if (( attempt < attempts )); then
      sleep "$sleep_seconds"
    fi
    attempt=$(( attempt + 1 ))
  done

  echo "contract view expectation was not met for $context after $attempts attempt(s)" >&2
  if [[ -n "$latest_response" ]]; then
    echo "latest $context response: $(soraswap_redact_sensitive_text "$latest_response")" >&2
  fi
  return 1
}

submit_contract_deploy_file() {
  local config="$1" code_file="$2" contract_alias="$3"
  local gas_limit fee_payment_file journal output response exit_code=1
  gas_limit="${SORASWAP_LEDGER_GAS_LIMIT:-2000000}"
  soraswap_require_positive_integer_setting "SORASWAP_LEDGER_GAS_LIMIT" "$gas_limit" || return 1
  ensure_authority "$config"
  ensure_soraswap_contract_deploy_bin || return 1
  fee_payment_file="$(jq -cn --argjson gas_limit "$gas_limit" \
    '{payer: "authority", value: {charge_limits: [], gas_limit: $gas_limit}}' \
    | soraswap_secret_temp_from_stdin contract-deploy-fee-payment)" || return 1
  mkdir -p "$SORASWAP_ROOT/tmp/contract-deploy-journals"
  journal="$SORASWAP_ROOT/tmp/contract-deploy-journals/$(utc_timestamp)-$(od -An -tx1 -N12 /dev/urandom | tr -d ' \n')"
  {
    if soraswap_invoke_immediate_submit_gate \
      "${SORASWAP_IMMEDIATE_SUBMIT_GATE_FUNCTION:-}" "$config" "$contract_alias deploy" \
      && output="$("$SORASWAP_ACTIVE_CONTRACT_DEPLOY_BIN" deploy \
        --config "$config" --artifact "$code_file" --alias "$contract_alias" \
        --fee-payment "$fee_payment_file" --journal "$journal" 2>&1)"; then
      exit_code=0
    else
      exit_code=$?
    fi
  } always {
    soraswap_secure_unlink_owned_file "$fee_payment_file" || exit_code=1
  }
  if (( exit_code != 0 )); then
    printf '%s\n' "$(soraswap_redact_sensitive_text "$output")" >&2
    echo "native deployment journal retained: $(soraswap_display_path "$journal"); recover with the helper resume command" >&2
    return "$exit_code"
  fi
  if ! response="$(jq -ce . <<<"$output")"; then
    echo "native deployment helper returned invalid JSON: $(soraswap_redact_sensitive_text "$output")" >&2
    return 1
  fi
  if ! native_contract_deploy_response_matches_current_schema_json "$response"; then
    echo "native deploy response does not match the current schema; journal: $(soraswap_display_path "$journal")" >&2
    return 1
  fi
  jq -c --arg journal "$(soraswap_display_path "$journal")" '.journal = $journal' <<<"$response"
}

native_contract_deploy_response_matches_current_schema_json() {
  local response_json
  response_json="$(jq -cse 'if length == 1 then .[0] else error("expected one native JSON value") end' <<<"$1" 2>/dev/null)" || return 1
  jq -e -f "${SORASWAP_COMMON_SOURCE_FILE:h}/native_deployment_response.jq" <<<"$response_json" >/dev/null 2>&1
}

normalize_contract_deploy_response_json() {
  local response_json="$1"

  native_contract_deploy_response_matches_current_schema_json "$response_json" || {
    echo "invalid exact current soraswap_contract_deploy response" >&2
    return 1
  }
  jq -c . <<<"$response_json"
}

# Build contract inputs from the validated wire strings. normalized_result
# rounds fractional reserves and LP shares to floating-point numbers.
soraswap_dlmm_base_bin_quote_payload() {
  local pool_view="$1" amount_in="$2"
  jq -ce --arg amount_in "$amount_in" '
    select(.ok == true) | .result
    | select(length == 13 and .[0] == "1" and all(.[]; type == "string"))
    | {
        reserve_base: .[4], reserve_quote: .[5], amount_in: $amount_in,
        fee_pips: .[2], bin_id: .[1], bin_step: .[3], input_is_base: "1",
        min_reserve_base: .[9], min_reserve_quote: .[10], bin_liquidity_cap: .[12]
      }
  ' <<<"$pool_view"
}

soraswap_require_dlmm_position() {
  local position_view="$1" position_id="$2" bin="$3" shares="$4"
  if ! jq -e --arg bin "$bin" --arg shares "$shares" '
    .ok == true and (.result | length == 7) and $shares != "0"
    and .result[:3] == ["1", $bin, $shares]
  ' <<<"$position_view" >/dev/null; then
    echo "DLMM position $position_id does not match the expected $shares shares in bin $bin" >&2
    return 1
  fi
}

soraswap_dlmm_full_removal_payload() {
  soraswap_require_dlmm_position "$@" || return 1
  jq -cn --arg position_id "$2" --arg shares "$4" '{position_id: $position_id, shares: $shares}'
}

# Read the complete sparse index from a known registered bin. Numeric fields
# remain canonical decimal strings, including reserves with sub-atom fees.
soraswap_dlmm_book_snapshot() {
  local config="$1" pool="$2" gas="$3" anchor="$4" seed="$5"
  local id="$anchor" payload index result count previous next first_next snapshot='[]'
  local -A seen
  local step=0 ascending=0
  while (( step < 64 )); do
    if [[ -n "${seen[$id]:-}" ]]; then break; fi
    seen[$id]=1
    payload="$(jq -cn --arg id "$id" '{bin_id: $id}')" || return 1
    index="$(submit_contract_view "$config" "$pool" mirror_bin_index "$gas" "$payload" | jq -ce '.result')" || return 1
    count="$(jq -er '.[3] | tonumber' <<<"$index")" || return 1
    if (( count == 0 )); then print -r -- '[]'; return 0; fi
    if [[ "$(jq -er '.[0]' <<<"$index")" != "1" ]]; then
      previous="$(jq -er '.[1]' <<<"$index")" || return 1
      next="$(jq -er '.[2]' <<<"$index")" || return 1
      if (( step == 0 )); then
        if (( previous < id )); then id="$previous"; continue; fi
        if (( next > id )); then id="$next"; continue; fi
        if [[ "$id" != "$seed" ]]; then id="$seed"; continue; fi
      fi
      echo "DLMM snapshot requires an indexed seed anchor" >&2
      return 1
    fi
    result="$(submit_contract_view "$config" "$pool" mirror_bin "$gas" "$payload" | jq -ce '.result')" || return 1
    snapshot="$(jq -cn --argjson bins "$snapshot" --argjson id "$id" --argjson result "$result" \
      '$bins + [{bin_id: $id, result: $result}]')" || return 1
    (( step += 1 ))
    if (( step == count )); then print -r -- "$snapshot"; return 0; fi
    previous="$(jq -er '.[1]' <<<"$index")" || return 1
    next="$(jq -er '.[2]' <<<"$index")" || return 1
    if (( step == 1 )); then first_next="$next"; fi
    if (( ascending == 0 && previous < id )); then
      id="$previous"
    elif (( ascending == 0 )); then
      ascending=1
      id="$first_next"
    elif (( next > id )); then
      id="$next"
    else
      break
    fi
  done
  echo "DLMM index links disagree with the registered bin count" >&2
  return 1
}

contract_view_result_json() {
  local response_json="$1"
  jq -c '
    if .ok == true and has("normalized_result") then
      .normalized_result
    else
      error("current normalized contract view result is missing")
    end
  ' <<<"$response_json"
}

contract_view_report_result_json() {
  local response_json="${1:-}"
  local response_compact redacted_response raw_response
  local truncated_json="false"
  local max_chars="${SORASWAP_CONTRACT_VIEW_DIAGNOSTIC_MAX_CHARS:-4096}"

  if ! soraswap_require_positive_integer_setting "SORASWAP_CONTRACT_VIEW_DIAGNOSTIC_MAX_CHARS" "$max_chars" >/dev/null 2>&1; then
    max_chars=4096
  fi

  if response_compact="$(jq -c . <<<"$response_json" 2>/dev/null)"; then
    jq -c '
      if .ok == true and has("normalized_result") then
        .normalized_result
      elif .ok == true then
        {
          status: "invalid_contract_view_response",
          ok: false,
          error: "current normalized contract view result is missing",
          response: .
        }
      else
        {
          status: "contract_view_failed",
          ok: (.ok // false),
          error: (.error // .message // .details // "contract view response did not succeed"),
          response: .
        }
      end
    ' <<<"$response_compact"
    return 0
  fi

  redacted_response="$(soraswap_redact_sensitive_text "$response_json")"
  raw_response="$redacted_response"
  if (( ${#raw_response} > max_chars )); then
    raw_response="${raw_response[1,$max_chars]}"
    truncated_json="true"
  fi
  jq -cn \
    --arg raw "$raw_response" \
    --argjson raw_truncated "$truncated_json" \
    '{
      status: "invalid_contract_view_json",
      ok: false,
      error: "contract view response was not valid JSON",
      raw: $raw,
      raw_truncated: $raw_truncated
    }'
}

contract_liveness_probe_entrypoint_for_key() {
  local contract_key="$1"

  case "$contract_key" in
    automation.job_queue) echo "mirror_job" ;;
    bridge.sccp_bridge) echo "listing_config" ;;
    cover.policy_manager) echo "manager_config" ;;
    dlmm.dlmm_pool) echo "pool_config" ;;
    dlmm.dlmm_router) echo "router_config" ;;
    farms.farm) echo "farm_config" ;;
    launchpad.liquidity_executor) echo "executor_config" ;;
    launchpad.sale_factory) echo "factory_config" ;;
    n3x.n3x_hub) echo "hub_config" ;;
    options.factory) echo "factory_config" ;;
    perps.perps_engine) echo "engine_config" ;;
    referral.registry) echo "registry_config" ;;
    *)
      return 1
      ;;
  esac
}

contract_liveness_probe_payload_for_key() {
  local contract_key="$1"

  case "$contract_key" in
    automation.job_queue)
      jq -cn --arg job "deploy-probe" '{job: $job}'
      ;;
    *)
      echo "null"
      ;;
  esac
}

contract_instance_liveness_json() {
  local config="$1"
  local contract_key="$2"
  local contract_address="$3"
  local entrypoint payload_json gas_limit

  entrypoint="$(contract_liveness_probe_entrypoint_for_key "$contract_key")" || {
    echo "no liveness probe configured for $contract_key" >&2
    return 1
  }
  payload_json="$(contract_liveness_probe_payload_for_key "$contract_key")"
  gas_limit="${SORASWAP_DEPLOY_LIVENESS_GAS_LIMIT:-${SORASWAP_SMOKE_GAS_LIMIT:-100000}}"

  submit_contract_view "$config" "$contract_address" "$entrypoint" "$gas_limit" "$payload_json"
}

wait_for_contract_instance_liveness() {
  local config="$1"
  local contract_key="$2"
  local contract_address="$3"
  local attempts="${4:-60}"
  local sleep_seconds="${5:-1}"
  local attempt=1
  local liveness_error=""

  soraswap_validate_poll_window "contract instance liveness wait" "$attempts" "$sleep_seconds" || return 1
  while (( attempt <= attempts )); do
    if liveness_error="$(contract_instance_liveness_json "$config" "$contract_key" "$contract_address" 2>&1 >/dev/null)"; then
      return 0
    fi
    sleep "$sleep_seconds"
    attempt=$(( attempt + 1 ))
  done

  echo "contract instance $contract_key at $contract_address did not answer its liveness probe after ${attempts}s" >&2
  if [[ -n "$liveness_error" ]]; then
    echo "last liveness probe error: $(soraswap_redact_sensitive_text "$liveness_error")" >&2
  fi
  return 1
}

contract_view_result_object() {
  local response_json="$1"
  shift
  local keys_json

  keys_json="$(printf '%s\n' "$@" | jq -R . | jq -cs .)"
  jq -cn \
    --argjson response "$response_json" \
    --argjson keys "$keys_json" \
    '
      if $response.ok != true then
        error("contract view response did not succeed")
      elif ($response.normalized_result | type) != "array" then
        error("contract view result is not a tuple")
      elif ($response.normalized_result | length) != ($keys | length) then
        error("\($response.contract_address) \($response.entrypoint) returned \($response.normalized_result | length) tuple fields, expected \($keys | length)")
      else
        reduce range(0; $keys | length) as $idx ({}; . + {($keys[$idx]): $response.normalized_result[$idx]})
      end
    '
}

dlmm_router_mirror_state_object() {
  contract_view_result_object "$1" \
    soraswap_dlmm_router_initialized \
    soraswap_dlmm_router_default_fee_pips \
    soraswap_dlmm_router_paused
}

pipeline_transaction_status_json() {
  local config="$1"
  local tx_hash="$2"
  local scope="${3:-global}"
  local torii_base response http_code body

  soraswap_validate_torii_read_max_time || return 1
  case "$scope" in
    local|global) ;;
    *)
      echo "pipeline status scope must be local or global; got '$scope'" >&2
      return 1
      ;;
  esac
  torii_base="$(torii_base_from_config "$config")"
  response="$(soraswap_curl_for_config "$config" -sS \
    --max-time "$SORASWAP_TORII_READ_MAX_TIME_SECS" \
    -H 'Accept: application/json' \
    -w $'\n%{http_code}' \
    "$torii_base/v1/pipeline/transactions/status?hash=$tx_hash&scope=$scope")" || return 1

  http_code="${response##*$'\n'}"
  body="${response%$'\n'*}"

  case "$http_code" in
    200)
      jq -ce --arg hash "${tx_hash:l}" --arg scope "$scope" '
        select(
          type == "object"
          and (keys == ["hash", "resolved_from", "scope", "status"])
          and .hash == $hash
          and (.hash | test("^[0-9a-f]{64}$"))
          and .scope == $scope
          and (.resolved_from == "cache" or .resolved_from == "queue" or .resolved_from == "state")
          and (.status | type) == "object"
          and ((.status | keys) == ["kind"] or (.status | keys) == ["block_height", "kind"])
          and (.status.kind == "Queued" or .status.kind == "Approved" or .status.kind == "Committed" or .status.kind == "Applied" or .status.kind == "Rejected" or .status.kind == "Expired")
          and (
            (.status | has("block_height") | not)
            or ((.status.block_height | type) == "number" and (.status.block_height | floor) == .status.block_height and .status.block_height >= 0)
          )
        )
      ' <<<"$body" || {
        echo "pipeline status for $tx_hash did not match the current public status DTO" >&2
        return 1
      }
      ;;
    404)
      return 2
      ;;
    *)
      echo "failed to fetch pipeline status for $tx_hash: HTTP $http_code: $(soraswap_redact_sensitive_text "$body")" >&2
      return 1
      ;;
  esac
}

pipeline_status_kind_from_json() {
  local response_json="$1"
  jq -er '
    select(type == "object" and (.status | type) == "object")
    | .status.kind
    | select(type == "string" and length > 0)
  ' <<<"$response_json"
}

wait_for_transaction_terminal_status() {
  local config="$1"
  local tx_hash="$2"
  local attempts="${3:-60}"
  local sleep_seconds="${4:-1}"
  local scope="${5:-global}"
  local queued_stall_max_ms="${6:-0}"
  local attempt=1
  local response kind latest_kind="" health_snapshot health_summary
  local start_ms deadline_ms now_ms health_status

  soraswap_validate_poll_window "transaction terminal wait" "$attempts" "$sleep_seconds" || return 1
  soraswap_require_nonnegative_integer_setting "transaction terminal queued-write stall threshold" "$queued_stall_max_ms" || return 1
  start_ms="$(soraswap_current_time_millis)" || return 1
  deadline_ms=$(( start_ms + attempts * 1000 ))
  while (( attempt <= attempts )); do
    if response="$(pipeline_transaction_status_json "$config" "$tx_hash" "$scope" 2>/dev/null)"; then
      kind="$(pipeline_status_kind_from_json "$response")"
      latest_kind="$kind"
      case "$kind" in
        Applied|Committed|Rejected|Expired)
          printf '%s\n' "$response"
          return 0
          ;;
      esac
    fi
    if (( queued_stall_max_ms > 0 && attempt % 15 == 0 )); then
      health_snapshot="$(soraswap_public_chain_health_snapshot_json "$config" 2>/dev/null || true)"
      if [[ -n "$health_snapshot" && "$health_snapshot" != "null" ]] \
        && soraswap_public_chain_queued_stall_detected "$health_snapshot" "$queued_stall_max_ms"; then
        health_summary="$(soraswap_public_chain_health_summary_text_from_json "$health_snapshot" 2>/dev/null || true)"
        if [[ -n "$health_summary" ]]; then
          echo "queued-write finality stall while waiting for transaction $tx_hash terminal status: $health_summary" >&2
        else
          echo "queued-write finality stall while waiting for transaction $tx_hash terminal status" >&2
        fi
        return 75
      fi
    fi
    now_ms="$(soraswap_current_time_millis)" || return 1
    if (( now_ms >= deadline_ms )); then
      break
    fi
    sleep "$sleep_seconds"
    attempt=$(( attempt + 1 ))
  done

  if [[ -n "$latest_kind" ]]; then
    echo "transaction $tx_hash did not reach a terminal pipeline status within ${attempts}s (latest: $latest_kind)" >&2
  else
    echo "transaction $tx_hash did not expose pipeline status within ${attempts}s" >&2
  fi
  soraswap_require_public_write_health_ready_for_config "$config" "transaction $tx_hash terminal status wait" || {
    health_status=$?
    (( health_status == 75 )) && return 75
    return "$health_status"
  }
  soraswap_print_public_write_health_wait_context "$config" "transaction $tx_hash terminal status wait"
  return 1
}

wait_for_transaction_terminal_or_committed() {
  local config="$1"
  local tx_hash="$2"
  local attempts="${3:-60}"
  local sleep_seconds="${4:-1}"
  local scope="${5:-global}"
  local committed_hash="${6:-$tx_hash}"
  local queued_stall_max_ms="${7:-0}"
  local attempt=1
  local response kind tx_result latest_kind="" health_snapshot health_summary
  local start_ms deadline_ms now_ms health_status

  soraswap_validate_poll_window "transaction terminal-or-committed wait" "$attempts" "$sleep_seconds" || return 1
  soraswap_require_nonnegative_integer_setting "transaction visibility queued-write stall threshold" "$queued_stall_max_ms" || return 1
  start_ms="$(soraswap_current_time_millis)" || return 1
  deadline_ms=$(( start_ms + attempts * 1000 ))
  while (( attempt <= attempts )); do
    if response="$(pipeline_transaction_status_json "$config" "$tx_hash" "$scope" 2>/dev/null)"; then
      kind="$(pipeline_status_kind_from_json "$response")"
      latest_kind="$kind"
      case "$kind" in
        Applied|Committed|Rejected|Expired)
          jq -cn --argjson status "$response" '{source:"pipeline", status:$status}'
          return 0
          ;;
      esac
    fi

    if tx_result="$(committed_transaction_result_json "$config" "$committed_hash" 2>/dev/null)"; then
      jq -cn --argjson transaction_result "$tx_result" '{source:"committed", transaction_result:$transaction_result}'
      return 0
    fi

    if (( queued_stall_max_ms > 0 && attempt % 15 == 0 )); then
      health_snapshot="$(soraswap_public_chain_health_snapshot_json "$config" 2>/dev/null || true)"
      if [[ -n "$health_snapshot" && "$health_snapshot" != "null" ]] \
        && soraswap_public_chain_queued_stall_detected "$health_snapshot" "$queued_stall_max_ms"; then
        health_summary="$(soraswap_public_chain_health_summary_text_from_json "$health_snapshot" 2>/dev/null || true)"
        if [[ -n "$health_summary" ]]; then
          echo "queued-write finality stall while waiting for transaction $tx_hash visibility: $health_summary" >&2
        else
          echo "queued-write finality stall while waiting for transaction $tx_hash visibility" >&2
        fi
        return 75
      fi
    fi

    now_ms="$(soraswap_current_time_millis)" || return 1
    if (( now_ms >= deadline_ms )); then
      break
    fi
    sleep "$sleep_seconds"
    attempt=$(( attempt + 1 ))
  done

  if [[ -n "$latest_kind" ]]; then
    echo "transaction $tx_hash did not reach a terminal pipeline status or committed lookup for $committed_hash within ${attempts}s (latest pipeline: $latest_kind)" >&2
  else
    echo "transaction $tx_hash did not expose pipeline status or committed lookup for $committed_hash within ${attempts}s" >&2
  fi
  soraswap_require_public_write_health_ready_for_config "$config" "transaction $tx_hash visibility wait" || {
    health_status=$?
    (( health_status == 75 )) && return 75
    return "$health_status"
  }
  soraswap_print_public_write_health_wait_context "$config" "transaction $tx_hash visibility wait"
  return 1
}

soraswap_contract_call_transaction_ttl_ms_for_config() {
  local config="$1"
  local transaction_ttl_ms="$SORASWAP_CONTRACT_CALL_TRANSACTION_TTL_MS"

  soraswap_require_nonnegative_integer_setting "SORASWAP_CONTRACT_CALL_TRANSACTION_TTL_MS" "$transaction_ttl_ms" || return 1
  if public_env_for_config "$config" >/dev/null 2>&1; then
    transaction_ttl_ms="${SORASWAP_PUBLIC_CONTRACT_CALL_TRANSACTION_TTL_MS:-$transaction_ttl_ms}"
    soraswap_require_nonnegative_integer_setting "SORASWAP_PUBLIC_CONTRACT_CALL_TRANSACTION_TTL_MS" "$transaction_ttl_ms" || return 1
  fi

  printf '%s\n' "$transaction_ttl_ms"
}

soraswap_contract_call_tx_committed_wait_secs() {
  local config="$1"
  local wait_secs="$SORASWAP_TX_COMMITTED_WAIT_SECS"
  local public_wait_secs="${SORASWAP_PUBLIC_TX_COMMITTED_WAIT_SECS:-}"

  soraswap_require_nonnegative_integer_setting "SORASWAP_TX_COMMITTED_WAIT_SECS" "$wait_secs" || return 1
  if public_env_for_config "$config" >/dev/null 2>&1; then
    if [[ -n "$public_wait_secs" ]]; then
      soraswap_require_nonnegative_integer_setting "SORASWAP_PUBLIC_TX_COMMITTED_WAIT_SECS" "$public_wait_secs" || return 1
      wait_secs="$public_wait_secs"
    elif (( wait_secs < 300 )); then
      wait_secs=300
    fi
  fi

  printf '%s\n' "$wait_secs"
}

soraswap_public_tx_wait_queued_stall_max_ms_for_config() {
  local config="$1"
  local max_ms=0

  if public_env_for_config "$config" >/dev/null 2>&1; then
    max_ms="$SORASWAP_PUBLIC_TX_WAIT_QUEUED_STALL_MAX_MS"
    soraswap_require_nonnegative_integer_setting "SORASWAP_PUBLIC_TX_WAIT_QUEUED_STALL_MAX_MS" "$max_ms" || return 1
  fi

  printf '%s\n' "$max_ms"
}

committed_transaction_result_json() {
  local config="$1"
  local tx_hash="$2"
  local attempts="${3:-1}"
  local sleep_seconds="${4:-1}"
  local attempt=1
  local response tx_result
  local projection="${5:-result}"

  soraswap_validate_poll_window "committed transaction result wait" "$attempts" "$sleep_seconds" || return 1
  while (( attempt <= attempts )); do
    if response="$(committed_transaction_lookup_json "$config" "$tx_hash" 2>/dev/null)"; then
      tx_result="$(jq -sce --arg projection "$projection" '
        def input_index: type == "number" and floor == . and . >= 0 and . <= 4294967295;
        select(length == 1) | .[0]
        | .output | .kind as $kind
        | if .kind == "network" and (.detail.input_index | input_index) then .detail.result
          elif .kind == "network_with_lifecycle" and (.detail.execution.input_index | input_index)
          then .detail.execution.result
          elif .kind == "c10" and .detail.source.kind == "network" and (.detail.source.detail | input_index)
          then .detail.result
          else empty end
        | select(type == "object"
            and (keys == ["Ok", "batch_transfer_outcomes", "contract_events", "nexus_fee_receipt"]
              or keys == ["Err", "batch_transfer_outcomes", "contract_events", "nexus_fee_receipt"]))
        | if $projection == "envelope" then {kind: $kind, result: .} else . end
      ' <<<"$response" 2>/dev/null || true)"
      if [[ -n "$tx_result" && "$tx_result" != "null" ]]; then
        printf '%s\n' "$tx_result"
        return 0
      fi
    fi
    sleep "$sleep_seconds"
    attempt=$(( attempt + 1 ))
  done

  echo "transaction $tx_hash result was not committed after ${attempts}s" >&2
  return 1
}

explorer_transaction_rejection_message() {
  local config="$1" tx_hash="$2" torii_base detail message
  [[ "$tx_hash" =~ '^[a-fA-F0-9]{64}$' ]] || return 1
  soraswap_validate_torii_read_max_time || return 1
  torii_base="$(torii_base_from_config "$config")" || return 1
  detail="$(soraswap_curl_for_config "$config" -fsS --max-time "$SORASWAP_TORII_READ_MAX_TIME_SECS" \
    -H 'Accept: application/json' "$torii_base/v1/explorer/transactions/$tx_hash")" || return 1
  message="$(python3 -c '
import binascii, json, sys
literal = "hash:" + sys.argv[1].upper()
expected = f"{literal}#{binascii.crc_hqx(literal.encode(), 65535):04X}"
detail = json.load(sys.stdin)
if detail.get("hash") != expected or detail.get("status") != "Rejected":
    sys.exit(1)
reason = detail.get("rejection_reason")
message = reason.get("message") if isinstance(reason, dict) else None
if not isinstance(message, str) or not message.strip():
    sys.exit(1)
print(" ".join(message[:4096].split()))
' "$tx_hash" <<<"$detail")" || return 1
  soraswap_redact_sensitive_text "$message"
}

assert_transaction_result_ok() {
  local tx_result_json="$1"
  local tx_hash="${2:-unknown}"
  local context="${3:-transaction}"
  local rejection

  if jq -se '
    length == 1 and (.[0] | type == "object"
      and keys == ["Ok", "batch_transfer_outcomes", "contract_events", "nexus_fee_receipt"]
      and (.Ok | type) == "array"
      and (.batch_transfer_outcomes | type) == "array"
      and (.contract_events | type) == "array"
      and (.nexus_fee_receipt == null or (.nexus_fee_receipt | type) == "object"))
  ' <<<"$tx_result_json" >/dev/null 2>&1; then
    return 0
  fi

  rejection="$(jq -c '.Err // .' <<<"$tx_result_json")"
  echo "$context failed for transaction $tx_hash: $rejection" >&2
  return 1
}

soraswap_record_contract_call_trace() {
  local config="$1"
  local contract_id="$2"
  local entrypoint="$3"
  local tx_hash="$4"
  local committed_hash="$5"
  local submit_attempt="${6:-1}"
  local trace_file="${SORASWAP_CONTRACT_CALL_TRACE_FILE:-}"
  local trace_dir public_env torii_url trace_json

  [[ -n "$trace_file" ]] || return 0

  trace_dir="${trace_file:h}"
  if [[ -n "$trace_dir" && "$trace_dir" != "$trace_file" ]]; then
    mkdir -p "$trace_dir" 2>/dev/null || return 0
  fi

  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  torii_url="$(torii_base_from_config "$config" 2>/dev/null || true)"
  trace_json="$(jq -cn \
    --arg generated_at "$(utc_timestamp)" \
    --arg environment "$public_env" \
    --arg torii_url "$torii_url" \
    --arg contract_id "$contract_id" \
    --arg entrypoint "$entrypoint" \
    --arg tx_hash "$tx_hash" \
    --arg committed_hash "$committed_hash" \
    --argjson submit_attempt "$submit_attempt" \
    '{
      generated_at: $generated_at,
      environment: $environment,
      torii_url: $torii_url,
      contract_id: $contract_id,
      entrypoint: $entrypoint,
      tx_hash_hex: $tx_hash,
      committed_lookup_hash_hex: $committed_hash,
      submit_attempt: $submit_attempt
    }'
  )" || return 0

  printf '%s\n' "$trace_json" >> "$trace_file" 2>/dev/null || true
}

soraswap_nested_call_gas_ceiling() {
  local ceiling="${SORASWAP_NESTED_CALL_GAS_CEILING:-50000000}"
  soraswap_require_positive_integer_setting "SORASWAP_NESTED_CALL_GAS_CEILING" "$ceiling" || return 1
  print -r -- "$ceiling"
}

soraswap_nested_call_gas_limit() {
  local config="$1" contract="$2" entrypoint="$3" payload="$4"
  local ceiling args simulation measured limit estimate=""
  local -a payload_args=()
  ceiling="$(soraswap_nested_call_gas_ceiling)" || return 1
  if [[ "$payload" != "null" ]]; then
    args="$(jq -cSe . <<<"$payload")" || return 1
    payload_args=(--args "$args")
  fi

  limit="$ceiling"
  while true; do
    simulation="$(iroha_cli_json --config "$config" contract call --simulate \
      --contract-address "$contract" --entrypoint "$entrypoint" --gas-limit "$limit" "${payload_args[@]}")" || return 1
    if ! measured="$(jq -ser --arg contract "$contract" --arg entrypoint "$entrypoint" --argjson limit "$limit" '
        select(length == 1) | .[0]
        | select(.contract_address == $contract and .entrypoint == $entrypoint and .gas_limit == $limit)
        | if .ok == true and .error == null and .fault == null then
            .gas_used | select(type == "number" and floor == . and . > 0 and . <= $limit)
          elif .ok == false and .fault.kind.kind == "OutOfGas" then "OutOfGas"
          else empty end' <<<"$simulation")"; then
      echo "native nested contract simulation failed for $contract.$entrypoint" >&2
      jq -c '{ok, error, fault, gas_used}' <<<"$simulation" >&2
      return 1
    fi
    if [[ "$measured" == "OutOfGas" ]]; then
      if [[ "$limit" == "$ceiling" ]]; then
        echo "native nested contract simulation exhausted the $ceiling gas ceiling for $contract.$entrypoint" >&2
        return 1
      fi
      # A child call temporarily reserves gas that it can refund to its caller.
      limit="$(jq -en --argjson limit "$limit" --argjson cap "$ceiling" '[($limit * 1.25 | ceil), $cap] | min')" || return 1
    elif [[ -z "$estimate" ]]; then
      estimate="$(jq -en --argjson spent "$measured" --argjson baseline "$SORASWAP_SMOKE_GAS_LIMIT" --argjson cap "$ceiling" \
        '[[($spent * 1.2 | ceil), $baseline] | max, $cap] | min')" || return 1
      if [[ "$estimate" == "$limit" ]]; then
        print -r -- "$limit"
        return 0
      fi
      limit="$estimate"
    else
      print -r -- "$limit"
      return 0
    fi
  done
}

# A negative probe needs the declared error from the committed entrypoint.
# Transport failures, transaction expiry and unrelated ledger errors all fail it.
expect_contract_call_rejection() {
  local expected="$1" contract_id="$2" entrypoint="$3" payload_json="${4:-null}"
  [[ -n "$expected" ]] || return 1
  call_contract_and_wait "$config" "$contract_id" "$entrypoint" "$payload_json" "" "" "$expected"
}

soraswap_verify_committed_rejection() {
  local config="$1" hash="$2" attempts="$3" expected="$4" envelope reason decoded
  envelope="$(committed_transaction_result_json "$config" "$hash" "$attempts" 1 envelope)" || return 1
  if ! reason="$(jq -ce '
      select((.result.Err | type == "string" and length > 0)
        and (.result.batch_transfer_outcomes | type == "array")
        and (.result.contract_events | type == "array")
        and (.result.nexus_fee_receipt == null or (.result.nexus_fee_receipt | type == "object")))
      | {kind, reason: .result.Err}
    ' <<<"$envelope")"; then
    echo "expected $expected but transaction $hash has no committed rejection" >&2
    return 1
  fi
  ensure_soraswap_contract_deploy_bin || return 1
  decoded="$("$SORASWAP_ACTIVE_CONTRACT_DEPLOY_BIN" contract-rejection --config "$config" <<<"$reason")" || return 1
  if ! jq -e --arg expected "$expected" '
    .contract == ($expected | split("::")[0]) and (.code | type == "number")
    and "\(.error_type)::\(.name) (\(.code))" == $expected
  ' <<<"$decoded" >/dev/null; then
    echo "transaction $hash did not reject with $expected" >&2
    return 1
  fi
  print -r -- "$expected tx=$hash"
}

call_contract_and_wait() {
  local config="$1"
  local contract_id="$2"
  local entrypoint="$3"
  local payload_json="${4:-null}"
  local gas_limit="${5:-$SORASWAP_SMOKE_GAS_LIMIT}"
  local expected_rejection="${7:-}"
  local response redacted_response tx_hash committed_hash terminal_json terminal_status terminal_source tx_result pipeline_json pipeline_kind
  local status_retry_count status_attempt tx_committed_wait_secs queued_stall_max_ms health_status

  if [[ -z "${5:-}" ]]; then
    case "$entrypoint" in
      # configure_seed_liquidity reads the pinned executor's pair through a nested
      # view on a sale factory's first seeding call, so it is sized the same way.
      set_nested_transfer_permission|route_swap|route_exact_in_base|route_exact_in_quote|configure_seed_liquidity|seed_liquidity|finalize_sale_activation|native_twamm_tick)
        gas_limit="$(soraswap_nested_call_gas_limit "$config" "$contract_id" "$entrypoint" "$payload_json")" || return 1
        ;;
    esac
  fi

  local -a artifact_args=()
  if [[ -n "${6:-}" ]]; then
    artifact_args=("" "$6")
  fi

  tx_committed_wait_secs="$(soraswap_contract_call_tx_committed_wait_secs "$config")" || return 1
  queued_stall_max_ms="$(soraswap_public_tx_wait_queued_stall_max_ms_for_config "$config")" || return 1
  status_retry_count="${SORASWAP_CONTRACT_CALL_STATUS_RETRY_COUNT:-}"
  if [[ -z "$status_retry_count" ]]; then
    if public_env_for_config "$config" >/dev/null 2>&1; then
      status_retry_count=1
    else
      status_retry_count=0
    fi
  fi
  soraswap_require_nonnegative_integer_setting "SORASWAP_CONTRACT_CALL_STATUS_RETRY_COUNT" "$status_retry_count" || return 1

  soraswap_require_public_submit_health_ready_for_config \
    "$config" \
    "$contract_id.$entrypoint submit" || return $?
  response="$(submit_contract_call "$config" "$contract_id" "$entrypoint" "$gas_limit" "$payload_json" "${artifact_args[@]}")" || return $?
  if ! echo "$response" \
    | jq -e '
        .ok == true
        and .submitted == true
        and (.tx_hash_hex | type) == "string"
        and (.tx_hash_hex | length) > 0
        and (.entrypoint_hash_hex | type) == "string"
        and (.entrypoint_hash_hex | length) > 0
      ' \
    >/dev/null; then
    redacted_response="$(soraswap_redact_sensitive_text "$response")"
    echo "$contract_id.$entrypoint did not return the current submitted transaction and entrypoint hashes: $redacted_response" >&2
    return 1
  fi
  tx_hash="$(echo "$response" | jq -r '.tx_hash_hex')"
  soraswap_invoke_accepted_submission_callback \
    "${SORASWAP_ACCEPTED_SUBMISSION_FUNCTION:-}" \
    "$config" \
    "$contract_id.$entrypoint accepted" \
    "$tx_hash" || return $?
  committed_hash="$(echo "$response" | jq -r '.entrypoint_hash_hex')"
  soraswap_record_contract_call_trace "$config" "$contract_id" "$entrypoint" "$tx_hash" "$committed_hash" 1
  status_attempt=0
  while (( status_attempt <= status_retry_count )); do
    status_attempt=$(( status_attempt + 1 ))
    if terminal_json="$(wait_for_transaction_terminal_or_committed "$config" "$tx_hash" "$tx_committed_wait_secs" 1 global "$committed_hash" "$queued_stall_max_ms")"; then
      break
    else
      terminal_status=$?
    fi
    if (( terminal_status == 75 )); then
      return "$terminal_status"
    fi
    echo "$contract_id.$entrypoint did not expose transaction status for $tx_hash (committed lookup hash: $committed_hash)" >&2
    if (( status_attempt > status_retry_count )); then
      return 1
    fi
    echo "$contract_id.$entrypoint retrying status lookup for $tx_hash ($status_attempt/$status_retry_count)" >&2
  done

  terminal_source="$(jq -r '.source' <<<"$terminal_json")"
  if [[ -n "$expected_rejection" ]]; then
    case "$terminal_source" in
      committed)
        if ! jq -e '.transaction_result.Err != null' <<<"$terminal_json" >/dev/null; then
          echo "$contract_id.$entrypoint expected $expected_rejection but committed without a rejection ($tx_hash)" >&2
          return 1
        fi
        ;;
      pipeline)
        pipeline_kind="$(pipeline_status_kind_from_json "$(jq -c '.status' <<<"$terminal_json")")" || return 1
        case "$pipeline_kind" in
          Rejected|Applied|Committed) ;;
          *) echo "cannot confirm $expected_rejection from pipeline status $pipeline_kind" >&2; return 1 ;;
        esac
        ;;
      *) echo "unexpected transaction wait source for $tx_hash" >&2; return 1 ;;
    esac
    soraswap_verify_committed_rejection "$config" "$committed_hash" "$tx_committed_wait_secs" "$expected_rejection"
    return $?
  fi
  case "$terminal_source" in
    pipeline)
      pipeline_json="$(jq -c '.status' <<<"$terminal_json")"
      pipeline_kind="$(pipeline_status_kind_from_json "$pipeline_json")"
      case "$pipeline_kind" in
        Applied|Committed)
          tx_result="$(committed_transaction_result_json "$config" "$committed_hash" "$tx_committed_wait_secs" 1)" || return 1
          assert_transaction_result_ok "$tx_result" "$tx_hash" "$contract_id.$entrypoint" || return 1
          ;;
        Rejected|Expired)
          if [[ "$pipeline_kind" == "Expired" ]]; then
            soraswap_require_public_write_health_ready_for_config \
              "$config" \
              "$contract_id.$entrypoint expired transaction $tx_hash" || {
                health_status=$?
                (( health_status == 75 )) && return 75
                return "$health_status"
              }
          fi
          echo "$contract_id.$entrypoint reached pipeline status $pipeline_kind for transaction $tx_hash" >&2
          if [[ "$pipeline_kind" == "Rejected" ]]; then
            local reason
            if reason="$(explorer_transaction_rejection_message "$config" "$committed_hash" 2>/dev/null)"; then
              print -r -- "$reason" >&2
            elif tx_result="$(committed_transaction_result_json "$config" "$committed_hash" 1 0 2>/dev/null)"; then
              jq -c 'select(.Err != null) | .Err' <<<"$tx_result" >&2
            fi
          fi
          return 1
          ;;
        *)
          echo "$contract_id.$entrypoint reached unexpected pipeline status for transaction $tx_hash: $pipeline_kind" >&2
          return 1
          ;;
      esac
      ;;
    committed)
      tx_result="$(jq -c '.transaction_result // null' <<<"$terminal_json")"
      assert_transaction_result_ok "$tx_result" "$tx_hash" "$contract_id.$entrypoint" || return 1
      ;;
    *)
      echo "$contract_id.$entrypoint reached unexpected transaction wait source for $tx_hash: $terminal_source" >&2
      return 1
      ;;
  esac
  echo "$tx_hash"
}

list_contracts() {
  find "$SORASWAP_ROOT/contracts" -type f -name '*.ko' | sort
}

expected_contract_ids() {
  local contract
  local -a contract_paths

  contract_paths=("${(@f)$(list_contracts)}")
  for contract in "${contract_paths[@]}"; do
    contract_id_for "$contract"
  done
}

foundation_contract_ids() {
  printf '%s\n' \
    n3x.n3x_hub \
    dlmm.dlmm_pool \
    dlmm.dlmm_router \
    batch_amm.epoch_auction \
    launchpad.liquidity_executor \
    escrow.conditional_escrow
}

expected_contract_ids_for_deploy_scope() {
  local deploy_scope="${1:-${SORASWAP_DEPLOY_SCOPE:-full}}"

  case "$deploy_scope" in
    ""|full)
      expected_contract_ids
      ;;
    foundation)
      foundation_contract_ids
      ;;
    *)
      echo "unsupported SORASWAP_DEPLOY_SCOPE: $deploy_scope" >&2
      return 2
      ;;
  esac
}

contract_relative_path() {
  local src="$1"
  local rel="$src"

  rel="${rel#$SORASWAP_ROOT/contracts/}"
  rel="${rel#$SORASWAP_ROOT/}"
  rel="${rel#contracts/}"
  printf '%s\n' "$rel"
}

compiled_path_for() {
  local src="$1"
  local rel

  rel="$(contract_relative_path "$src")"
  echo "$SORASWAP_ROOT/artifacts/compiled/${rel%.ko}.to"
}

manifest_path_for() {
  local src="$1"
  local rel

  rel="$(contract_relative_path "$src")"
  echo "$SORASWAP_ROOT/artifacts/compiled/${rel%.ko}.manifest.json"
}

contract_artifact_manifest_json() {
  local config="$1" code_file="$2" output_dir manifest_file result=0
  [[ -f "$config" && -f "$code_file" ]] || return 1
  output_dir="$(soraswap_secure_temp_directory contract-manifest)" || return 1
  manifest_file="$output_dir/manifest.json"
  {
    if iroha_cli_json --config "$config" contract manifest build --code-file "$code_file" --out "$manifest_file" >/dev/null; then
      jq -cse '
        if length == 1 and (.[0] | type) == "object"
          and (.[0].code_hash | type) == "string" and (.[0].abi_hash | type) == "string"
        then .[0] else error("expected one native artifact manifest") end
      ' "$manifest_file" || result=$?
    else
      result=$?
    fi
  } always {
    rm -f "$manifest_file" || result=1
    soraswap_secure_cleanup_owned_directory "$output_dir" || result=1
  }
  return "$result"
}

contract_artifact_manifest_hashes_json() {
  local config="$1"
  local code_file="$2"
  local manifest_json code_hash abi_hash

  manifest_json="$(contract_artifact_manifest_json "$config" "$code_file")" || return 1
  code_hash="$(normalize_hash_literal "$(jq -r '.code_hash // empty' <<<"$manifest_json")")"
  abi_hash="$(normalize_hash_literal "$(jq -r '.abi_hash // empty' <<<"$manifest_json")")"
  [[ -n "$code_hash" && "$code_hash" != "null" ]] || return 1
  [[ -n "$abi_hash" && "$abi_hash" != "null" ]] || return 1
  jq -cn --arg code_hash "$code_hash" --arg abi_hash "$abi_hash" \
    '{code_hash: $code_hash, abi_hash: $abi_hash}'
}

write_deployment_manifest() {
  local compiled_manifest="$1" manifest_out="$2" env="$3" contract_key="$4"
  local generated_at="$5" contract_source="$6" config="$7"
  local artifact_manifest_json manifest_json
  artifact_manifest_json="$(contract_artifact_manifest_json "$config" "$(compiled_path_for "$contract_source")")" || return 1
  if ! jq -e --argjson artifact "$artifact_manifest_json" \
    '.code_hash == $artifact.code_hash and .abi_hash == $artifact.abi_hash' "$compiled_manifest" >/dev/null; then
    echo "compiled manifest does not match verified bytecode for $contract_key; recompile contracts" >&2
    return 1
  fi
  manifest_json="$(jq -c \
    --arg generated_at "$generated_at" --arg environment "$env" --arg contract_key "$contract_key" \
    --arg contract_source "$(soraswap_display_path "$contract_source")" \
    '. + {generated_at:$generated_at,environment:$environment,contract_key:$contract_key,contract_source:$contract_source}' \
    <<<"$artifact_manifest_json")" || return 1
  soraswap_write_json_file_atomic "$manifest_json" "$manifest_out"
}

deployment_manifest_matches_environment() {
  local manifest_path="$1"
  local env="$2"
  local contract_key="$3"

  [[ -f "$manifest_path" ]] || return 1
  jq -e \
    --arg env "$env" \
    --arg contract_key "$contract_key" \
    '((.generated_at // "") | type == "string" and length > 0)
      and ((.environment // "") | type == "string")
      and (.environment == $env)
      and (.contract_key == $contract_key)
      and ((.code_hash // "") | type == "string" and length > 0)
      and ((.abi_hash // "") | type == "string" and length > 0)' \
    "$manifest_path" >/dev/null
}

contract_id_for() {
  local src="$1"
  local rel

  rel="$(contract_relative_path "$src")"
  rel="${rel%.ko}"
  echo "${rel//\//.}"
}

contract_alias_for() {
  local src="$1"
  local rel
  local name domain

  rel="$(contract_relative_path "$src")"
  rel="${rel%.ko}"
  name="${rel##*/}"
  domain="${rel%/*}"
  if [[ "$domain" == "$rel" ]]; then
    echo "${name}::universal"
    return 0
  fi

  domain="${domain//\//.}"
  domain="${domain//_/-}"
  echo "${name}::${domain}.universal"
}

contract_source_for_key() {
  local contract_key="$1"
  local contract_path

  while IFS= read -r contract_path; do
    if [[ "$(contract_id_for "$contract_path")" == "$contract_key" ]]; then
      echo "$contract_path"
      return 0
    fi
  done < <(list_contracts)

  return 1
}

json_array_from_lines() {
  jq -Rsc 'split("\n") | map(select(length > 0))'
}

json_sha256() {
  python3 -c 'import hashlib,sys; print(hashlib.sha256(sys.stdin.buffer.read()).hexdigest())'
}


deployment_record_path_for_env() {
  local env="$1"
  local contract_key="$2"
  echo "$SORASWAP_ROOT/deployments/${env}/${contract_key}.deploy.json"
}

deployment_records_json_for_env() {
  local env="$1"
  local deploy_scope="${SORASWAP_DEPLOY_SCOPE:-full}"
  local contract_key record_path
  local -a record_paths=()

  for contract_key in "${(@f)$(expected_contract_ids_for_deploy_scope "$deploy_scope")}"; do
    [[ -n "$contract_key" ]] || continue
    record_path="$(deployment_record_path_for_env "$env" "$contract_key")"
    if ! deployment_record_matches_current_evidence "$record_path" "$env" "$contract_key"; then
      echo "missing or invalid current deployment record for $env/$contract_key" >&2
      return 1
    fi
    record_paths+=("$record_path")
  done

  if (( ${#record_paths[@]} == 0 )); then
    echo "deployment scope $deploy_scope does not contain any contracts" >&2
    return 1
  fi

  jq -sc 'sort_by(.contract_key)' "${record_paths[@]}"
}

cleanup_stale_deployment_records_for_env() {
  local env="$1"
  local report_dir contract_key record_name record_stem manifest_name manifest_stem
  local deploy_scope="${SORASWAP_DEPLOY_SCOPE:-full}"
  local record_path
  local manifest_path
  local -A expected_contract_key_map

  report_dir="$(deployments_dir_for_env "$env")"
  for contract_key in "${(@f)$(expected_contract_ids_for_deploy_scope "$deploy_scope")}"; do
    expected_contract_key_map[$contract_key]=1
  done

  for record_path in "$report_dir"/*.deploy.json(N); do
    contract_key="$(jq -r '.contract_key // empty' "$record_path" 2>/dev/null || true)"
    if [[ -n "$contract_key" ]] \
      && [[ -n "${expected_contract_key_map[$contract_key]:-}" ]] \
      && deployment_record_matches_current_evidence "$record_path" "$env" "$contract_key"; then
      continue
    fi

    record_name="${record_path:t}"
    record_stem="${record_name%.deploy.json}"
    rm -f "$record_path"
    rm -f "$report_dir/${record_stem}.manifest.json"
  done

  for manifest_path in "$report_dir"/*.manifest.json(N); do
    manifest_name="${manifest_path:t}"
    manifest_stem="${manifest_name%.manifest.json}"

    if [[ -z "${expected_contract_key_map[$manifest_stem]:-}" ]] \
      || ! deployment_record_matches_current_evidence "$report_dir/${manifest_stem}.deploy.json" "$env" "$manifest_stem"; then
      rm -f "$manifest_path"
    fi
  done
}

deployed_contract_id_for_env() {
  local env="$1"
  local contract_key="$2"
  local record

  record="$(deployment_record_path_for_env "$env" "$contract_key")"
  deployment_record_matches_current_evidence "$record" "$env" "$contract_key" || {
    echo "current deployment record is required for $env/$contract_key" >&2
    return 1
  }
  jq -er '.contract_address' "$record"
}

deployed_contract_dataspace_alias_for_env() {
  local env="$1"
  local contract_key="$2"
  local record

  record="$(deployment_record_path_for_env "$env" "$contract_key")"
  deployment_record_matches_current_evidence "$record" "$env" "$contract_key" || {
    echo "current deployment record is required for $env/$contract_key" >&2
    return 1
  }
  jq -er '.dataspace_alias' "$record"
}

deployed_contract_dataspace_id_for_env() {
  local env="$1"
  local contract_key="$2"
  local record

  record="$(deployment_record_path_for_env "$env" "$contract_key")"
  deployment_record_matches_current_evidence "$record" "$env" "$contract_key" || {
    echo "current deployment record is required for $env/$contract_key" >&2
    return 1
  }
  jq -er '.dataspace_id' "$record"
}

contract_alias_resolve_json() {
  local config="$1"
  local contract_alias="$2"
  local output attempt=1

  soraswap_validate_contract_alias_resolve_retry_settings || return 1

  while (( attempt <= SORASWAP_CONTRACT_ALIAS_RESOLVE_RETRY_COUNT )); do
    if output="$(iroha_cli_json_or_diagnostic --config "$config" contract alias resolve "$contract_alias")"; then
      if jq -cse --arg contract_alias "$contract_alias" '
        select(length == 1) | .[0] | select(
          type == "object"
          and (keys == ["contract_address", "contract_alias", "contract_alias_binding", "contract_subject_account", "dataspace", "source"])
          and .contract_alias == $contract_alias
          and (.contract_address | type) == "string" and (.contract_address | length) > 0
          and (.contract_subject_account | type) == "string" and (.contract_subject_account | length) > 0
          and (.dataspace | type) == "string" and (.dataspace | length) > 0
          and (.source | type) == "string" and (.source | length) > 0
          and (.contract_alias_binding | type) == "object"
          and (
            (.contract_alias_binding | keys) as $binding_keys
            | ($binding_keys - ["grace_until_ms", "lease_expiry_ms"])
              == ["alias", "bound_at_ms", "status"]
          )
          and .contract_alias_binding.alias == $contract_alias
          and (.contract_alias_binding.status == "permanent" or .contract_alias_binding.status == "leased_active" or .contract_alias_binding.status == "leased_grace" or .contract_alias_binding.status == "expired_pending_cleanup")
          and (.contract_alias_binding.bound_at_ms | type) == "number"
          and (.contract_alias_binding.bound_at_ms | floor) == .contract_alias_binding.bound_at_ms
          and .contract_alias_binding.bound_at_ms >= 0
          and ((.contract_alias_binding | has("lease_expiry_ms") | not) or ((.contract_alias_binding.lease_expiry_ms | type) == "number" and (.contract_alias_binding.lease_expiry_ms | floor) == .contract_alias_binding.lease_expiry_ms and .contract_alias_binding.lease_expiry_ms >= 0))
          and ((.contract_alias_binding | has("grace_until_ms") | not) or ((.contract_alias_binding.grace_until_ms | type) == "number" and (.contract_alias_binding.grace_until_ms | floor) == .contract_alias_binding.grace_until_ms and .contract_alias_binding.grace_until_ms >= 0))
          and (
            if .contract_alias_binding.status == "permanent" then
              (.contract_alias_binding | has("lease_expiry_ms") | not)
              and (.contract_alias_binding | has("grace_until_ms") | not)
            elif .contract_alias_binding.status == "leased_grace" then
              (.contract_alias_binding | has("lease_expiry_ms"))
              and (.contract_alias_binding | has("grace_until_ms"))
              and .contract_alias_binding.grace_until_ms >= .contract_alias_binding.lease_expiry_ms
            else
              (.contract_alias_binding | has("lease_expiry_ms"))
              and (
                (.contract_alias_binding | has("grace_until_ms") | not)
                or .contract_alias_binding.grace_until_ms >= .contract_alias_binding.lease_expiry_ms
              )
            end
          )
          and (
            (.contract_alias_binding | has("lease_expiry_ms") | not)
            or .contract_alias_binding.lease_expiry_ms >= .contract_alias_binding.bound_at_ms
          )
        )
      ' <<<"$output"; then
        return 0
      fi
      echo "contract alias resolve output did not match the current DTO for $contract_alias" >&2
      return 1
    fi
    if [[ "$output" == *"contract alias"*"not found"* ]]; then
      return 2
    fi
    (( attempt >= SORASWAP_CONTRACT_ALIAS_RESOLVE_RETRY_COUNT )) && break
    sleep "$SORASWAP_CONTRACT_ALIAS_RESOLVE_RETRY_DELAY_SECS"
    attempt=$(( attempt + 1 ))
  done

  echo "contract alias resolve CLI request failed for $contract_alias: $(soraswap_redact_sensitive_text "$output")" >&2
  return 1
}

is_contract_address_literal() {
  local value="$1"
  [[ "$value" == irohac1* ]]
}

contract_subject_account_for_literal() {
  local config="$1"
  local literal="$2"
  local chain_discriminant helper_bin

  if [[ -z "$literal" ]]; then
    return 1
  fi
  if ! is_contract_address_literal "$literal"; then
    echo "$literal"
    return 0
  fi

  chain_discriminant="$(network_prefix_for_config "$config")" || return 1
  ensure_account_literal_reencode_bin || return 1
  helper_bin="$SORASWAP_ACTIVE_ACCOUNT_LITERAL_REENCODE_BIN"

  "$helper_bin" \
    --contract-address "$literal" \
    --to-chain-discriminant "$chain_discriminant" 2>/dev/null \
    | tail -n 1 \
    | tr -d '\r\n'
}

deployment_record_json_matches_current_schema() {
  local record_json="$1"
  local expected_env="${2:-}"
  local expected_contract_key="${3:-}"
  local response_json

  if ! jq -e \
    --arg expected_env "$expected_env" \
    --arg expected_contract_key "$expected_contract_key" \
    --arg expected_dataspace_alias "$SORASWAP_DEPLOYMENT_DATASPACE_ALIAS" \
    --arg expected_dataspace_id "$SORASWAP_DEPLOYMENT_DATASPACE_ID" \
    '
      def uint: type == "number" and floor == . and . >= 0;
      def nonempty_string: type == "string" and length > 0;
      def decimal_string: type == "string" and test("^(0|[1-9][0-9]*)$");
      def lower_hash: type == "string" and test("^[0-9a-f]{64}$");
      type == "object"
      and keys == [
        "abi_hash_hex",
        "chain_fingerprint",
        "code_hash_hex",
        "contract_address",
        "contract_alias",
        "contract_key",
        "contract_source",
        "dataspace_alias",
        "dataspace_id",
        "deploy_nonce",
        "deploy_strategy",
        "environment",
        "generated_at",
        "response"
      ]
      and (.contract_key | nonempty_string)
      and ($expected_contract_key == "" or .contract_key == $expected_contract_key)
      and (.generated_at | nonempty_string)
      and (.environment == "local" or .environment == "testnet" or .environment == "production")
      and ($expected_env == "" or .environment == $expected_env)
      and (.contract_source | nonempty_string)
      and (.contract_alias | nonempty_string)
      and .dataspace_alias == $expected_dataspace_alias
      and .dataspace_id == $expected_dataspace_id
      and (.dataspace_id | decimal_string)
      and (
        .contract_alias | endswith("." + $expected_dataspace_alias)
          or endswith("::" + $expected_dataspace_alias)
      )
      and (.contract_address | nonempty_string)
      and (.deploy_nonce | uint)
      and (.code_hash_hex | lower_hash)
      and (.abi_hash_hex | lower_hash)
      and .deploy_strategy == "soraswap_contract_deploy"
      and ((.chain_fingerprint | type) == "object")
      and (.chain_fingerprint | keys) == ["block_1_hash", "chain", "torii_url"]
      and (.chain_fingerprint.torii_url | nonempty_string)
      and (.chain_fingerprint.chain | nonempty_string)
      and (.chain_fingerprint.block_1_hash | nonempty_string)
      and ((.response | type) == "object")
      and .response.receipt.chain_id == .chain_fingerprint.chain
      and .response.receipt.contract_alias == .contract_alias
      and (.response.receipt.dataspace_id | tostring) == .dataspace_id
      and .response.receipt.contract_address == .contract_address
      and .response.preflight.deploy_nonce == .deploy_nonce
      and (.response.receipt.code_hash | capture("^hash:(?<body>[0-9A-F]{64})#[0-9A-F]{4}$").body | ascii_downcase) == .code_hash_hex
      and (.response.receipt.abi_hash | capture("^hash:(?<body>[0-9A-F]{64})#[0-9A-F]{4}$").body | ascii_downcase) == .abi_hash_hex
    ' <<<"$record_json" >/dev/null 2>&1; then
    return 1
  fi

  response_json="$(jq -ce '.response' <<<"$record_json")" || return 1
  native_contract_deploy_response_matches_current_schema_json "$response_json"
}

deployment_record_matches_current_schema() {
  local record_path="$1"
  local expected_env="${2:-}"
  local expected_contract_key="${3:-}"
  local record_json

  [[ -f "$record_path" ]] || return 1
  record_json="$(jq -ce . "$record_path" 2>/dev/null)" || return 1
  deployment_record_json_matches_current_schema \
    "$record_json" \
    "$expected_env" \
    "$expected_contract_key"
}

deployment_records_snapshot_matches_current_schema() {
  local snapshot_path="$1"
  local expected_env="${2:-}"
  local snapshot_json record_json snapshot_chain

  [[ -f "$snapshot_path" ]] || return 1
  snapshot_json="$(jq -ce . "$snapshot_path" 2>/dev/null)" || return 1
  if ! jq -e --arg expected_env "$expected_env" '
    def nonempty_string: type == "string" and length > 0;
    type == "object"
    and keys == ["chain_fingerprint", "contracts", "environment", "generated_at", "status"]
    and (.generated_at | nonempty_string)
    and (.environment == "local" or .environment == "testnet" or .environment == "production")
    and ($expected_env == "" or .environment == $expected_env)
    and .status == "completed"
    and ((.chain_fingerprint | type) == "object")
    and (.chain_fingerprint | keys) == ["block_1_hash", "chain", "torii_url"]
    and (.chain_fingerprint.torii_url | nonempty_string)
    and (.chain_fingerprint.chain | nonempty_string)
    and (.chain_fingerprint.block_1_hash | nonempty_string)
    and ((.contracts | type) == "array")
    and (.contracts | length) > 0
    and ([.contracts[].contract_key] | length == (unique | length))
  ' <<<"$snapshot_json" >/dev/null 2>&1; then
    return 1
  fi

  snapshot_chain="$(jq -ce '.chain_fingerprint' <<<"$snapshot_json")" || return 1
  while IFS= read -r record_json; do
    [[ -n "$record_json" ]] || return 1
    deployment_record_json_matches_current_schema "$record_json" "$expected_env" || return 1
    jq -e --argjson snapshot_chain "$snapshot_chain" \
      '.chain_fingerprint == $snapshot_chain' <<<"$record_json" >/dev/null 2>&1 || return 1
  done < <(jq -c '.contracts[]' <<<"$snapshot_json")
}

deployment_record_matches_current_chain() {
  local record_path="$1"
  local fingerprint_json="$2"
  local expected_env="${3:-}"
  local normalized_fingerprint_json

  deployment_record_matches_current_schema "$record_path" "$expected_env" || return 1

  normalized_fingerprint_json="$(normalize_json_or_null "$fingerprint_json")" || return 1
  if [[ "$normalized_fingerprint_json" == "null" ]]; then
    return 1
  fi

  jq -e \
    --argjson current "$normalized_fingerprint_json" \
    --arg expected_env "$expected_env" \
    '

      .chain_fingerprint == $current
	    ' "$record_path" >/dev/null
}

deployment_record_matches_environment() {
  local record_path="$1"
  local env="$2"

  deployment_record_matches_current_schema "$record_path" "$env"
}

deployment_record_hashes_match_manifest() {
  local record_path="$1"
  local manifest_path="$2"
  local manifest_code_hash manifest_abi_hash

  [[ -f "$record_path" && -f "$manifest_path" ]] || return 1
  manifest_code_hash="$(manifest_code_hash_hex "$manifest_path")"
  manifest_abi_hash="$(manifest_abi_hash_hex "$manifest_path")"
  [[ -n "$manifest_code_hash" && "$manifest_code_hash" != "null" ]] || return 1
  [[ -n "$manifest_abi_hash" && "$manifest_abi_hash" != "null" ]] || return 1

  jq -e \
    --arg manifest_code_hash "$manifest_code_hash" \
    --arg manifest_abi_hash "$manifest_abi_hash" \
    '
      .code_hash_hex == $manifest_code_hash
      and .abi_hash_hex == $manifest_abi_hash
    ' "$record_path" >/dev/null
}

deployment_record_matches_current_evidence() {
  local record_path="$1"
  local env="$2"
  local contract_key="${3:-}"
  local chain_fingerprint_json manifest_path

  if [[ -z "$contract_key" ]]; then
    contract_key="$(jq -r '.contract_key // empty' "$record_path" 2>/dev/null || true)"
  fi
  [[ -n "$contract_key" ]] || return 1
  deployment_record_matches_current_schema "$record_path" "$env" "$contract_key" || return 1

  chain_fingerprint_json="$(current_or_saved_chain_fingerprint_json_for_env "$env")" || return 1
  if [[ "$chain_fingerprint_json" != "null" ]] \
    && ! deployment_record_matches_current_chain "$record_path" "$chain_fingerprint_json" "$env"; then
    return 1
  fi

  manifest_path="$(deployments_dir_for_env "$env")/${contract_key}.manifest.json"
  deployment_manifest_matches_environment "$manifest_path" "$env" "$contract_key" || return 1
  deployment_record_hashes_match_manifest "$record_path" "$manifest_path"
}

ensure_deployment_records_current() {
  local env="$1"
  local config="$2"
  local record_path contract_key manifest_path expected_code_hash
  local -a expected_contract_keys

  expected_contract_keys=("${(@f)$(expected_contract_ids)}")
  for contract_key in "${expected_contract_keys[@]}"; do
    record_path="$(deployment_record_path_for_env "$env" "$contract_key")"
    manifest_path="$SORASWAP_ROOT/deployments/${env}/${contract_key}.manifest.json"
    expected_code_hash=""
    if deployment_manifest_matches_environment "$manifest_path" "$env" "$contract_key"; then
      expected_code_hash="$(manifest_code_hash_hex "$manifest_path")"
    fi
    if [[ ! -f "$record_path" ]] \
      || [[ -z "$expected_code_hash" ]] \
      || ! deployment_record_matches_current_evidence "$record_path" "$env" "$contract_key" \
      || ! live_contract_deployment_from_record "$config" "$record_path" "$expected_code_hash" "$env" >/dev/null 2>&1; then
      echo "current $env deployment evidence is missing or invalid for $contract_key; run the exact soraswap_contract_deploy workflow" >&2
      return 1
    fi
  done

  refresh_deployment_records_snapshot_latest_for_env "$env" >/dev/null
}

confirm_contract_deploy_response() {
  local config="$1" response_json="$2" contract_key="$3" expected_code_hash="$4"
  response_json="$(normalize_contract_deploy_response_json "$response_json")" || return 1
  if ! jq -e --arg expected_code_hash "$expected_code_hash" \
    --arg chain_id "$(config_chain_id_from_config "$config")" \
    --arg network_id "$(network_id_from_config "$config")" '
      .receipt.chain_id == $chain_id and .receipt.network_id == $network_id
      and (.receipt.code_hash | capture("^hash:(?<body>[0-9A-F]{64})#[0-9A-F]{4}$").body | ascii_downcase) == $expected_code_hash
    ' <<<"$response_json" >/dev/null 2>&1; then
    echo "$contract_key.deploy receipt does not match the selected chain/network and compiled artifact" >&2
    return 1
  fi
  jq -c '.receipt' <<<"$response_json"
}

capture_confirm_contract_deploy_response() {
  local stderr_path output result_status

  stderr_path="$(mktemp "${TMPDIR:-/tmp}/soraswap-contract-deploy-confirm.XXXXXX")" || return 1
  if output="$(confirm_contract_deploy_response "$@" 2>"$stderr_path")"; then
    if [[ -s "$stderr_path" ]]; then
      cat "$stderr_path" >&2
    fi
    rm -f "$stderr_path"
    printf '%s\n' "$output"
    return 0
  else
    result_status=$?
  fi
  if [[ -s "$stderr_path" ]]; then
    cat "$stderr_path"
  fi
  rm -f "$stderr_path"
  return "$result_status"
}

live_contract_deployment_from_record() {
  local config="$1"
  local record_path="$2"
  local expected_code_hash="$3"
  local expected_env="${4:-}"
  local response_json current_code_hash contract_alias resolved_response
  local contract_key contract_address chain_fingerprint_json
  local liveness_error resolve_error

  contract_key="$(jq -r '.contract_key // empty' "$record_path" 2>/dev/null || true)"
  [[ -n "$contract_key" ]] || return 1
  deployment_record_matches_current_schema "$record_path" "$expected_env" "$contract_key" || return 1
  chain_fingerprint_json="$(chain_fingerprint_json_or_null)" || return 1
  if [[ "$chain_fingerprint_json" != "null" ]]; then
    deployment_record_matches_current_chain "$record_path" "$chain_fingerprint_json" "$expected_env" || return 1
  fi

  response_json="$(jq -ce '.response' "$record_path")" || return 1
  current_code_hash="$(jq -r '.receipt.code_hash | capture("^hash:(?<body>[0-9A-F]{64})#[0-9A-F]{4}$").body | ascii_downcase' <<<"$response_json")"
  if [[ -n "$expected_code_hash" && "$current_code_hash" != "$expected_code_hash" ]]; then
    return 1
  fi

  if ! contract_code_bytes_visible_by_code_hash "$config" "$current_code_hash" "$(jq -r '.dataspace_id' "$record_path")"; then
    return 1
  fi

  contract_address="$(jq -r '.contract_address' "$record_path")"
  if contract_liveness_probe_entrypoint_for_key "$contract_key" >/dev/null 2>&1; then
    if ! liveness_error="$(wait_for_contract_instance_liveness "$config" "$contract_key" "$contract_address" 8 1 2>&1 >/dev/null)"; then
      [[ -n "$liveness_error" ]] && printf '%s\n' "$liveness_error" >&2
      return 1
    fi
  fi

  contract_alias="$(jq -r '.contract_alias' "$record_path")"
  if ! resolved_response="$(contract_alias_resolve_json "$config" "$contract_alias" 2>&1)"; then
    resolve_error="$resolved_response"
    [[ -n "$resolve_error" ]] && printf '%s\n' "$resolve_error" >&2
    return 1
  fi
  if ! jq -e \
    --arg contract_address "$contract_address" \
    --arg dataspace_id "$(jq -r '.dataspace_id' "$record_path")" \
    '
      .contract_address == $contract_address
      and .dataspace == $dataspace_id
    ' <<<"$resolved_response" >/dev/null; then
    return 1
  fi

  jq -c '.receipt' <<<"$response_json"
}

deploy_one() {
  local config="$1"
  local src="$2"
  local env="$3"
  local contract_key contract_alias manifest_out deploy_out code_file compiled_manifest
  local dataspace_alias dataspace_id
  local expected_code_hash expected_abi_hash artifact_hashes_json record_json existing_confirmation
  local deploy_output response_json redacted_output confirm_output deploy_strategy detail_json
  local chain_discriminant expected_chain_id
  local chain_fingerprint_json chain_fingerprint_json_compact response_json_compact generated_at
  local deploy_status

  contract_key="$(contract_id_for "$src")"
  contract_alias="$(contract_alias_for "$src")"
  dataspace_alias="$SORASWAP_DEPLOYMENT_DATASPACE_ALIAS"
  dataspace_id="$SORASWAP_DEPLOYMENT_DATASPACE_ID"
  manifest_out="$SORASWAP_ROOT/deployments/${env}/${contract_key}.manifest.json"
  deploy_out="$(deployment_record_path_for_env "$env" "$contract_key")"
  code_file="$(compiled_path_for "$src")"
  compiled_manifest="$(manifest_path_for "$src")"
  artifact_hashes_json="$(contract_artifact_manifest_hashes_json "$config" "$code_file")" || return 1
  expected_code_hash="$(jq -r '.code_hash' <<<"$artifact_hashes_json")"
  expected_abi_hash="$(jq -r '.abi_hash' <<<"$artifact_hashes_json")"
  if [[ "$expected_code_hash" != "$(manifest_code_hash_hex "$compiled_manifest")" \
    || "$expected_abi_hash" != "$(manifest_abi_hash_hex "$compiled_manifest")" ]]; then
    echo "compiled manifest does not match verified bytecode for $contract_key; recompile contracts" >&2
    return 1
  fi
  chain_discriminant="$(chain_discriminant_for_env_config "$env" "$config")"
  expected_chain_id="$(config_chain_id_from_config "$config")" || return 1
  chain_fingerprint_json="$(current_or_saved_chain_fingerprint_json_for_env "$env")" || return 1
  require_deployment_evidence_chain_fingerprint "$env" "$chain_fingerprint_json" "single contract deployment" || return 1
  chain_fingerprint_json_compact="$(compact_json_or_fail "$contract_key.chain_fingerprint_json" "$chain_fingerprint_json")"
  mkdir -p "$(dirname "$manifest_out")"

  if deployment_record_matches_current_chain "$deploy_out" "$chain_fingerprint_json" "$env" \
    && deployment_record_matches_environment "$deploy_out" "$env"; then
    if existing_confirmation="$(live_contract_deployment_from_record "$config" "$deploy_out" "$expected_code_hash" "$env")"; then
      generated_at="$(jq -r '.generated_at // empty' "$deploy_out" 2>/dev/null || true)"
      if [[ -z "$generated_at" ]]; then
        generated_at="$(utc_timestamp)"
      fi
      existing_confirmation="$(compact_json_or_fail "$contract_key.existing_confirmation" "$existing_confirmation")"
      write_deployment_manifest \
        "$compiled_manifest" \
        "$manifest_out" \
        "$env" \
        "$contract_key" \
        "$generated_at" \
        "$src" \
        "$config"
      detail_json="$(jq -cn \
        --arg contract_key "$contract_key" \
        --argjson record "$(cat "$deploy_out")" \
        --argjson confirmation "$existing_confirmation" \
        '{
          contract_key: $contract_key,
          reason: "matching live deployment record",
          record: $record,
          confirmation: $confirmation
        }')"
      deploy_report_set_contract "$env" "$contract_key" "skipped" "$detail_json"
      return 0
    fi
  fi

  detail_json="$(jq -cn \
    --arg contract_key "$contract_key" \
    --arg contract_alias "$contract_alias" \
    '{contract_key: $contract_key, contract_alias: $contract_alias}')"
  deploy_report_set_contract "$env" "$contract_key" "running" "$detail_json"

  if deploy_output="$(submit_contract_deploy_file "$config" "$code_file" "$contract_alias" 2>&1)"; then
    deploy_status=0
  else
    deploy_status=$?
    redacted_output="$(soraswap_redact_sensitive_text "$deploy_output")"
    deploy_report_set_contract "$env" "$contract_key" "failed" "$(jq -cn \
      --arg contract_key "$contract_key" \
      --arg error "$redacted_output" \
      '{contract_key: $contract_key, stage: "soraswap_contract_deploy", error: $error}')"
    [[ -z "$redacted_output" ]] || printf '%s\n' "$redacted_output" >&2
    return "$deploy_status"
  fi

  if ! response_json="$(normalize_contract_deploy_response_json "$deploy_output")"; then
    redacted_output="$(soraswap_redact_sensitive_text "$deploy_output")"
    deploy_report_set_contract "$env" "$contract_key" "failed" "$(jq -cn \
      --arg contract_key "$contract_key" \
      --arg response "$redacted_output" \
      '{contract_key: $contract_key, stage: "soraswap_contract_deploy_normalize", response: $response}')"
    echo "unable to normalize soraswap_contract_deploy response for $contract_key: $redacted_output" >&2
    return 1
  fi
  if ! jq -e \
    --arg chain_id "$expected_chain_id" \
    --argjson chain_discriminant "$chain_discriminant" \
    --arg dataspace_alias "$dataspace_alias" \
    --arg dataspace_id "$dataspace_id" \
    --arg contract_alias "$contract_alias" \
    --arg code_hash_hex "$expected_code_hash" \
    '
      .receipt.chain_id == $chain_id
      and .receipt.chain_discriminant == $chain_discriminant
      and (.receipt.dataspace_id | tostring) == $dataspace_id
      and .receipt.contract_alias == $contract_alias
      and (.receipt.code_hash | capture("^hash:(?<body>[0-9A-F]{64})#[0-9A-F]{4}$").body | ascii_downcase) == $code_hash_hex
    ' <<<"$response_json" >/dev/null; then
    redacted_output="$(soraswap_redact_sensitive_text "$response_json")"
    deploy_report_set_contract "$env" "$contract_key" "failed" "$(jq -cn \
      --arg contract_key "$contract_key" \
      --arg response "$redacted_output" \
      '{contract_key: $contract_key, stage: "soraswap_contract_deploy_validate", response: $response}')"
    echo "unexpected soraswap_contract_deploy response for $contract_key: $redacted_output" >&2
    return 1
  fi

  if confirm_output="$(capture_confirm_contract_deploy_response "$config" "$response_json" "$contract_key" "$expected_code_hash")"; then
    :
  else
    redacted_output="$(soraswap_redact_sensitive_text "$confirm_output")"
    deploy_report_set_contract "$env" "$contract_key" "failed" "$(jq -cn \
      --arg contract_key "$contract_key" \
      --arg response "$response_json" \
      --arg error "$redacted_output" \
      '{contract_key: $contract_key, stage: "soraswap_contract_deploy_confirm", response: $response, error: $error}')"
    echo "soraswap_contract_deploy completed for $contract_key but confirmation failed: $redacted_output" >&2
    return 1
  fi

  deploy_strategy="soraswap_contract_deploy"
  response_json_compact="$(compact_json_or_fail "$contract_key.response_json" "$response_json")"
  generated_at="$(utc_timestamp)"
  record_json="$(jq -cn \
    --arg contract_key "$contract_key" \
    --arg generated_at "$generated_at" \
    --arg environment "$env" \
    --arg contract_source "$(soraswap_display_path "$src")" \
    --arg contract_alias "$contract_alias" \
    --arg dataspace_alias "$dataspace_alias" \
    --arg dataspace_id "$dataspace_id" \
    --arg code_hash_hex "$expected_code_hash" \
    --arg abi_hash_hex "$expected_abi_hash" \
    --arg deploy_strategy "$deploy_strategy" \
    --argjson response "$response_json_compact" \
    --argjson chain_fingerprint "$chain_fingerprint_json_compact" \
    '{
      contract_key: $contract_key,
      generated_at: $generated_at,
      environment: $environment,
      contract_source: $contract_source,
      contract_alias: $contract_alias,
      dataspace_alias: $dataspace_alias,
      dataspace_id: $dataspace_id,
      contract_address: $response.receipt.contract_address,
      deploy_nonce: $response.preflight.deploy_nonce,
      code_hash_hex: $code_hash_hex,
      abi_hash_hex: $abi_hash_hex,
      deploy_strategy: $deploy_strategy,
      chain_fingerprint: $chain_fingerprint,
      response: $response
    }')"
  if ! deployment_record_json_matches_current_schema "$record_json" "$env" "$contract_key"; then
    echo "refusing to write deployment record that does not match the closed current schema: $contract_key" >&2
    return 1
  fi
  soraswap_write_json_file_atomic "$record_json" "$deploy_out" || return 1
  write_deployment_manifest \
    "$compiled_manifest" \
    "$manifest_out" \
    "$env" \
    "$contract_key" \
    "$generated_at" \
    "$src" \
    "$config"
  deploy_report_set_contract "$env" "$contract_key" "$deploy_strategy" "$record_json"
}

ensure_client() {
  local config="$1"
  local public_env

  require_file "$config"
  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  if [[ "$public_env" == "production" ]]; then
    soraswap_require_secure_production_client_config "$config" || return 1
  fi
  configure_cli_account_chain_discriminant "$config"
}

ensure_public_signer_ready() {
  local config="$1"
  local account_id="$2"
  local mode="${3:-autofund}"
  local fee_label
  local fee_asset_id
  local balance="0"
  local positive_assets_json='[]'
  local assets_json
  local skip_ready_check="${SORASWAP_SKIP_PUBLIC_SIGNER_READY_CHECK:-0}"
  local public_env required_minimum="0"

  soraswap_require_binary_integer_setting "SORASWAP_SKIP_PUBLIC_SIGNER_READY_CHECK" "$skip_ready_check" || return 1
  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  if [[ "$public_env" == "production" ]]; then
    required_minimum="$(soraswap_production_min_fee_balance)" || return 1
    if [[ "$skip_ready_check" == "1" ]]; then
      echo "SORASWAP_SKIP_PUBLIC_SIGNER_READY_CHECK is not permitted for production" >&2
      return 1
    fi
  fi

  fee_label="$(fee_asset_label_for_config "$config")"
  fee_asset_id="$(fee_asset_definition_id_for_config "$config")"

  if [[ "$skip_ready_check" == "1" ]]; then
    echo "skipping public signer readiness check for $account_id"
    return 0
  fi

  if account_exists "$config" "$account_id"; then
    if ! assets_json="$(account_assets_json "$config" "$account_id")"; then
      echo "could not query live assets for public signer $account_id; Torii asset listing is unavailable" >&2
      return 1
    fi
    balance="$(asset_value_from_account_assets_json "$assets_json" "$fee_asset_id")"
    if [[ "$public_env" == "production" ]] && numeric_gte "$balance" "$required_minimum"; then
      echo "production signer ready: $account_id holds $balance of $fee_label ($fee_asset_id), meeting the approved minimum $required_minimum"
      return 0
    elif [[ "$public_env" != "production" ]] && numeric_gt_zero "$balance"; then
      echo "public signer ready: $account_id holds $balance of $fee_label ($fee_asset_id)"
      return 0
    fi
    positive_assets_json="$(positive_asset_balances_from_account_assets_json "$assets_json")"
  fi

  if [[ "$mode" == "autofund" ]] && is_taira_public_config "$config"; then
    echo "run current Iroha Taira write canary for testnet signer: $account_id"
    if ! iroha_taira_write_canary_with_config_signer "$config" "$account_id" >/dev/null; then
      return 1
    fi
    wait_for_account_exists "$config" "$account_id" 15 1 >/dev/null || true
    if balance="$(wait_for_positive_asset_balance_id "$config" "$fee_asset_id" "$account_id" 15 1)"; then
      echo "Taira write canary funded and verified signer: $account_id -> $balance $fee_label ($fee_asset_id)"
      return 0
    fi
    if assets_json="$(account_assets_json "$config" "$account_id" 2>/dev/null)"; then
      positive_assets_json="$(positive_asset_balances_from_account_assets_json "$assets_json")"
    else
      positive_assets_json='[]'
    fi
    if jq -e 'length > 0' >/dev/null <<<"$positive_assets_json"; then
      echo "Taira write canary completed but the signer holds unexpected live assets; expected $fee_label ($fee_asset_id): $positive_assets_json" >&2
      return 1
    fi
    echo "Taira write-canary receipt was successful but $fee_label ($fee_asset_id) did not become query-visible" >&2
    return 1
  fi

  if jq -e 'length > 0' >/dev/null <<<"$positive_assets_json"; then
    echo "public signer holds live assets, but not the configured fee asset $fee_label ($fee_asset_id): $positive_assets_json" >&2
  fi

  if is_taira_public_config "$config"; then
    echo "testnet signer is not funded for public deploy/smoke: $account_id" >&2
    echo "run from repo root with SORASWAP_TAIRA_ONBOARDING_TOKEN_FILE set to the owner-only token file:" >&2
    echo "SORASWAP_ALLOW_TESTNET_MUTATIONS=1 SORASWAP_CLIENT_CONFIG=\"$(soraswap_display_path "$config")\" scripts/fund_testnet_signer.sh" >&2
    return 1
  fi

  if [[ "$public_env" == "production" ]]; then
    echo "production signer fee balance is below the approved minimum: $balance < $required_minimum $fee_label ($fee_asset_id)" >&2
  else
    echo "public signer is not funded for deploy/smoke: $account_id" >&2
    echo "fund the configured signer with $fee_label ($fee_asset_id) before running this public environment" >&2
  fi
  return 1
}


account_permissions_json() {
  local config="$1" account_id="$2" page

  page="$(iroha_cli_json --config "$config" account permission list --id "$account_id" --all)" || return 1
  jq -sce '
    if length == 1 then .[0] else error("expected one permission page") end
    | if type == "object"
        and (keys == ["items", "next_cursor"] or keys == ["items", "next_cursor", "total"])
        and .next_cursor == null and (.items | type == "array")
        and (if has("total") then .total == (.items | length) else true end)
        and all(.items[]; type == "object" and keys == ["name", "payload"]
          and (.name | type == "string" and length > 0))
      then .items else error("invalid or incomplete native permission page") end
  ' <<<"$page"
}

account_has_exact_permission_json() {
  local config="$1"
  local account_id="$2"
  local expected_permission_json="$3"
  local permissions_json

  permissions_json="$(account_permissions_json "$config" "$account_id")" || return 1
  jq -e \
    --argjson expected "$expected_permission_json" \
    'any(.[]; .name == $expected.name and .payload == $expected.payload)' \
    >/dev/null <<<"$permissions_json"
}

ensure_contract_permission() {
  local config="$1" account_id="$2" contract="$3" permission="$4"
  ensure_exact_account_permission_json "$config" "$account_id" "$(jq -cn \
    --arg contract "$contract" --arg permission "$permission" \
    '{name: "CanUseContractPermission", payload: {contract: $contract, permission: $permission}}')"
}

ensure_contract_lifecycle_permission() {
  local config="$1" account_id="$2" contract="$3" entrypoint="$4"
  case "$entrypoint" in
    hajimari|kaizen) ;;
    *) echo "invalid lifecycle entrypoint: $entrypoint" >&2; return 1 ;;
  esac
  ensure_exact_account_permission_json "$config" "$account_id" "$(jq -cn \
    --arg contract "$contract" --arg entrypoint "$entrypoint" \
    '{name: "CanInvokeContractEntrypoint", payload: {contract: $contract, entrypoint: $entrypoint}}')"
}

soraswap_asset_scale_for_definition() {
  local config="$1" definition="$2"
  iroha_cli_json --config "$config" ledger asset definition get --id "$definition" \
    | jq -ser --arg id "$definition" 'select(length == 1) | .[0]
        | select(.id == $id and (.spec | type == "object" and has("scale")))
        | .spec.scale // 28 | select(type == "number" and floor == . and . >= 0 and . <= 28)'
}

contract_transfer_permission_json() {
  local config="$1" source_account="$2" asset_definition="$3"
  local definition_json asset_literal

  definition_json="$(iroha_cli_json --config "$config" ledger asset definition get --id "$asset_definition")" || return 1
  # Universal contracts use unscoped Global balances. A restricted definition
  # requires a nonzero dataspace and cannot be used by this deployment surface.
  if ! jq -e --arg id "$asset_definition" \
    '.id == $id and .balance_scope_policy == "Global"' \
    <<<"$definition_json" >/dev/null; then
    echo "universal contracts require a Global asset definition: $asset_definition" >&2
    return 1
  fi
  asset_literal="$asset_definition#$source_account"
  jq -cn --arg asset "$asset_literal" '{name:"CanTransferAsset",payload:{asset:$asset}}'
}

ensure_contract_transfer_permission() {
  local config="$1" grantee="$2" source_account="$3" asset_definition="$4"
  local permission_json
  permission_json="$(contract_transfer_permission_json "$config" "$source_account" "$asset_definition")" || return 1
  ensure_exact_account_permission_json "$config" "$grantee" "$permission_json"
}

canonical_permission_json() {
  # Native Permission deserializes its bounded Json payload from canonical lexical bytes.
  jq -cSse 'select(length == 1) | .[0]
    | select(type == "object" and keys == ["name", "payload"]
        and (.name | type == "string" and length > 0))'
}

encode_local_bootstrap_operator_grants() (
  local config="$1" account_id="$2" missing="$3" tmp_config iroha_bin permission exit_code=0
  ensure_iroha_cli_bin || return 1
  iroha_bin="${SORASWAP_ACTIVE_IROHA_CLI_BIN:-$SORASWAP_IROHA_ROOT/target/debug/iroha}"
  tmp_config="$(materialize_cli_compatible_config "$config")" || return 1
  {
    for permission in "${(@f)missing}"; do
      if ! "$iroha_bin" --machine --config "$tmp_config" --emit-instructions account permission grant \
        --id "$account_id" <<<"$permission"; then
        exit_code=1
        break
      fi
    done
  } always {
    if ! soraswap_cleanup_owned_file "$tmp_config"; then
      exit_code=1
    fi
  }
  return "$exit_code"
)

ensure_local_bootstrap_operator_permissions() {
  local config="$1" account_id="$2" permission_lines="$3"
  local expected current missing encoded instructions grant_output attempt max_attempts retry_delay
  if public_env_for_config "$config" >/dev/null; then
    echo "local bootstrap permission batching requires a local config" >&2
    return 1
  fi
  expected="$(jq -cSse 'select(length > 0 and all(.[];
    type == "object" and keys == ["name","payload"] and
    (.name == "CanUseContractPermission" or .name == "CanInvokeContractEntrypoint")))
    | reduce .[] as $grant ([]; if index($grant) == null then . + [$grant] else . end)' <<<"$permission_lines")" || return 1
  max_attempts="${SORASWAP_LEDGER_SUBMIT_RETRY_ATTEMPTS:-6}"
  retry_delay="${SORASWAP_LEDGER_SUBMIT_RETRY_DELAY_SECS:-3}"
  soraswap_require_positive_integer_setting "SORASWAP_LEDGER_SUBMIT_RETRY_ATTEMPTS" "$max_attempts" || return 1
  soraswap_require_nonnegative_number_setting "SORASWAP_LEDGER_SUBMIT_RETRY_DELAY_SECS" "$retry_delay" || return 1
  current="$(account_permissions_json "$config" "$account_id")" || return 1
  for (( attempt=1; attempt<=max_attempts; ++attempt )); do
    missing="$(jq -cS --argjson expected "$expected" '($expected - .)[]' <<<"$current")" || return 1
    [[ -n "$missing" ]] || return 0
    encoded="$(encode_local_bootstrap_operator_grants "$config" "$account_id" "$missing")" || return 1
    instructions="$(jq -cse --argjson count "$(jq -s length <<<"$missing")" '
      select(length == $count and all(.[]; type == "array" and length == 1
        and (.[0] | type == "string" and length > 0))) | add' <<<"$encoded")" || return 1
    # Native tx stdin commits all missing Grant instructions atomically.
    # Check the full set even if the CLI lost the submission response.
    if grant_output="$(iroha_cli_with_authority_fee "$config" tx stdin <<<"$instructions" 2>&1)"; then
      grant_output=""
    fi
    current="$(account_permissions_json "$config" "$account_id")" || return 1
    if jq -e --argjson expected "$expected" '($expected - .) == []' >/dev/null <<<"$current"; then
      return 0
    fi
    if (( attempt < max_attempts )) && soraswap_ledger_submit_error_retryable "$grant_output"; then
      sleep "$retry_delay"
      continue
    fi
    echo "bootstrap operator permissions for $account_id are missing after batch grant" >&2
    [[ -z "$grant_output" ]] || soraswap_redact_sensitive_text "$grant_output" >&2
    return 1
  done
}

ensure_exact_account_permission_json() {
  local config="$1"
  local account_id="$2"
  local permission_json="$3"
  local permission_name grant_output max_attempts retry_delay attempt

  permission_json="$(canonical_permission_json <<<"$permission_json")" || return 1
  permission_name="$(jq -er '.name' <<<"$permission_json")" || return 1
  if account_has_exact_permission_json "$config" "$account_id" "$permission_json"; then
    return 0
  fi
  if soraswap_production_operator_permission_grant_forbidden "$config" "$account_id"; then
    echo "production operator permission $permission_name must be preprovisioned; refusing to self-grant" >&2
    return 1
  fi

  max_attempts="${SORASWAP_LEDGER_SUBMIT_RETRY_ATTEMPTS:-6}"
  retry_delay="${SORASWAP_LEDGER_SUBMIT_RETRY_DELAY_SECS:-3}"
  soraswap_require_positive_integer_setting "SORASWAP_LEDGER_SUBMIT_RETRY_ATTEMPTS" "$max_attempts" || return 1
  soraswap_require_nonnegative_number_setting "SORASWAP_LEDGER_SUBMIT_RETRY_DELAY_SECS" "$retry_delay" || return 1

  attempt=1
  while (( attempt <= max_attempts )); do
    if grant_output="$(printf '%s' "$permission_json" | iroha_cli_with_authority_fee "$config" account permission grant --id "$account_id" 2>&1)"; then
      if account_has_exact_permission_json "$config" "$account_id" "$permission_json"; then
        return 0
      fi
      echo "$permission_name grant for $account_id did not become query-visible" >&2
      return 1
    fi
    if account_has_exact_permission_json "$config" "$account_id" "$permission_json"; then
      return 0
    fi
    if soraswap_ledger_submit_error_retryable "$grant_output" && (( attempt < max_attempts )); then
      echo "exact permission grant submit failed transiently for $account_id/$permission_name; retrying ($attempt/$max_attempts)" >&2
      sleep "$retry_delay"
      attempt=$(( attempt + 1 ))
      continue
    fi
    echo "failed to grant exact $permission_name to $account_id" >&2
    printf '%s\n' "$(soraswap_redact_sensitive_text "$grant_output")" >&2
    return 1
  done
  return 1
}

revoke_exact_account_permission_json() {
  local config="$1"
  local account_id="$2"
  local permission_json="$3"
  local permission_name permissions_json revoke_output

  permission_json="$(canonical_permission_json <<<"$permission_json")" || return 1
  permission_name="$(jq -er '.name' <<<"$permission_json")" || return 1
  if ! permissions_json="$(account_permissions_json "$config" "$account_id")"; then
    echo "failed to query exact $permission_name on $account_id before revoke" >&2
    return 1
  fi
  if ! jq -e \
    --argjson expected "$permission_json" \
    'any(.[]; .name == $expected.name and .payload == $expected.payload)' \
    >/dev/null <<<"$permissions_json"; then
    return 0
  fi
  if ! revoke_output="$(printf '%s' "$permission_json" | iroha_cli_with_authority_fee "$config" account permission revoke --id "$account_id" 2>&1)"; then
    echo "failed to revoke exact $permission_name from $account_id" >&2
    printf '%s\n' "$(soraswap_redact_sensitive_text "$revoke_output")" >&2
    return 1
  fi
  if ! permissions_json="$(account_permissions_json "$config" "$account_id")"; then
    echo "failed to query exact $permission_name on $account_id after revoke" >&2
    return 1
  fi
  if jq -e \
    --argjson expected "$permission_json" \
    'any(.[]; .name == $expected.name and .payload == $expected.payload)' \
    >/dev/null <<<"$permissions_json"; then
    echo "$permission_name revoke for $account_id did not become query-visible" >&2
    return 1
  fi
  return 0
}

production_operator_permission_readiness_json() {
  local config="$1"
  local authority="$2"
  local permissions_json account_readback_json account_present=false

  account_readback_json="$(exact_account_readback_json "$config" "$authority")" || return 1
  if jq -e '.query_available == true and .matched == true' >/dev/null <<<"$account_readback_json"; then
    account_present=true
  fi

  if ! permissions_json="$(account_permissions_json "$config" "$authority" 2>/dev/null)" \
    || ! jq -e 'type == "array"' >/dev/null 2>&1 <<<"$permissions_json"; then
    jq -cn \
      --arg authority "$authority" \
      --argjson account_present "$account_present" \
      --argjson account_readback "$account_readback_json" '{
      authority: $authority,
      account_present: $account_present,
      account_readback: $account_readback,
      query_available: false,
      ready: false,
      required: [
        {label: "operator account exact readback", name: "Account", payload: {id: $authority}, present: $account_present},
        {label: "CanRegisterTrigger(operator)", name: "CanRegisterTrigger", payload: {authority: $authority}, present: false},
        {label: "CanExecuteTrigger(soraswap_escrow_settle)", name: "CanExecuteTrigger", payload: {trigger: "soraswap_escrow_settle"}, present: false}
      ]
    }'
    return 0
  fi

  jq -c \
    --arg authority "$authority" \
    --argjson account_present "$account_present" \
    --argjson account_readback "$account_readback_json" '
    def register_trigger_permission:
      any(.[]; .name == "CanRegisterTrigger" and (.payload.authority // "") == $authority);
    def execute_trigger_permission($trigger):
      any(.[]; .name == "CanExecuteTrigger" and (.payload.trigger // "") == $trigger);
    (register_trigger_permission) as $register_trigger |
    (execute_trigger_permission("soraswap_escrow_settle")) as $execute_escrow |
    {
      authority: $authority,
      account_present: $account_present,
      account_readback: $account_readback,
      query_available: true,
      ready: ($account_present and $register_trigger and $execute_escrow),
      required: [
        {label: "operator account exact readback", name: "Account", payload: {id: $authority}, present: $account_present},
        {label: "CanRegisterTrigger(operator)", name: "CanRegisterTrigger", payload: {authority: $authority}, present: $register_trigger},
        {label: "CanExecuteTrigger(soraswap_escrow_settle)", name: "CanExecuteTrigger", payload: {trigger: "soraswap_escrow_settle"}, present: $execute_escrow}
      ]
    }
  ' <<<"$permissions_json"
}

require_production_operator_permissions() {
  local config="$1"
  local authority="${2:-${SORASWAP_AUTHORITY:-}}"
  local public_env readiness_json missing

  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  [[ "$public_env" == "production" ]] || return 0
  if [[ -z "$authority" ]]; then
    authority="$(authority_from_config "$config" 2>/dev/null || true)"
  fi
  if [[ -z "$authority" ]]; then
    echo "could not derive the production operator authority for permission verification" >&2
    return 1
  fi

  readiness_json="$(production_operator_permission_readiness_json "$config" "$authority")" || return 1
  if jq -e '.query_available == true and .ready == true' >/dev/null <<<"$readiness_json"; then
    return 0
  fi
  if [[ "$(jq -r '.query_available' <<<"$readiness_json")" != "true" ]]; then
    echo "production operator permissions could not be queried; refusing to self-grant" >&2
    return 1
  fi
  missing="$(jq -r '[.required[] | select(.present != true) | .label] | join(", ")' <<<"$readiness_json")"
  echo "production operator is missing preprovisioned permissions: $missing; refusing to self-grant" >&2
  return 1
}

soraswap_production_operator_permission_grant_forbidden() {
  local config="$1"
  local account_id="$2"
  local public_env operator_authority

  public_env="$(public_env_for_config "$config" 2>/dev/null || true)"
  [[ "$public_env" == "production" ]] || return 1
  operator_authority="${SORASWAP_AUTHORITY:-}"
  if [[ -z "$operator_authority" ]]; then
    operator_authority="$(authority_from_config "$config" 2>/dev/null || true)"
  fi
  [[ -n "$operator_authority" && "$account_id" == "$operator_authority" ]]
}


account_has_can_register_trigger_permission() {
  local config="$1"
  local account_id="$2"
  local permissions_json

  permissions_json="$(account_permissions_json "$config" "$account_id")" || return 1
  jq -e \
    --arg authority "$account_id" \
    '.[] | select(.name == "CanRegisterTrigger" and (.payload.authority // "") == $authority)' \
    >/dev/null <<<"$permissions_json"
}

ensure_can_register_trigger_permission() {
  local config="$1"
  local account_id="$2"
  local permission_json grant_output max_attempts retry_delay attempt

  if account_has_can_register_trigger_permission "$config" "$account_id"; then
    return 0
  fi
  if soraswap_production_operator_permission_grant_forbidden "$config" "$account_id"; then
    echo "production operator CanRegisterTrigger permission must be preprovisioned; refusing to self-grant" >&2
    return 1
  fi

  max_attempts="${SORASWAP_LEDGER_SUBMIT_RETRY_ATTEMPTS:-6}"
  retry_delay="${SORASWAP_LEDGER_SUBMIT_RETRY_DELAY_SECS:-3}"
  soraswap_require_positive_integer_setting "SORASWAP_LEDGER_SUBMIT_RETRY_ATTEMPTS" "$max_attempts" || return 1
  soraswap_require_nonnegative_number_setting "SORASWAP_LEDGER_SUBMIT_RETRY_DELAY_SECS" "$retry_delay" || return 1

  permission_json="$(jq -cn \
    --arg authority "$account_id" \
    '{name: "CanRegisterTrigger", payload: {authority: $authority}}')"
  attempt=1
  while (( attempt <= max_attempts )); do
    if grant_output="$(printf '%s' "$permission_json" | iroha_cli_with_authority_fee "$config" account permission grant --id "$account_id" 2>&1)"; then
      if account_has_can_register_trigger_permission "$config" "$account_id"; then
        return 0
      fi
      echo "CanRegisterTrigger grant for $account_id did not become query-visible" >&2
      return 1
    fi

    if account_has_can_register_trigger_permission "$config" "$account_id"; then
      return 0
    fi

    if soraswap_ledger_submit_error_retryable "$grant_output" && (( attempt < max_attempts )); then
      echo "permission grant submit failed transiently for $account_id/CanRegisterTrigger; retrying ($attempt/$max_attempts)" >&2
      sleep "$retry_delay"
      attempt=$(( attempt + 1 ))
      continue
    fi

    echo "failed to grant CanRegisterTrigger to $account_id" >&2
    printf '%s\n' "$(soraswap_redact_sensitive_text "$grant_output")" >&2
    return 1
  done

  echo "failed to grant CanRegisterTrigger to $account_id after $max_attempts attempts" >&2
  return 1
}

account_has_can_execute_trigger_permission() {
  local config="$1"
  local account_id="$2"
  local trigger_id="$3"
  local permissions_json

  permissions_json="$(account_permissions_json "$config" "$account_id")" || return 1
  jq -e \
    --arg trigger "$trigger_id" \
    '.[] | select(.name == "CanExecuteTrigger" and (.payload.trigger // "") == $trigger)' \
    >/dev/null <<<"$permissions_json"
}

ensure_can_execute_trigger_permission() {
  local config="$1"
  local account_id="$2"
  local trigger_id="$3"
  local permission_json grant_output max_attempts retry_delay attempt

  if account_has_can_execute_trigger_permission "$config" "$account_id" "$trigger_id"; then
    return 0
  fi
  if soraswap_production_operator_permission_grant_forbidden "$config" "$account_id"; then
    echo "production operator CanExecuteTrigger($trigger_id) permission must be preprovisioned; refusing to self-grant" >&2
    return 1
  fi

  max_attempts="${SORASWAP_LEDGER_SUBMIT_RETRY_ATTEMPTS:-6}"
  retry_delay="${SORASWAP_LEDGER_SUBMIT_RETRY_DELAY_SECS:-3}"
  soraswap_require_positive_integer_setting "SORASWAP_LEDGER_SUBMIT_RETRY_ATTEMPTS" "$max_attempts" || return 1
  soraswap_require_nonnegative_number_setting "SORASWAP_LEDGER_SUBMIT_RETRY_DELAY_SECS" "$retry_delay" || return 1

  permission_json="$(jq -cn \
    --arg trigger "$trigger_id" \
    '{name: "CanExecuteTrigger", payload: {trigger: $trigger}}')"
  attempt=1
  while (( attempt <= max_attempts )); do
    if grant_output="$(printf '%s' "$permission_json" | iroha_cli_with_authority_fee "$config" account permission grant --id "$account_id" 2>&1)"; then
      if account_has_can_execute_trigger_permission "$config" "$account_id" "$trigger_id"; then
        return 0
      fi
      echo "CanExecuteTrigger grant for $account_id on $trigger_id did not become query-visible" >&2
      return 1
    fi

    if account_has_can_execute_trigger_permission "$config" "$account_id" "$trigger_id"; then
      return 0
    fi

    if soraswap_ledger_submit_error_retryable "$grant_output" && (( attempt < max_attempts )); then
      echo "permission grant submit failed transiently for $account_id/CanExecuteTrigger($trigger_id); retrying ($attempt/$max_attempts)" >&2
      sleep "$retry_delay"
      attempt=$(( attempt + 1 ))
      continue
    fi

    echo "failed to grant CanExecuteTrigger($trigger_id) to $account_id" >&2
    printf '%s\n' "$(soraswap_redact_sensitive_text "$grant_output")" >&2
    return 1
  done

  echo "failed to grant CanExecuteTrigger($trigger_id) to $account_id after $max_attempts attempts" >&2
  return 1
}

soraswap_set_trigger_enabled() {
  local config="$1"
  local trigger_id="$2"
  local enabled="$3"
  local command

  case "$enabled" in
    1|true|yes|on)
      command="enable"
      ;;
    0|false|no|off)
      command="disable"
      ;;
    *)
      echo "invalid trigger enabled value for $trigger_id: $enabled" >&2
      return 1
      ;;
  esac

  iroha_cli_with_authority_fee "$config" trigger "$command" "$trigger_id"
}

soraswap_enable_trigger() {
  soraswap_set_trigger_enabled "$1" "$2" true
}

soraswap_disable_trigger() {
  soraswap_set_trigger_enabled "$1" "$2" false
}

# Trigger edits and the active list can become visible at different times.
# Wait for the requested IDs only, without resubmitting a state change.
soraswap_wait_for_trigger_activity() {
  local config="$1" expected="$2" active attempt=1
  local attempts="${SORASWAP_TRIGGER_LIST_RETRY_ATTEMPTS:-5}"
  local delay="${SORASWAP_TRIGGER_LIST_RETRY_DELAY_SECS:-1}"
  shift 2
  (( $# )) || return 0
  soraswap_require_positive_integer_setting SORASWAP_TRIGGER_LIST_RETRY_ATTEMPTS "$attempts" || return 1
  soraswap_require_nonnegative_number_setting SORASWAP_TRIGGER_LIST_RETRY_DELAY_SECS "$delay" || return 1
  while (( attempt <= attempts )); do
    if active="$(soraswap_iroha_trigger_list_array_json "$config" 1)" \
      && jq -e --argjson expected "$expected" --args '
        . as $active | all($ARGS.positional[]; . as $id | (($active | index($id)) != null) == $expected)
      ' "$@" <<<"$active" >/dev/null; then
      return 0
    fi
    (( attempt == attempts )) && break
    sleep "$delay"
    attempt=$(( attempt + 1 ))
  done
  echo "could not confirm active=$expected for trigger(s) $*" >&2
  return 1
}

soraswap_expected_trigger_ids_json() {
  local trigger_scope="${1:-${SORASWAP_EXPECTED_TRIGGER_SCOPE:-${SORASWAP_DEPLOY_SCOPE:-${SORASWAP_SMOKE_SCOPE:-full}}}}"

  case "$trigger_scope" in
    foundation)
      jq -cn '[
        "soraswap_epoch_auction_close",
        "soraswap_range_governor_tick",
        "soraswap_escrow_settle"
      ]'
      ;;
    full|"")
      jq -cn '[
        "soraswap_epoch_auction_close",
        "soraswap_twamm_tick",
        "soraswap_range_governor_tick",
        "soraswap_options_factory_lifecycle_tick",
        "soraswap_cover_lifecycle_tick",
        "soraswap_launchpad_lifecycle_tick",
        "soraswap_vault_lifecycle_tick",
        "soraswap_perps_lifecycle_tick",
        "soraswap_escrow_settle"
      ]'
      ;;
    *)
      echo "unsupported expected trigger scope: $trigger_scope" >&2
      return 2
      ;;
  esac
}

soraswap_trigger_detail_summary_json() {
  local config="$1"
  local trigger_id="$2"
  local output output_json summary

  if output="$(iroha_cli_json_or_diagnostic --config "$config" trigger get --id "$trigger_id")" \
    && output_json="$(jq -cse 'if length == 1 then .[0] else error("expected one native JSON value") end' <<<"$output" 2>/dev/null)" \
    && summary="$(jq -ce --arg id "$trigger_id" '
      select(type == "object" and .id == $id) | {
        id: .id,
        repeats: (.repeats // null),
        authority: (.authority // null),
        filter: (.filter // null),
        metadata: (.metadata // {})
      }' <<<"$output_json" 2>/dev/null)"; then
    jq -cn \
      --arg id "$trigger_id" \
      --argjson trigger "$summary" \
      '{id: $id, registered: true, trigger: $trigger}'
    return 0
  fi

  jq -cn \
    --arg id "$trigger_id" \
    --arg error "$(soraswap_redact_sensitive_text "$output")" \
    '{id: $id, registered: false, error: $error}'
}

soraswap_collect_trigger_registration_evidence() {
  local config="$1"
  local expected_json="${2:-}"
  local registered_json active_json details_json missing_json detail trigger_id
  local include_details="${SORASWAP_TRIGGER_EVIDENCE_INCLUDE_DETAILS:-0}"
  local attempt max_attempts retry_delay

  soraswap_require_binary_integer_setting "SORASWAP_TRIGGER_EVIDENCE_INCLUDE_DETAILS" "$include_details" || return 1
  max_attempts="${SORASWAP_TRIGGER_LIST_RETRY_ATTEMPTS:-5}"
  retry_delay="${SORASWAP_TRIGGER_LIST_RETRY_DELAY_SECS:-1}"
  soraswap_require_positive_integer_setting "SORASWAP_TRIGGER_LIST_RETRY_ATTEMPTS" "$max_attempts" || return 1
  soraswap_require_nonnegative_number_setting "SORASWAP_TRIGGER_LIST_RETRY_DELAY_SECS" "$retry_delay" || return 1

  if [[ -z "$expected_json" ]]; then
    expected_json="$(soraswap_expected_trigger_ids_json)"
  fi
  expected_json="$(jq -c 'if type == "array" then . else [] end' <<<"$expected_json" 2>/dev/null || echo '[]')"

  registered_json='[]'
  missing_json="$expected_json"
  attempt=1
  while (( attempt <= max_attempts )); do
    if ! registered_json="$(soraswap_iroha_trigger_list_array_json "$config" 0)"; then
      (( attempt < max_attempts )) || return 1
      sleep "$retry_delay"
      attempt=$(( attempt + 1 ))
      continue
    fi
    missing_json="$(jq -cn \
      --argjson expected "$expected_json" \
      --argjson registered "$registered_json" \
      '$expected - $registered')"
    if jq -e 'length == 0' >/dev/null 2>&1 <<<"$missing_json"; then
      break
    fi
    (( attempt == max_attempts )) && break
    sleep "$retry_delay"
    attempt=$(( attempt + 1 ))
  done

  active_json="$(soraswap_iroha_trigger_list_array_json "$config" 1)" || return 1

  details_json='[]'
  if [[ "$include_details" == "1" ]]; then
    while IFS= read -r trigger_id; do
      [[ -z "$trigger_id" ]] && continue
      detail="$(soraswap_trigger_detail_summary_json "$config" "$trigger_id")"
      details_json="$(jq -cn \
        --argjson details "$details_json" \
        --argjson detail "$detail" \
        '$details + [$detail]')"
    done < <(jq -r '.[]' <<<"$expected_json")
  fi

  jq -cn \
    --argjson registered "$registered_json" \
    --argjson active "$active_json" \
    --argjson expected "$expected_json" \
    --argjson details "$details_json" \
    --argjson missing "$missing_json" \
    '{
      registered_triggers: $registered,
      registered_trigger_ids: $registered,
      active_trigger_ids: $active,
      expected_trigger_ids: $expected,
      expected_trigger_details: $details,
      missing_expected_trigger_ids: $missing
    }'
}

soraswap_assert_expected_triggers_registered() {
  local evidence_json="$1"
  local missing

  if jq -e '.missing_expected_trigger_ids | length == 0' >/dev/null 2>&1 <<<"$evidence_json"; then
    return 0
  fi

  missing="$(jq -r '.missing_expected_trigger_ids | join(", ")' <<<"$evidence_json" 2>/dev/null || true)"
  echo "missing expected registered triggers: ${missing:-unknown}" >&2
  return 1
}

soraswap_prove_epoch_auction_native_close() {
  local config="$1"
  local contract_id="$2"
  local gas_limit="${3:-${SORASWAP_SMOKE_GAS_LIMIT:-50000000}}"
  local initial_view initial_result final_view final_result trigger_detail active_triggers_json
  local epoch_status start_slot end_slot last_close waited close_rounds due_slot committed_slot

  if ! initial_view="$(submit_contract_view "$config" "$contract_id" epoch_state "$gas_limit")"; then
    echo "failed to query epoch auction state before native close proof" >&2
    return 1
  fi
  initial_result="$(soraswap_numeric_tuple_json "$initial_view")" || return 1
  # Use the canonical wire integers for comparisons, including at u64 heights.
  epoch_status="$(jq -er '.result
    | select(length == 11 and (.[0] | test("^[1-9][0-9]*$")))
    | select((.[1] == "1" and .[10] == "0") or .[1] == "2") | .[1]' <<<"$initial_view")" || {
    echo "epoch auction native close requires a configured epoch" >&2
    return 1
  }
  start_slot="$(jq -er '.result[2]' <<<"$initial_view")" || return 1
  end_slot="$(jq -er '.result[3]' <<<"$initial_view")" || return 1
  if ! soraswap_block_height_gte 18446744073709551615 "$end_slot" \
    || ! soraswap_block_height_gte "$start_slot" 0 || soraswap_block_height_gte "$start_slot" "$end_slot"; then
    echo "epoch auction native close requires a valid interval" >&2
    return 1
  fi

  waited=0
  close_rounds=0
  due_slot="$end_slot"
  if [[ "$epoch_status" == 1 ]]; then
    waited=1
  fi
  # The trigger evaluates part of the price grid in each block, and the epoch
  # stays active until the block after the last price. The largest book on the
  # largest grid needs 65 blocks.
  while true; do
    if (( waited == 1 )); then
      soraswap_wait_for_block_height_at_least \
        "$config" \
        "$due_slot" \
        "epoch auction native close" \
        "${SORASWAP_EPOCH_AUCTION_CLOSE_WAIT_ATTEMPTS:-120}" \
        1 || return $?
      close_rounds=$(( close_rounds + 1 ))
    fi
    if ! final_view="$(submit_contract_view "$config" "$contract_id" epoch_state "$gas_limit")"; then
      echo "failed to query epoch auction state after native close proof" >&2
      return 1
    fi
    # Anything but the same open epoch goes to the terminal checks below.
    jq -e --argjson initial "$initial_view" \
      '.result[1] == "1" and .result[0:7] == $initial.result[0:7]' \
      >/dev/null 2>&1 <<<"$final_view" || break
    if (( close_rounds >= 65 )); then
      echo "epoch auction is still open after $close_rounds native close blocks from end slot $end_slot" >&2
      return 1
    fi
    committed_slot="$(soraswap_current_block_height "$config")" || return 1
    soraswap_block_height_gte "$committed_slot" "$due_slot" || committed_slot="$due_slot"
    due_slot="$(soraswap_offset_block_height "$committed_slot" 1)" || return 1
  done

  final_result="$(soraswap_numeric_tuple_json "$final_view")" || return 1
  last_close="$(jq -er --argjson initial "$initial_view" '
    $initial.result as $before | .result
    | select(length == 11 and .[1] == "2" and .[0] == $before[0] and .[2:7] == $before[2:7])
    | select($before[1] == "1" or . == $before) | .[10]' <<<"$final_view")" || {
    echo "epoch auction native trigger did not close the same configured epoch" >&2
    return 1
  }
  if ! soraswap_block_height_gte 18446744073709551615 "$last_close" \
    || ! soraswap_block_height_gte "$last_close" "$end_slot"; then
    echo "invalid epoch auction close slot $last_close for end slot $end_slot" >&2
    return 1
  fi
  trigger_detail="$(soraswap_trigger_detail_summary_json "$config" "soraswap_epoch_auction_close")" || return 1
  if ! jq -e '.registered == true and .id == "soraswap_epoch_auction_close" and .trigger.id == .id' \
    >/dev/null <<<"$trigger_detail"; then
    echo "could not verify the registered epoch auction close trigger" >&2
    return 1
  fi
  active_triggers_json="$(soraswap_iroha_trigger_list_array_json "$config" 1)" || return 1
  if ! jq -e --arg trigger_id "soraswap_epoch_auction_close" 'index($trigger_id) == null' \
    >/dev/null 2>&1 <<<"$active_triggers_json"; then
    echo "epoch auction native trigger remained active after close" >&2
    return 1
  fi

  jq -cn \
    --argjson before "$initial_result" \
    --argjson after "$final_result" \
    --argjson trigger "$trigger_detail" \
    --argjson active_triggers "$active_triggers_json" \
    --argjson end_slot "$end_slot" \
    --argjson waited "$waited" \
    --argjson close_rounds "$close_rounds" \
    '{
      ok: true,
      end_slot: $end_slot,
      waited_for_due_slot: ($waited == 1),
      close_rounds: $close_rounds,
      before_state: $before,
      after_state: $after,
      trigger: $trigger,
      active_trigger_ids_after_close: $active_triggers
    }'
}

soraswap_execute_trigger() {
  local config="$1"
  local trigger_id="$2"
  local args_json="${3:-}"
  local output tx_hash timeout_ms poll_interval_ms

  if [[ -z "$args_json" ]]; then
    args_json="{}"
  fi

  args_json="$(compact_json_or_fail "trigger args" "$args_json")" || return 1
  timeout_ms="${SORASWAP_TRIGGER_EXECUTE_TIMEOUT_MS:-$(( SORASWAP_TX_COMMITTED_WAIT_SECS * 1000 ))}"
  poll_interval_ms="${SORASWAP_TRIGGER_EXECUTE_POLL_INTERVAL_MS:-1000}"
  soraswap_require_nonnegative_integer_setting "SORASWAP_TRIGGER_EXECUTE_TIMEOUT_MS" "$timeout_ms" || return 1
  soraswap_require_positive_integer_setting "SORASWAP_TRIGGER_EXECUTE_POLL_INTERVAL_MS" "$poll_interval_ms" || return 1
  if ! output="$(iroha_cli_with_authority_fee "$config" trigger execute "$trigger_id" \
    --args-json "$args_json" \
    --timeout-ms "$timeout_ms" \
    --poll-interval-ms "$poll_interval_ms")"; then
    printf '%s\n' "$(soraswap_redact_sensitive_text "$output")" >&2
    return 1
  fi
  # The CLI waits for Applied by default. A submit-only receipt or a receipt
  # for a different trigger cannot establish this execution.
  if ! tx_hash="$(jq -ser --arg id "$trigger_id" '
      select(length == 1) | .[0]
      | select(.trigger_id == $id and .finalized == true and .terminal_kind == "Applied")
      | .hash | select(type == "string" and length == 64 and test("^[0-9a-f]{64}$") and . != ("0" * 64))
    ' <<<"$output" 2>/dev/null)"; then
    echo "trigger execute did not return a finalized Applied receipt for $trigger_id with a valid transaction hash" >&2
    return 1
  fi
  printf '%s\n' "$tx_hash"
}

soraswap_collect_trigger_completions() {
  local config="$1"
  local trigger_id="${2:-}"
  local scan_limit_blocks="${3:-1000}"
  local limit="${4:-10}"
  local output exit_code args tmp_output from_height to_height

  soraswap_require_positive_integer_setting "trigger completion scan limit blocks" "$scan_limit_blocks" || return 1
  soraswap_require_positive_integer_setting "trigger completion limit" "$limit" || return 1

  to_height="$(soraswap_current_block_height "$config")" || return 1
  if ! soraswap_block_height_gte "$to_height" 1; then
    jq -cn --argjson limit "$limit" --argjson scan_limit_blocks "$scan_limit_blocks" \
      '{limit: $limit, scan_limit_blocks: $scan_limit_blocks, error: "no committed height for trigger completion history"}'
    return 0
  fi
  from_height="$(soraswap_offset_block_height "$to_height" "-$scan_limit_blocks" 1)" || return 1
  args=(trigger completed list --from-height "$from_height" --to-height "$to_height" --limit "$limit")
  if [[ -n "$trigger_id" ]]; then
    args+=(--id "$trigger_id")
  fi
  tmp_output="$(mktemp "${TMPDIR:-/tmp}/soraswap-trigger-completions.XXXXXX")" || return 1
  if output="$(soraswap_operator_cli_json "$config" "${args[@]}" 2>&1 >"$tmp_output")"; then
    if output="$(jq -cse --argjson limit "$limit" --argjson first "$from_height" --argjson last "$to_height" --arg id "$trigger_id" '
      def uint: type == "number" and . >= 0 and floor == .;
      def row:
        type == "object"
        and keys == ["block_height", "completion_index", "entrypoint_index", "message", "outcome",
                     "output_index", "step_index", "trigger_execution_hash", "trigger_id"]
        and (.block_height | uint and . >= $first and . <= $last)
        and all(.completion_index, .output_index, .step_index; uint)
        and (.entrypoint_index | . == null or uint)
        and (.trigger_id | type == "string" and length > 0 and ($id == "" or . == $id))
        and (.trigger_execution_hash | type == "string" and length > 0)
        and ((.outcome == "Success" and .message == null) or
             (.outcome == "Failure" and (.message | type == "string")));
      if length == 1 and (.[0] | type) == "object"
        and (.[0] | keys) == ["items", "next_cursor"]
        and (.[0].items | type == "array" and length <= $limit and all(.[]; row))
        and (.[0].next_cursor | . == null or (type == "string" and length > 0))
      then .[0] else error("expected one native trigger completion response") end
    ' "$tmp_output" 2>/dev/null)"; then
      printf '%s\n' "$output"
      rm -f "$tmp_output"
      return 0
    fi
    output="$(cat "$tmp_output" 2>/dev/null || true)"
    rm -f "$tmp_output"
    jq -cn \
      --arg trigger_id "$trigger_id" \
      --arg output "$(soraswap_redact_sensitive_text "$output")" \
      --argjson scan_limit_blocks "$scan_limit_blocks" \
      --argjson limit "$limit" \
      '{
        trigger_id: (if $trigger_id == "" then null else $trigger_id end),
        scan_limit_blocks: $scan_limit_blocks,
        limit: $limit,
        count: 0,
        completions: [],
        error: "trigger completion list did not return one native response",
        output: $output
      }'
    return 0
  else
    exit_code=$?
  fi
  output="$(cat "$tmp_output")${output:+$'\n'$output}"
  rm -f "$tmp_output"
  jq -cn \
    --arg trigger_id "$trigger_id" \
    --arg error "$(soraswap_redact_sensitive_text "$output")" \
    --argjson status "$exit_code" \
    --argjson scan_limit_blocks "$scan_limit_blocks" \
    --argjson limit "$limit" \
    '{
      trigger_id: (if $trigger_id == "" then null else $trigger_id end),
      scan_limit_blocks: $scan_limit_blocks,
      limit: $limit,
      count: 0,
      completions: [],
      error: $error,
      exit_status: $status
    }'
}

soraswap_start_trigger_completion_capture() {
  local config="$1"
  local trigger_id="$2"
  local timeout_ms="$3"
  local limit="$4"
  local output_path="$5"
  local error_path="$6"

  soraswap_require_nonnegative_integer_setting "trigger completion timeout_ms" "$timeout_ms" || return 1
  soraswap_require_positive_integer_setting "trigger completion limit" "$limit" || return 1

  iroha_cli_json --config "$config" trigger completed watch \
    --id "$trigger_id" \
    --timeout-ms "$timeout_ms" \
    --limit "$limit" \
    > "$output_path" 2> "$error_path" &
  SORASWAP_TRIGGER_COMPLETION_CAPTURE_PID="$!"
}

soraswap_finish_trigger_completion_capture() {
  local pid="$1"
  local trigger_id="$2"
  local timeout_ms="$3"
  local limit="$4"
  local output_path="$5"
  local error_path="$6"
  local exit_code output error

  if wait "$pid"; then
    exit_code=0
  else
    exit_code=$?
  fi
  output="$(cat "$output_path" 2>/dev/null || true)"
  error="$(cat "$error_path" 2>/dev/null || true)"
  rm -f "$output_path" "$error_path"
  soraswap_require_nonnegative_integer_setting "trigger completion timeout_ms" "$timeout_ms" || return 1
  soraswap_require_positive_integer_setting "trigger completion limit" "$limit" || return 1
  # The native watch prints one Norito-encoded TriggerCompletedEvent per JSON value.
  if (( exit_code == 0 )); then
    if jq -cse --arg id "$trigger_id" --argjson timeout "$timeout_ms" --argjson limit "$limit" '
      select(length <= $limit and all(.[];
        type == "string" and length > 0 and test("^([A-Za-z0-9+/]{4})*([A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$")))
      | {trigger_id: $id, timeout_ms: $timeout, limit: $limit, count: length, events: .}
    ' <<<"$output"; then
      return 0
    fi
    exit_code=1
    error="invalid native trigger completion event stream"
  fi
  jq -cn \
    --arg trigger_id "$trigger_id" \
    --arg error "$(soraswap_redact_sensitive_text "$error")" \
    --arg output "$(soraswap_redact_sensitive_text "$output")" \
    --argjson status "$exit_code" \
    --argjson timeout_ms "$timeout_ms" \
    --argjson limit "$limit" \
    '{
      trigger_id: $trigger_id,
      timeout_ms: $timeout_ms,
      limit: $limit,
      count: 0,
      events: [],
      completions: [],
      error: $error,
      raw_output: $output,
      exit_status: $status
    }'
}

soraswap_trigger_completion_capture_warmup_seconds() {
  local value="${SORASWAP_TRIGGER_COMPLETION_CAPTURE_WARMUP_SECONDS:-1}"
  soraswap_require_nonnegative_number_setting "SORASWAP_TRIGGER_COMPLETION_CAPTURE_WARMUP_SECONDS" "$value" || return 1
  printf '%s\n' "$value"
}

ensure_contract_alias_namespace() {
  local config="$1" contract_alias="$2"
  local alias_name alias_namespace alias_domain exact_alias_permission namespace_permission namespace_readback

  # Repository deployment aliases use one named domain in universal. Reject a
  # malformed namespace before an SNS purchase or permission mutation.
  if ! [[ "$contract_alias" =~ '^[a-z][a-z0-9_-]*::[a-z][a-z0-9-]*\.universal$' ]]; then
    echo "contract namespace bootstrap requires a canonical domain alias in universal: $contract_alias" >&2
    return 1
  fi
  alias_name="${contract_alias%%::*}"
  alias_namespace="${contract_alias#*::}"
  alias_domain="${alias_namespace%.universal}"
  exact_alias_permission="$(jq -cn --arg label "$alias_name" --arg domain "$alias_domain" \
    '{name:"CanManageAccountAlias",payload:{scope:{scope:"alias",value:{canonical_name:{label:$label,domain:$domain,dataspace:"universal"},dataspace_id:0}}}}')" || return 1
  account_has_exact_permission_json "$config" "$SORASWAP_AUTHORITY" "$exact_alias_permission" && return 0
  namespace_permission="$(jq -cn --arg domain "$alias_namespace" \
    '{name:"CanManageAccountAlias",payload:{scope:{scope:"domain",value:$domain}}}')" || return 1
  account_has_exact_permission_json "$config" "$SORASWAP_AUTHORITY" "$namespace_permission" && return 0
  if soraswap_production_operator_permission_grant_forbidden "$config" "$SORASWAP_AUTHORITY"; then
    echo "production contract namespace $alias_namespace requires a preprovisioned CanManageAccountAlias grant" >&2
    return 1
  fi

  # Exact alias ownership does not exist before the first binding. Its verified
  # owned parent domain is the narrowest native scope that can be granted here.
  ensure_domain_sns_lease "$config" "$alias_domain" || return 1
  namespace_readback="$(iroha_cli_json --config "$config" ledger domain get --id "$alias_namespace")" || return 1
  if ! jq -e --arg domain "$alias_namespace" --arg authority "$SORASWAP_AUTHORITY" \
    '.id == $domain and .owned_by == $authority' <<<"$namespace_readback" >/dev/null; then
    echo "contract namespace $alias_namespace is not owned by the configured authority; obtain its scoped alias grant before deployment" >&2
    return 1
  fi
  ensure_exact_account_permission_json "$config" "$SORASWAP_AUTHORITY" "$namespace_permission"
}

launchpad_token_issuance_domain() {
  local factory_contract="$1" digest
  [[ -n "$factory_contract" ]] || return 1
  digest="$(printf '%s' "soraswap:launchpad-token-home:v1:${factory_contract}" | json_sha256)" || return 1
  [[ "$digest" =~ '^[0-9a-f]{64}$' ]] || return 1
  printf 'launchpad-%s.universal\n' "${digest[1,24]}"
}

ensure_launchpad_token_issuance_domain() {
  local config="$1" factory_contract="$2"
  local domain factory_subject current
  domain="$(launchpad_token_issuance_domain "$factory_contract")" || return 1
  factory_subject="$(contract_subject_account_for_literal "$config" "$factory_contract")" || return 1
  if ! current="$(iroha_cli_json --config "$config" ledger domain get --id "$domain" 2>/dev/null)"; then
    ensure_domain_sns_lease "$config" "${domain%.universal}" || return 1
    current="$(iroha_cli_json --config "$config" ledger domain get --id "$domain")" || return 1
  fi
  if jq -e --arg domain "$domain" --arg subject "$factory_subject" \
    '.id == $domain and .owned_by == $subject' <<<"$current" >/dev/null; then
    printf '%s\n' "$domain"
    return 0
  fi
  if ! jq -e --arg domain "$domain" --arg authority "$SORASWAP_AUTHORITY" \
    '.id == $domain and .owned_by == $authority' <<<"$current" >/dev/null; then
    echo "token issuance domain $domain must belong to the authority or exact current factory subject" >&2
    return 1
  fi
  iroha_cli_with_authority_fee "$config" ledger domain transfer --id "$domain" \
    --from "$SORASWAP_AUTHORITY" --to "$factory_subject" >/dev/null || return 1
  current="$(iroha_cli_json --config "$config" ledger domain get --id "$domain")" || return 1
  if ! jq -e --arg domain "$domain" --arg subject "$factory_subject" \
    '.id == $domain and .owned_by == $subject' <<<"$current" >/dev/null; then
    echo "token issuance domain ownership did not match the exact current factory subject" >&2
    return 1
  fi
  printf '%s\n' "$domain"
}

smoke_launchpad_token_creation() {
  local config="$1" factory_contract="$2" payment_asset="$3" run_id="$4"
  local domain subject sale asset current_slot payload tx response state definition factory_balance surplus_balance
  local claim_start claim_end
  domain="$(ensure_launchpad_token_issuance_domain "$config" "$factory_contract")" || return 1
  subject="$(contract_subject_account_for_literal "$config" "$factory_contract")" || return 1
  sale="token_smoke_${run_id}"
  ensure_soraswap_contract_deploy_bin || return 1
  asset="$("$SORASWAP_ACTIVE_CONTRACT_DEPLOY_BIN" asset-id --config "$config" \
    --domain "$domain" --name "$sale" | jq -er 'select(type == "string" and length > 0)')" || return 1
  current_slot="$(soraswap_current_block_height "$config")" || return 1
  soraswap_block_height_gte "$current_slot" 1 || return 1
  claim_start="$(soraswap_offset_block_height "$current_slot" 1000)" || return 1
  claim_end="$(soraswap_offset_block_height "$current_slot" 2000)" || return 1
  payload="$(jq -cn --arg sale "$sale" --arg domain "$domain" --arg asset "$asset" \
    --arg payment "$payment_asset" --arg treasury "$SORASWAP_AUTHORITY" \
    --arg start "$claim_start" --arg end "$claim_end" \
    '{sale:$sale,owning_domain:$domain,sale_asset:$asset,payment_asset:$payment,treasury:$treasury,
      initial_supply:"150",claim_inventory:"100",seed_inventory:"25",unit_price:"1",
      soft_cap:"1",hard_cap:"100",claim_start_slot:$start,claim_end_slot:$end}')" || return 1
  tx="$(call_contract_and_wait "$config" "$factory_contract" create_token_sale "$payload")" || return 1
  response="$(submit_contract_view "$config" "$factory_contract" sale_token_state "$SORASWAP_SMOKE_GAS_LIMIT" \
    "$(jq -cn --arg sale "$sale" '{sale:$sale}')")" || return 1
  state="$(contract_view_result_json "$response")" || return 1
  definition="$(iroha_cli_json --config "$config" ledger asset definition get --id "$asset")" || return 1
  factory_balance="$(asset_value_for_account_id "$config" "$asset" "$subject")" || return 1
  surplus_balance="$(asset_value_for_account_id "$config" "$asset" "$SORASWAP_AUTHORITY")" || return 1
  if ! jq -en --argjson state "$state" --argjson definition "$definition" \
    --arg domain "$domain" --arg asset "$asset" --arg subject "$subject" \
    --arg held "$factory_balance" --arg surplus "$surplus_balance" \
    '($state | map(tostring)) == ["1","150","100","25"]
      and $definition.id == $asset and $definition.owning_domain == $domain
      and $definition.owned_by == $subject and $definition.balance_scope_policy == "Global"
      and ($definition.total_quantity | tostring) == "150"
      and $held == "125" and $surplus == "25"' >/dev/null; then
    echo "token creation smoke did not preserve its immutable home, supply, or reserved inventory" >&2
    return 1
  fi
  jq -cn --arg tx "$tx" --arg sale "$sale" --argjson state "$state" --argjson definition "$definition" \
    --arg factory_balance "$factory_balance" --arg surplus_balance "$surplus_balance" \
    '{transaction_hash:$tx,sale:$sale,state:$state,definition:$definition,
      factory_balance:$factory_balance,surplus_balance:$surplus_balance}'
}

ensure_domain_sns_lease() {
  local config="$1"
  local domain_label="$2"
  local selector_literal run_dir policy_file intent_file plan_file output namespace_readback

  if ! [[ "$domain_label" =~ '^[a-z][a-z0-9-]*$' ]]; then
    echo "domain acquisition requires a canonical SNS domain label: $domain_label" >&2
    return 1
  fi
  selector_literal="${domain_label}.universal"
  ensure_soraswap_contract_deploy_bin || return 1
  mkdir -p "$SORASWAP_ROOT/tmp/alias-setup" || return 1
  run_dir="$(mktemp -d "$SORASWAP_ROOT/tmp/alias-setup/${domain_label}.XXXXXX")" || return 1
  policy_file="$run_dir/policy.json"
  intent_file="$run_dir/intent.json"
  plan_file="$run_dir/plan.json"

  # Iroha's fixed domain suffix is 0x1002. Its native price calculation creates
  # the exact one-year rent cap and the client-configured transaction deadline.
  iroha_cli_json --config "$config" app sns policy --suffix-id 4098 > "$policy_file" || return 1
  "$SORASWAP_ACTIVE_CONTRACT_DEPLOY_BIN" domain-intent --config "$config" \
    --domain "$selector_literal" --policy "$policy_file" > "$intent_file" || return 1
  iroha_cli_json --config "$config" app alias setup plan \
    --intent-file "$intent_file" --plan-file "$plan_file" > "$run_dir/review.json" || return 1
  if ! jq -e '.body.instructions | type == "array"' "$plan_file" >/dev/null; then
    echo "native alias planner did not return its verified instruction vector: $plan_file" >&2
    return 1
  fi
  if jq -e '.body.instructions | length > 0' "$plan_file" >/dev/null; then
    if ! output="$(iroha_cli_with_authority_fee "$config" app alias setup apply --plan-file "$plan_file" 2>&1)"; then
      printf '%s\n' "$(soraswap_redact_sensitive_text "$output")" > "$run_dir/apply.txt"
      echo "native alias setup failed for $selector_literal; retained plan: $(soraswap_display_path "$plan_file")" >&2
      printf '%s\n' "$(soraswap_redact_sensitive_text "$output")" >&2
      return 1
    fi
    printf '%s\n' "$(soraswap_redact_sensitive_text "$output")" > "$run_dir/apply.txt"
  fi
  namespace_readback="$(iroha_cli_json --config "$config" ledger domain get --id "$selector_literal")" || return 1
  printf '%s\n' "$namespace_readback" > "$run_dir/domain.json"
  if ! jq -e --arg domain "$selector_literal" --arg authority "$SORASWAP_AUTHORITY" \
    '.id == $domain and .owned_by == $authority' <<<"$namespace_readback" >/dev/null; then
    echo "native alias setup did not produce the exact owned domain $selector_literal" >&2
    return 1
  fi
}
