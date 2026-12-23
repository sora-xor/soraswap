#!/bin/zsh
set -euo pipefail

source "$(cd "$(dirname "$0")" && pwd)/common.sh"

export SORASWAP_BLOCK_WAIT_ATTEMPTS="${SORASWAP_SMOKE_BLOCK_WAIT_ATTEMPTS:-900}"
export SORASWAP_BLOCK_WAIT_TICK="${SORASWAP_SMOKE_BLOCK_WAIT_TICK:-1}"
smoke_scope="${SORASWAP_SMOKE_SCOPE:-${SORASWAP_BOOTSTRAP_SCOPE:-${SORASWAP_DEPLOY_SCOPE:-full}}}"
case "$smoke_scope" in
  foundation|full)
    ;;
  *)
    echo "SORASWAP_SMOKE_SCOPE must be foundation or full; got '$smoke_scope'" >&2
    exit 1
    ;;
esac
if [[ "${SORASWAP_DEPLOY_SCOPE:-full}" == "foundation" && "$smoke_scope" != "foundation" ]]; then
  echo "full local smoke requires SORASWAP_DEPLOY_SCOPE=full" >&2
  exit 1
fi
local_smoke_pause_periodic_triggers="${SORASWAP_LOCAL_SMOKE_PAUSE_PERIODIC_TRIGGERS:-1}"
soraswap_require_binary_integer_setting "SORASWAP_LOCAL_SMOKE_PAUSE_PERIODIC_TRIGGERS" "$local_smoke_pause_periodic_triggers" || exit 1
soraswap_require_positive_integer_setting "SORASWAP_SMOKE_GAS_LIMIT" "$SORASWAP_SMOKE_GAS_LIMIT" || exit 1

if [[ "$smoke_scope" != "foundation" && "$local_smoke_pause_periodic_triggers" != "1" ]]; then
  echo "local smoke perps expectations need SORASWAP_LOCAL_SMOKE_PAUSE_PERIODIC_TRIGGERS=1" >&2
  exit 1
fi

soraswap_prepare_n3x_smoke
config="$(client_config_or_default local)"
ensure_client "$config"
ensure_authority "$config"

n3x_hub_contract="$(deployed_contract_id_for_env local n3x.n3x_hub)"
dlmm_pool_contract="$(deployed_contract_id_for_env local dlmm.dlmm_pool)"
dlmm_router_contract="$(deployed_contract_id_for_env local dlmm.dlmm_router)"
batch_epoch_auction_contract="$(deployed_contract_id_for_env local batch_amm.epoch_auction)"
launchpad_liquidity_executor_contract="$(deployed_contract_id_for_env local launchpad.liquidity_executor)"
escrow_conditional_escrow_contract="$(deployed_contract_id_for_env local escrow.conditional_escrow)"

local_smoke_triggers_to_restore=()
cleanup_local_smoke() {
  if (( ${#local_smoke_triggers_to_restore[@]} )); then
    restore_local_smoke_periodic_triggers || echo "local smoke could not restore all paused triggers" >&2
  fi
  soraswap_cleanup_oracle_client_config || true
}
# With zsh ERR_EXIT, a failing function can terminate the shell without
# running EXIT. A command substitution must leave cleanup to the parent.
trap cleanup_local_smoke EXIT
trap 'if [[ -o errexit && $ZSH_SUBSHELL == 0 ]]; then trap - EXIT ZERR; cleanup_local_smoke; fi' ZERR
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'exit 129' HUP

if [[ "$smoke_scope" != "foundation" ]]; then
  soraswap_ensure_oracle_account_ready "$config"
  launchpad_sale_factory_contract="$(deployed_contract_id_for_env local launchpad.sale_factory)"
  referral_registry_contract="$(deployed_contract_id_for_env local referral.registry)"
  farms_farm_contract="$(deployed_contract_id_for_env local farms.farm)"
  perps_engine_contract="$(deployed_contract_id_for_env local perps.perps_engine)"
  options_factory_contract="$(deployed_contract_id_for_env local options.factory)"
  cover_policy_manager_contract="$(deployed_contract_id_for_env local cover.policy_manager)"
  automation_job_queue_contract="$(deployed_contract_id_for_env local automation.job_queue)"
  intents_settlement_router_contract="$(deployed_contract_id_for_env local intents.settlement_router)"
  vaults_manager_contract="$(deployed_contract_id_for_env local vaults.manager)"
  operators_registry_contract="$(deployed_contract_id_for_env local operators.registry)"
  margin_portfolio_margin_contract="$(deployed_contract_id_for_env local margin.portfolio_margin)"
  rwa_market_contract="$(deployed_contract_id_for_env local rwa.market)"
  dlmm_hooks_manager_contract="$(deployed_contract_id_for_env local dlmm_hooks.hook_manager)"
  perps_engine_contract_subject="$(contract_subject_account_for_literal "$config" "$perps_engine_contract")"
  options_factory_contract_subject="$(contract_subject_account_for_literal "$config" "$options_factory_contract")"
  cover_policy_manager_contract_subject="$(contract_subject_account_for_literal "$config" "$cover_policy_manager_contract")"
  vaults_manager_contract_subject="$(contract_subject_account_for_literal "$config" "$vaults_manager_contract")"
  operators_registry_contract_subject="$(contract_subject_account_for_literal "$config" "$operators_registry_contract")"
  margin_portfolio_margin_contract_subject="$(contract_subject_account_for_literal "$config" "$margin_portfolio_margin_contract")"
fi

ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$n3x_hub_contract" AssetOps
ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$dlmm_pool_contract" Admin
ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$dlmm_pool_contract" AssetOps
ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$dlmm_router_contract" Admin
ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$dlmm_router_contract" AssetOps
ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$batch_epoch_auction_contract" Admin
ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$batch_epoch_auction_contract" AssetOps
ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$batch_epoch_auction_contract" Entry
ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$escrow_conditional_escrow_contract" AssetOps
if [[ "$smoke_scope" != "foundation" ]]; then
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$launchpad_liquidity_executor_contract" Admin
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$launchpad_liquidity_executor_contract" AssetOps
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$launchpad_sale_factory_contract" Admin
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$launchpad_sale_factory_contract" AssetOps
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$launchpad_sale_factory_contract" Entry
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$referral_registry_contract" AssetOps
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$referral_registry_contract" Entry
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$farms_farm_contract" AssetOps
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$farms_farm_contract" Entry
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$perps_engine_contract" Admin
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$perps_engine_contract" AssetOps
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$options_factory_contract" Admin
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$options_factory_contract" AssetOps
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$options_factory_contract" Entry
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$cover_policy_manager_contract" Admin
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$cover_policy_manager_contract" AssetOps
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$cover_policy_manager_contract" Entry
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$automation_job_queue_contract" Entry
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$intents_settlement_router_contract" AssetOps
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$vaults_manager_contract" Admin
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$vaults_manager_contract" AssetOps
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$vaults_manager_contract" Entry
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$operators_registry_contract" Admin
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$operators_registry_contract" AssetOps
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$operators_registry_contract" Entry
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$margin_portfolio_margin_contract" Admin
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$margin_portfolio_margin_contract" AssetOps
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$margin_portfolio_margin_contract" Entry
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$rwa_market_contract" Admin
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$rwa_market_contract" AssetOps
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$dlmm_hooks_manager_contract" Admin
  ensure_contract_permission "$config" "$SORASWAP_AUTHORITY" "$dlmm_hooks_manager_contract" AssetOps
fi

base_asset_definition_json="$(iroha_cli_json --config "$config" ledger asset definition get --alias "$SORASWAP_BASE_ASSET_ALIAS")"
jq -e --arg id "$SORASWAP_XOR_ASSET_DEFINITION_ID" '.id == $id and ((.name // "") | ascii_downcase) == "xor"' \
  >/dev/null <<<"$base_asset_definition_json"

xor_id="$(asset_definition_id_for_alias "$config" "$SORASWAP_BASE_ASSET_ALIAS")"
usdt_id="$(asset_definition_id_for_alias "$config" usdt#soraswap.universal)"
usdc_id="$(asset_definition_id_for_alias "$config" usdc#soraswap.universal)"
kusd_id="$(asset_definition_id_for_alias "$config" kusd#soraswap.universal)"
n3x_id="$(asset_definition_id_for_alias "$config" n3x#soraswap.universal)"
if [[ "$smoke_scope" == full ]]; then
  vault_account="$(treasury_account_for_mode local)"
  vn3x_id="$(asset_definition_id_for_alias "$config" vn3x#soraswap.universal)"
  launchpad_sale_asset_id="${SORASWAP_LAUNCHPAD_SALE_ASSET_ID:-$usdt_id}"
fi
# Exact source buckets authorize contract ledger effects independently of call roles.
ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$n3x_hub_contract")" "$SORASWAP_AUTHORITY" "$usdt_id"
ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$n3x_hub_contract")" "$SORASWAP_AUTHORITY" "$usdc_id"
ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$n3x_hub_contract")" "$SORASWAP_AUTHORITY" "$kusd_id"
ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$dlmm_pool_contract")" "$SORASWAP_AUTHORITY" "$xor_id"
ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$dlmm_pool_contract")" "$SORASWAP_AUTHORITY" "$usdt_id"
ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$dlmm_router_contract")" "$SORASWAP_AUTHORITY" "$xor_id"
ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$dlmm_router_contract")" "$SORASWAP_AUTHORITY" "$usdt_id"
ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$batch_epoch_auction_contract")" "$SORASWAP_AUTHORITY" "$xor_id"
ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$batch_epoch_auction_contract")" "$SORASWAP_AUTHORITY" "$n3x_id"
ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$escrow_conditional_escrow_contract")" "$SORASWAP_AUTHORITY" "$usdt_id"
if [[ "$smoke_scope" != "foundation" ]]; then
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$launchpad_sale_factory_contract")" "$SORASWAP_AUTHORITY" "$xor_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$launchpad_sale_factory_contract")" "$SORASWAP_AUTHORITY" "$launchpad_sale_asset_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$farms_farm_contract")" "$SORASWAP_AUTHORITY" "$n3x_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$farms_farm_contract")" "$SORASWAP_AUTHORITY" "$xor_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$referral_registry_contract")" "$SORASWAP_AUTHORITY" "$xor_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$perps_engine_contract")" "$SORASWAP_AUTHORITY" "$usdt_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$options_factory_contract")" "$SORASWAP_AUTHORITY" "$usdt_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$cover_policy_manager_contract")" "$SORASWAP_AUTHORITY" "$usdt_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$intents_settlement_router_contract")" "$SORASWAP_AUTHORITY" "$xor_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$intents_settlement_router_contract")" "$SORASWAP_AUTHORITY" "$usdt_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$vaults_manager_contract")" "$SORASWAP_AUTHORITY" "$n3x_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$operators_registry_contract")" "$SORASWAP_AUTHORITY" "$xor_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$margin_portfolio_margin_contract")" "$SORASWAP_AUTHORITY" "$usdt_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$rwa_market_contract")" "$SORASWAP_AUTHORITY" "$usdt_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$rwa_market_contract")" "$SORASWAP_AUTHORITY" "$n3x_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$dlmm_hooks_manager_contract")" "$SORASWAP_AUTHORITY" "$xor_id"
  ensure_contract_transfer_permission "$config" "$(contract_subject_account_for_literal "$config" "$dlmm_hooks_manager_contract")" "$SORASWAP_AUTHORITY" "$usdt_id"
fi
n3x_subject="$(contract_subject_account_for_literal "$config" "$n3x_hub_contract")"
ensure_exact_account_permission_json "$config" "$n3x_subject" "$(jq -cn --arg asset "$n3x_id" --arg account "$SORASWAP_AUTHORITY" '{name:"CanMintAssetToAccount",payload:{asset_definition:$asset,account:$account}}')"
ensure_exact_account_permission_json "$config" "$n3x_subject" "$(contract_transfer_permission_json "$config" "$SORASWAP_AUTHORITY" "$n3x_id" | jq -c '.name = "CanBurnAsset"')"
if [[ "$smoke_scope" != "foundation" ]]; then
  vault_subject="$(contract_subject_account_for_literal "$config" "$vaults_manager_contract")"
  # The launch vault mints and burns its share token vn3x, never n3x.
  ensure_exact_account_permission_json "$config" "$vault_subject" "$(jq -cn --arg asset "$vn3x_id" --arg account "$SORASWAP_AUTHORITY" '{name:"CanMintAssetToAccount",payload:{asset_definition:$asset,account:$account}}')"
  ensure_exact_account_permission_json "$config" "$vault_subject" "$(contract_transfer_permission_json "$config" "$SORASWAP_AUTHORITY" "$vn3x_id" | jq -c '.name = "CanBurnAsset"')"
fi

smoke_run_id="${SORASWAP_SMOKE_RUN_ID:-$(date +%s)_$$}"
sale_name="${SORASWAP_SALE_NAME:-genesis_sale_${smoke_run_id}}"
launchpad_payment_amount="${SORASWAP_LAUNCHPAD_SMOKE_PAYMENT_AMOUNT:-10}"
launchpad_allocation_id="${SORASWAP_LAUNCHPAD_SMOKE_ALLOCATION_ID:-smoke_launchpad_allocation_${smoke_run_id}}"
launchpad_claim_inventory_amount="${SORASWAP_LAUNCHPAD_CLAIM_INVENTORY_AMOUNT:-$launchpad_payment_amount}"
launchpad_claim_slot="${SORASWAP_LAUNCHPAD_CLAIM_SLOT:-}"
launchpad_claim_delay_slots="${SORASWAP_LAUNCHPAD_CLAIM_DELAY_SLOTS:-12}"
launchpad_seed_payment_amount="${SORASWAP_LAUNCHPAD_SEED_PAYMENT_AMOUNT:-4}"
launchpad_seed_sale_amount="${SORASWAP_LAUNCHPAD_SEED_SALE_AMOUNT:-6}"
refund_sale_name="${SORASWAP_REFUND_SALE_NAME:-refund_sale_${smoke_run_id}}"
refund_allocation_id="${SORASWAP_REFUND_ALLOCATION_ID:-smoke_refund_allocation_${smoke_run_id}}"
refund_payment_amount="${SORASWAP_REFUND_PAYMENT_AMOUNT:-10}"
refund_soft_cap="${SORASWAP_REFUND_SOFT_CAP:-20}"
refund_sale_claim_delay_slots="${SORASWAP_REFUND_SALE_CLAIM_DELAY_SLOTS:-120}"
series_name="${SORASWAP_SERIES_NAME:-genesis_series}"
policy_name="${SORASWAP_POLICY_NAME:-genesis_policy}"
referral_member="${SORASWAP_REFERRAL_SMOKE_MEMBER:-smoke_referrer_${smoke_run_id}}"
referral_parent_member="${SORASWAP_REFERRAL_SMOKE_PARENT_MEMBER:-smoke_referral_parent_${smoke_run_id}}"
referral_claim_threshold="${SORASWAP_REFERRAL_SMOKE_CLAIM_THRESHOLD:-3}"
referral_accrual_amount="${SORASWAP_REFERRAL_SMOKE_ACCRUAL:-10}"
referral_direct_share_bps="${SORASWAP_REFERRAL_SMOKE_DIRECT_SHARE_BPS:-7000}"
referral_parent_share_bps="${SORASWAP_REFERRAL_SMOKE_PARENT_SHARE_BPS:-3000}"
farm_position="${SORASWAP_FARM_SMOKE_POSITION:-smoke_farm_position_${smoke_run_id}}"
farm_reward_fund_amount="${SORASWAP_FARM_SMOKE_REWARD_FUND:-100}"
farm_stake_amount="${SORASWAP_FARM_SMOKE_STAKE_AMOUNT:-3}"
farm_unstake_amount="${SORASWAP_FARM_SMOKE_UNSTAKE_AMOUNT:-1}"
farm_claim_slot="${SORASWAP_FARM_SMOKE_CLAIM_SLOT:-4}"
farm_unstake_slot="${SORASWAP_FARM_SMOKE_UNSTAKE_SLOT:-6}"
perps_position="${SORASWAP_PERPS_SMOKE_POSITION:-smoke_perps_position}"
perps_size="${SORASWAP_PERPS_SMOKE_SIZE:-1000}"
perps_initial_collateral="${SORASWAP_PERPS_SMOKE_COLLATERAL:-250}"
perps_add_collateral="${SORASWAP_PERPS_SMOKE_ADD_COLLATERAL:-50}"
perps_remove_collateral="${SORASWAP_PERPS_SMOKE_REMOVE_COLLATERAL:-40}"
perps_requested_leverage_bps="${SORASWAP_PERPS_SMOKE_REQUESTED_LEVERAGE_BPS:-40000}"
perps_liquidation_requested_leverage_bps="${SORASWAP_PERPS_SMOKE_LIQUIDATION_REQUESTED_LEVERAGE_BPS:-50000}"
perps_funding_bps="${SORASWAP_PERPS_SMOKE_FUNDING_BPS:-100}"
perps_max_leverage_bps="${SORASWAP_PERPS_SMOKE_MAX_LEVERAGE_BPS:-50000}"
perps_maintenance_margin_bps="${SORASWAP_PERPS_SMOKE_MAINTENANCE_MARGIN_BPS:-500}"
perps_liquidation_fee_bps="${SORASWAP_PERPS_SMOKE_LIQUIDATION_FEE_BPS:-500}"
perps_entry_price_bps="${SORASWAP_PERPS_SMOKE_ENTRY_PRICE_BPS:-10000}"
perps_funding_mark_price_bps="${SORASWAP_PERPS_SMOKE_FUNDING_MARK_PRICE_BPS:-11000}"
perps_funding_index_price_bps="${SORASWAP_PERPS_SMOKE_FUNDING_INDEX_PRICE_BPS:-10000}"
perps_exit_mark_price_bps="${SORASWAP_PERPS_SMOKE_EXIT_MARK_PRICE_BPS:-10200}"
perps_liquidation_collateral="${SORASWAP_PERPS_SMOKE_LIQUIDATION_COLLATERAL:-200}"
# Maintenance is a fraction of the notional at the mark: at 8420 the 200 margin
# long of 1000 has equity 42 below the 43 required, so the pass queues it.
perps_liquidation_stress_mark_price_bps="${SORASWAP_PERPS_SMOKE_LIQUIDATION_STRESS_MARK_PRICE_BPS:-8420}"
perps_liquidation_healthy_mark_price_bps="${SORASWAP_PERPS_SMOKE_LIQUIDATION_HEALTHY_MARK_PRICE_BPS:-10050}"
perps_liquidation_scan_limit="${SORASWAP_PERPS_SMOKE_LIQUIDATION_SCAN_LIMIT:-4}"
options_shout_notional="${SORASWAP_OPTIONS_SHOUT_SMOKE_NOTIONAL:-200}"
options_shout_record_mark_bps="${SORASWAP_OPTIONS_SHOUT_SMOKE_RECORD_MARK_BPS:-10800}"
options_shout_exercise_mark_bps="${SORASWAP_OPTIONS_SHOUT_SMOKE_EXERCISE_MARK_BPS:-10600}"
options_outperformance_notional="${SORASWAP_OPTIONS_OUTPERFORMANCE_SMOKE_NOTIONAL:-50}"
options_outperformance_final_mark_bps="${SORASWAP_OPTIONS_OUTPERFORMANCE_FINAL_MARK_BPS:-1200}"
options_outperformance_final_quote_mark_bps="${SORASWAP_OPTIONS_OUTPERFORMANCE_FINAL_QUOTE_MARK_BPS:-200}"
cover_notional="${SORASWAP_COVER_SMOKE_NOTIONAL:-10}"
cover_payout_amount="${SORASWAP_COVER_SMOKE_PAYOUT_AMOUNT:-7}"
cover_premium_paid="${SORASWAP_COVER_SMOKE_PREMIUM_PAID:-10}"
cover_lower_bound="${SORASWAP_COVER_SMOKE_LOWER_BOUND:-90}"
cover_upper_bound="${SORASWAP_COVER_SMOKE_UPPER_BOUND:-110}"
cover_trigger_price="${SORASWAP_COVER_SMOKE_TRIGGER_PRICE:-120}"
cover_breach_duration_slots="${SORASWAP_COVER_SMOKE_BREACH_DURATION_SLOTS:-10}"
cover_term_slots="${SORASWAP_COVER_SMOKE_TERM_SLOTS:-100}"
cover_arm_price="${SORASWAP_COVER_SMOKE_ARM_PRICE:-100}"
cover_claimable_observation_max_attempts="${SORASWAP_COVER_CLAIMABLE_OBSERVATION_MAX_ATTEMPTS:-8}"
perps_open_interest_cap="${SORASWAP_PERPS_MARKET_OPEN_INTEREST_CAP:-80000}"
perps_funding_interval_slots="${SORASWAP_PERPS_MARKET_FUNDING_INTERVAL_SLOTS:-4}"
perps_oracle_stale_slots="${SORASWAP_PERPS_MARKET_ORACLE_STALE_SLOTS:-120}"
perps_backlog_limit="${SORASWAP_PERPS_MARKET_BACKLOG_LIMIT:-6}"
perps_utilisation_clamp_bps="${SORASWAP_PERPS_MARKET_UTILISATION_CLAMP_BPS:-9000}"
perps_liquidation_stress_limit="${SORASWAP_PERPS_MARKET_LIQUIDATION_STRESS_LIMIT:-4}"
options_shout_tenor_slots="${SORASWAP_OPTIONS_SHOUT_TENOR_SLOTS:-40}"
options_outperformance_tenor_slots="${SORASWAP_OPTIONS_OUTPERFORMANCE_TENOR_SLOTS:-40}"
options_shout_strike_bps="${SORASWAP_OPTIONS_SHOUT_STRIKE_BPS:-10200}"
options_outperformance_strike_bps="${SORASWAP_OPTIONS_OUTPERFORMANCE_STRIKE_BPS:-10000}"
options_collateral_multiplier_bps="${SORASWAP_OPTIONS_COLLATERAL_MULTIPLIER_BPS:-10000}"
options_shout_base_premium_bps="${SORASWAP_OPTIONS_SHOUT_BASE_PREMIUM_BPS:-450}"
options_outperformance_base_premium_bps="${SORASWAP_OPTIONS_OUTPERFORMANCE_BASE_PREMIUM_BPS:-600}"
options_shout_max_notional="${SORASWAP_OPTIONS_SHOUT_MAX_NOTIONAL:-30000}"
options_outperformance_max_notional="${SORASWAP_OPTIONS_OUTPERFORMANCE_MAX_NOTIONAL:-20000}"
options_factory_bump_activate_bps="${SORASWAP_OPTIONS_GUARD_BUMP_ACTIVATE_BPS:-8000}"
options_factory_bump_deactivate_bps="${SORASWAP_OPTIONS_GUARD_BUMP_DEACTIVATE_BPS:-6000}"
options_factory_pause_threshold_bps="${SORASWAP_OPTIONS_GUARD_PAUSE_THRESHOLD_BPS:-9500}"
options_factory_bump_percent_bps="${SORASWAP_OPTIONS_GUARD_BUMP_PERCENT_BPS:-1500}"
cover_required_observations="${SORASWAP_COVER_REQUIRED_OBSERVATIONS:-3}"
cover_policy_required_observations="${SORASWAP_COVER_SMOKE_POLICY_REQUIRED_OBSERVATIONS:-$cover_required_observations}"
cover_oracle_stale_slots="${SORASWAP_COVER_ORACLE_STALE_SLOTS:-120}"
job_name="${SORASWAP_AUTOMATION_SMOKE_JOB:-smoke_job_${smoke_run_id}}"
# The smoke dispatches and completes the job with the signer, so the signer runs it.
automation_executor="${SORASWAP_AUTOMATION_SMOKE_EXECUTOR:-$SORASWAP_AUTHORITY}"
automation_next_slot="${SORASWAP_AUTOMATION_SMOKE_NEXT_SLOT:-5}"
automation_resume_slot="${SORASWAP_AUTOMATION_SMOKE_RESUME_SLOT:-6}"
automation_retry_delay_slots="${SORASWAP_AUTOMATION_SMOKE_RETRY_DELAY_SLOTS:-3}"
automation_max_retries="${SORASWAP_AUTOMATION_SMOKE_MAX_RETRIES:-2}"
automation_cron_interval_slots="${SORASWAP_AUTOMATION_SMOKE_CRON_INTERVAL_SLOTS:-4}"
intent_smoke_id="${SORASWAP_INTENT_SMOKE_ID:-smoke_intent_${smoke_run_id}}"
intent_amount_in="${SORASWAP_INTENT_SMOKE_AMOUNT_IN:-10}"
intent_min_out="${SORASWAP_INTENT_SMOKE_MIN_OUT:-9}"
intent_amount_out="${SORASWAP_INTENT_SMOKE_AMOUNT_OUT:-10}"
intent_solver_fee_bps="${SORASWAP_INTENT_SMOKE_SOLVER_FEE_BPS:-30}"
intent_deadline_slot="${SORASWAP_INTENT_SMOKE_DEADLINE_SLOT:-}"
intent_deadline_offset_slots="${SORASWAP_INTENT_SMOKE_DEADLINE_OFFSET_SLOTS:-100}"
intent_nonce="${SORASWAP_INTENT_SMOKE_NONCE:-1}"
# The bootstrap launch vault holds n3x and mints vn3x. A share asset names one
# vault (ShareAssetAlreadyBound) and is never any vault's underlying asset
# (ShareAssetIsUnderlying), so the smoke uses the launch vault and proves that a
# second vault on vn3x and a vault minting n3x are both refused.
vault_smoke_id="${SORASWAP_VAULT_SMOKE_ID:-${SORASWAP_LAUNCH_VAULT_ID:-n3x_savings}}"
vault_rejected_id="smoke_vn3x_share_${smoke_run_id}"
vault_minting_rejected_id="smoke_n3x_mint_${smoke_run_id}"
vault_redeem_request_id="${SORASWAP_VAULT_SMOKE_REDEEM_REQUEST_ID:-smoke_vault_redeem_${smoke_run_id}}"
vault_deposit_amount="${SORASWAP_VAULT_SMOKE_DEPOSIT_AMOUNT:-25}"
vault_redeem_shares="${SORASWAP_VAULT_SMOKE_REDEEM_SHARES:-10}"
operator_service="${SORASWAP_OPERATOR_SMOKE_SERVICE:-smoke_solver_${smoke_run_id}}"
operator_unregistered_service="${SORASWAP_OPERATOR_SMOKE_UNREGISTERED_SERVICE:-smoke_unbonded_operator_${smoke_run_id}}"
operator_min_bond="${SORASWAP_OPERATOR_SMOKE_MIN_BOND:-100}"
operator_bond_amount="${SORASWAP_OPERATOR_SMOKE_BOND_AMOUNT:-125}"
operator_heartbeat_slot="${SORASWAP_OPERATOR_SMOKE_HEARTBEAT_SLOT:-11}"
operator_health_bps="${SORASWAP_OPERATOR_SMOKE_HEALTH_BPS:-8000}"
margin_market_id="${SORASWAP_MARGIN_SMOKE_MARKET_ID:-smoke_portfolio_${smoke_run_id}}"
margin_account_key="${SORASWAP_MARGIN_SMOKE_ACCOUNT_KEY:-smoke_account_${smoke_run_id}}"
margin_risk_weight_bps="${SORASWAP_MARGIN_SMOKE_RISK_WEIGHT_BPS:-8000}"
margin_liquidation_threshold_bps="${SORASWAP_MARGIN_SMOKE_LIQUIDATION_THRESHOLD_BPS:-1000}"
margin_collateral_amount="${SORASWAP_MARGIN_SMOKE_COLLATERAL:-100}"
margin_exposure_amount="${SORASWAP_MARGIN_SMOKE_EXPOSURE:-2000}"
margin_rejected_withdraw_amount="${SORASWAP_MARGIN_SMOKE_REJECT_WITHDRAW:-1}"
rwa_market_id="${SORASWAP_RWA_SMOKE_MARKET_ID:-smoke_tbill_2026_${smoke_run_id}}"
rwa_redemption_id="${SORASWAP_RWA_SMOKE_REDEMPTION_ID:-smoke_rwa_redeem_${smoke_run_id}}"
rwa_initial_nav_per_share="${SORASWAP_RWA_SMOKE_INITIAL_NAV:-100}"
rwa_report_nav_per_share="${SORASWAP_RWA_SMOKE_REPORT_NAV:-105}"
rwa_initial_total_shares="${SORASWAP_RWA_SMOKE_INITIAL_SHARES:-1000}"
rwa_report_total_shares="${SORASWAP_RWA_SMOKE_REPORT_SHARES:-900}"
rwa_redeem_shares="${SORASWAP_RWA_SMOKE_REDEEM_SHARES:-100}"
dlmm_hook_id="${SORASWAP_DLMM_HOOK_SMOKE_ID:-smoke_dynamic_fee_${smoke_run_id}}"
dlmm_disabled_hook_id="${SORASWAP_DLMM_HOOK_DISABLED_SMOKE_ID:-smoke_disabled_hook_${smoke_run_id}}"
dlmm_limit_order_id="${SORASWAP_DLMM_HOOK_LIMIT_ORDER_ID:-smoke_limit_order_${smoke_run_id}}"
dlmm_twamm_order_id="${SORASWAP_DLMM_HOOK_TWAMM_ORDER_ID:-smoke_twamm_order_${smoke_run_id}}"
dlmm_hook_phase="${SORASWAP_DLMM_HOOK_SMOKE_PHASE:-1}"
dlmm_hook_max_fee_pips="${SORASWAP_DLMM_HOOK_SMOKE_MAX_FEE_PIPS:-5000}"
dlmm_hook_amount_in="${SORASWAP_DLMM_HOOK_SMOKE_AMOUNT_IN:-20}"
dlmm_hook_min_out="${SORASWAP_DLMM_HOOK_SMOKE_MIN_OUT:-18}"
dlmm_hook_amount_out="${SORASWAP_DLMM_HOOK_SMOKE_AMOUNT_OUT:-19}"
dlmm_hook_interval_slots="${SORASWAP_DLMM_HOOK_SMOKE_INTERVAL_SLOTS:-4}"
conditional_escrow_id="${SORASWAP_CONDITIONAL_ESCROW_SMOKE_ID:-smoke_conditional_escrow_${smoke_run_id}}"
conditional_escrow_amount="${SORASWAP_CONDITIONAL_ESCROW_SMOKE_AMOUNT:-5}"
conditional_escrow_condition_code="${SORASWAP_CONDITIONAL_ESCROW_SMOKE_CONDITION_CODE:-7}"
conditional_escrow_expiry_offset_slots="${SORASWAP_CONDITIONAL_ESCROW_SMOKE_EXPIRY_OFFSET_SLOTS:-100}"
pool_fee_pips="${SORASWAP_POOL_FEE_PIPS:-3000}"
pool_bin_step="${SORASWAP_POOL_BIN_STEP:-1}"
pool_active_bin="${SORASWAP_POOL_ACTIVE_BIN:-0}"
pool_position_id="${SORASWAP_POOL_POSITION_ID:-smoke_dlmm_lp}"
pool_position_base="${SORASWAP_POOL_POSITION_BASE:-500}"
pool_position_quote="${SORASWAP_POOL_POSITION_QUOTE:-500}"
pool_position_remove_shares="${SORASWAP_POOL_POSITION_REMOVE_SHARES:-500}"
soraswap_require_positive_json_number_setting "SORASWAP_POOL_POSITION_REMOVE_SHARES" "$pool_position_remove_shares"
pool_impact_cap_bps="${SORASWAP_POOL_IMPACT_CAP_BPS:-10000}"
pool_min_reserve_base="${SORASWAP_POOL_MIN_RESERVE_BASE:-0}"
pool_min_reserve_quote="${SORASWAP_POOL_MIN_RESERVE_QUOTE:-0}"
pool_max_bins_per_swap="${SORASWAP_POOL_MAX_BINS_PER_SWAP:-8}"
pool_bin_liquidity_cap="${SORASWAP_POOL_BIN_LIQUIDITY_CAP:-0}"
router_bin_quote_in="${SORASWAP_ROUTER_BIN_QUOTE_IN:-10}"
swap_amount_in="${SORASWAP_POOL_SMOKE_SWAP_IN:-1500}"

usdt_scale="$(soraswap_asset_scale_for_definition "$config" "$usdt_id")"
if [[ "$smoke_scope" != "foundation" ]]; then
  if [[ -n "$launchpad_claim_slot" ]]; then
    soraswap_require_nonnegative_integer_setting "SORASWAP_LAUNCHPAD_CLAIM_SLOT" "$launchpad_claim_slot" || exit 1
  fi
  soraswap_require_positive_integer_setting "SORASWAP_LAUNCHPAD_CLAIM_DELAY_SLOTS" "$launchpad_claim_delay_slots" || exit 1
  soraswap_require_positive_integer_setting "SORASWAP_REFUND_SALE_CLAIM_DELAY_SLOTS" "$refund_sale_claim_delay_slots" || exit 1
  soraswap_require_nonnegative_integer_setting "SORASWAP_AUTOMATION_SMOKE_RESUME_SLOT" "$automation_resume_slot" || exit 1
  if (( options_shout_notional * options_shout_base_premium_bps % 10000 != 0 )); then
    echo "local smoke shout notional and premium bps must produce an integral premium" >&2
    exit 1
  fi
  if (( options_outperformance_notional * options_outperformance_base_premium_bps % 10000 != 0 )); then
    echo "local smoke outperformance notional and premium bps must produce an integral premium" >&2
    exit 1
  fi
  python3 "$SORASWAP_ROOT/scripts/smoke_amounts.py" margin \
    --scale "$usdt_scale" --risk-weight "$margin_risk_weight_bps" --threshold "$margin_liquidation_threshold_bps" \
    --collateral "$margin_collateral_amount" --exposure "$margin_exposure_amount" --withdraw "$margin_rejected_withdraw_amount"
fi

assert_view_result_equals() {
  local label="$1"
  local view_json="$2"
  local expected_json="$3"
  local actual_json

  actual_json="$(contract_view_result_json "$view_json")"
  if json_equals "$actual_json" "$expected_json"; then
    return 0
  fi

  echo "local smoke view mismatch for $label" >&2
  jq -n \
    --arg label "$label" \
    --argjson expected "$expected_json" \
    --argjson actual "$actual_json" \
    '{ label: $label, expected: $expected, actual: $actual }' >&2
  exit 1
}

assert_view_result_matches_any() {
  local label="$1"
  local view_json="$2"
  local expected_variants_json="$3"
  local actual_json

  actual_json="$(contract_view_result_json "$view_json")"
  if jq -n -e --argjson actual "$actual_json" --argjson expected "$expected_variants_json" \
    '$expected | any(. == $actual)' >/dev/null; then
    return 0
  fi

  echo "local smoke view mismatch for $label" >&2
  jq -n \
    --arg label "$label" \
    --argjson expected "$expected_variants_json" \
    --argjson actual "$actual_json" \
    '{ label: $label, expected_any: $expected, actual: $actual }' >&2
  exit 1
}

print_smoke_tx() {
  local label="$1"
  local tx_hash="${2:-}"

  if [[ -n "$tx_hash" ]]; then
    echo "local smoke committed $label tx: $tx_hash"
    return 0
  fi

  echo "local smoke committed $label tx: skipped"
}

publish_perps_market_oracle() {
  local result_variable="$1"
  local mark_price_bps="$2"
  local index_price_bps="$3"
  local attestation_hash="$4"
  local oracle_slot payload_json tx_hash oracle_state_json

  soraswap_next_oracle_slot "$config" oracle_slot
  payload_json="$(jq -cn \
    --arg market_id "1" \
    --arg mark_price_bps "$mark_price_bps" \
    --arg index_price_bps "$index_price_bps" \
    --arg confidence_bps "25" \
    --arg oracle_slot "$oracle_slot" \
    --arg status_flags "0" \
    --arg attestation_hash "$attestation_hash" \
    '{
      market_id: $market_id,
      mark_price_bps: $mark_price_bps,
      index_price_bps: $index_price_bps,
      confidence_bps: $confidence_bps,
      oracle_slot: $oracle_slot,
      status_flags: $status_flags,
      attestation_hash: $attestation_hash
    }')"
  tx_hash="$(soraswap_call_contract_as_oracle_and_wait \
    "$config" \
    "$perps_engine_contract" \
    publish_market_oracle \
    "$payload_json")"
  oracle_state_json="$(contract_view_result_json "$(submit_contract_view \
    "$config" \
    "$perps_engine_contract" \
    market_oracle_state \
    "$SORASWAP_SMOKE_GAS_LIMIT" \
    '{"market_id":"1"}')")"
  if ! jq -en \
    --argjson actual "$oracle_state_json" \
    --argjson mark_price_bps "$mark_price_bps" \
    --argjson index_price_bps "$index_price_bps" \
    --argjson oracle_slot "$oracle_slot" \
    --argjson attestation_hash "$attestation_hash" \
    '$actual == [$mark_price_bps, $index_price_bps, 25, $oracle_slot, $attestation_hash]' \
    >/dev/null; then
    echo "local smoke perps typed oracle publication did not reach the expected state" >&2
    jq -cn \
      --argjson expected "[$mark_price_bps,$index_price_bps,25,$oracle_slot,$attestation_hash]" \
      --argjson actual "$oracle_state_json" \
      '{ expected: $expected, actual: $actual }' >&2
    return 1
  fi
  typeset -g perps_last_oracle_slot="$oracle_slot"
  typeset -g "$result_variable=$tx_hash"
}

local_smoke_periodic_triggers=(soraswap_range_governor_tick)
if [[ "$smoke_scope" != "foundation" ]]; then
  local_smoke_periodic_triggers+=(
    soraswap_twamm_tick
    soraswap_perps_lifecycle_tick
  )
fi
pause_local_smoke_periodic_triggers() {
  local trigger_id active

  [[ "$local_smoke_pause_periodic_triggers" == 1 ]] || return 0
  (( ${#local_smoke_triggers_to_restore[@]} == 0 )) || return 0
  active="$(soraswap_iroha_trigger_list_array_json "$config" 1)" || return 1

  for trigger_id in "${local_smoke_periodic_triggers[@]}"; do
    jq -e --arg id "$trigger_id" 'index($id) != null' <<<"$active" >/dev/null || continue
    echo "local smoke pausing periodic trigger: $trigger_id" >&2
    # Record the original state before submission, including a lost receipt.
    local_smoke_triggers_to_restore+=("$trigger_id")
    soraswap_disable_trigger "$config" "$trigger_id" >/dev/null || return $?
  done
  soraswap_wait_for_trigger_activity "$config" false "${local_smoke_periodic_triggers[@]}"
}

restore_local_smoke_periodic_triggers() {
  local trigger_id active attempt
  (( ${#local_smoke_triggers_to_restore[@]} )) || return 0
  # A lost pause receipt can be followed by a stale list. Reconcile once
  # more if the original set is still missing after the readback window.
  for attempt in 1 2; do
    active="$(soraswap_iroha_trigger_list_array_json "$config" 1)" || active='[]'
    for trigger_id in "${local_smoke_triggers_to_restore[@]}"; do
      if jq -e --arg id "$trigger_id" 'index($id) != null' <<<"$active" >/dev/null; then
        continue
      fi
      echo "local smoke restoring periodic trigger: $trigger_id" >&2
      soraswap_enable_trigger "$config" "$trigger_id" >/dev/null \
        || echo "local smoke checking unconfirmed restore for $trigger_id" >&2
    done
    if soraswap_wait_for_trigger_activity "$config" true "${local_smoke_triggers_to_restore[@]}"; then
      local_smoke_triggers_to_restore=()
      return 0
    fi
  done
  return 1
}
pause_local_smoke_periodic_triggers

reward_asset_scale="$(soraswap_asset_scale_for_definition "$config" "$xor_id")"
referral_expected_member_share=0
referral_expected_parent_share=0
referral_expected_accrual=0
referral_expected_asset_scale=0
if [[ "$smoke_scope" != "foundation" ]]; then
  soraswap_prepare_launchpad_smoke
  soraswap_prepare_referral_smoke
  referral_expected_accrual="$referral_accrual_amount"
  referral_expected_asset_scale="$reward_asset_scale"
fi
soraswap_validate_automation_smoke
if [[ "$smoke_scope" != "foundation" ]]; then
  source "$SORASWAP_ROOT/scripts/smoke_referral.sh"
  soraswap_check_referral_members
fi
if [[ "$smoke_scope" == full ]]; then
  soraswap_validate_farm_smoke
  soraswap_perps_smoke_amounts
  soraswap_quote_smoke_options
  soraswap_prepare_smoke_series 1 check
  soraswap_prepare_smoke_series 2 check
  if (( options_shout_notional <= 0 || options_outperformance_notional <= 0 || options_shout_collateral_locked <= 0 || options_outperformance_collateral_locked <= 0 )); then
    echo "invalid options sizing for smoke: notionals and collateral must be positive" >&2
    exit 1
  fi
  if (( options_shout_premium_paid < (options_shout_notional * options_shout_base_premium_bps / 10000) || options_outperformance_premium_paid < (options_outperformance_notional * options_outperformance_base_premium_bps / 10000) )); then
    echo "invalid options premium configuration for smoke: premium must satisfy the current series floor" >&2
    exit 1
  fi
  soraswap_prepare_cover_smoke
  if [[ "$dlmm_disabled_hook_id" == "$dlmm_hook_id" ]]; then
    echo "enabled and disabled DLMM smoke hooks must use different IDs" >&2
    exit 1
  fi
  soraswap_intent_amounts
  python3 "$SORASWAP_ROOT/scripts/smoke_vault.py" "$vault_deposit_amount" "$vault_redeem_shares"
  soraswap_validate_operator_smoke
  soraswap_prepare_rwa_smoke
  soraswap_require_positive_integer_at_most_setting "SORASWAP_DLMM_HOOK_SMOKE_PHASE" "$dlmm_hook_phase" 3 || exit 1
  soraswap_require_nonnegative_integer_at_most_setting "SORASWAP_DLMM_HOOK_SMOKE_MAX_FEE_PIPS" "$dlmm_hook_max_fee_pips" 999999 || exit 1
  soraswap_hook_amounts
fi
python3 "$SORASWAP_ROOT/scripts/smoke_escrow.py" \
  "$conditional_escrow_amount" "$conditional_escrow_condition_code" "$conditional_escrow_expiry_offset_slots" "$usdt_scale"

source "$SORASWAP_ROOT/scripts/smoke_n3x.sh"

pool_before_swap_view_json="$(submit_contract_view "$config" "$dlmm_pool_contract" mirror_state "$SORASWAP_SMOKE_GAS_LIMIT")"
launchpad_initialization_bin="$(submit_contract_view "$config" "$dlmm_pool_contract" launchpad_binding "$SORASWAP_SMOKE_GAS_LIMIT" \
  | jq -er '.result[1]')"
dlmm_remove_before_mirror="$pool_position_remove_shares"
source "$SORASWAP_ROOT/scripts/smoke_dlmm_swap.sh"
dlmm_collect_position_fees_tx_hash=""
dlmm_position_after_swap_view_json="$(submit_contract_view "$config" "$dlmm_pool_contract" mirror_position "$SORASWAP_SMOKE_GAS_LIMIT" "$(
  jq -cn \
    --arg position_id "$pool_position_id" \
    '{
      position_id: $position_id
    }'
)")"
dlmm_pending_position_fees_view_json="$(submit_contract_view "$config" "$dlmm_pool_contract" quote_position_fees "$SORASWAP_SMOKE_GAS_LIMIT" "$(
  jq -cn \
    --arg position_id "$pool_position_id" \
    '{
      position_id: $position_id
    }'
)")"
dlmm_pending_position_fees_result="$(jq -ce .result <<<"$dlmm_pending_position_fees_view_json")"
dlmm_pending_position_fee_base="$(jq -r '.[0] // 0' <<<"$dlmm_pending_position_fees_result")"
dlmm_pending_position_fee_quote="$(jq -r '.[1] // 0' <<<"$dlmm_pending_position_fees_result")"
if (( dlmm_pending_position_fee_base > 0 || dlmm_pending_position_fee_quote > 0 )); then
  dlmm_collect_position_fees_tx_hash="$(call_contract_and_wait "$config" "$dlmm_pool_contract" collect_position_fees "$(
    jq -cn \
      --arg position_id "$pool_position_id" \
      '{
        position_id: $position_id
      }'
  )")"
else
  echo "local smoke skip: dlmm position has no pending fees; skipping collect_position_fees"
fi
dlmm_remove_position_tx_hash="$(call_contract_and_wait "$config" "$dlmm_pool_contract" remove_position_liquidity "$(
  jq -cn \
    --arg position_id "$pool_position_id" \
    --arg shares "$pool_position_remove_shares" \
    '{
      position_id: $position_id,
      shares: $shares
    }'
)")"

intent_open_tx_hash=""
intent_replay_rejection=""
intent_fill_tx_hash=""
intent_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
vault_share_asset_rejection=""
vault_share_mint_rejection=""
vault_deposit_tx_hash=""
vault_request_redeem_tx_hash=""
vault_claim_redeem_tx_hash=""
vault_state_before_view_json='{"ok":true,"result":null,"normalized_result":null}'
vault_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
vault_redemption_json=null
vault_pending_assets_view_json='{"ok":true,"result":null,"normalized_result":null}'
operator_unbonded_rejection=""
operator_register_tx_hash=""
operator_bond_tx_hash=""
operator_heartbeat_tx_hash=""
operator_accrue_fees_tx_hash=""
operator_claim_fees_tx_hash=""
operator_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
margin_register_market_tx_hash=""
margin_deposit_collateral_tx_hash=""
margin_approve_exposure_tx_hash=""
margin_lock_exposure_tx_hash=""
margin_unhealthy_withdraw_rejection=""
margin_liquidate_account_tx_hash=""
margin_proof_json='null'
margin_account_health_view_json='{"ok":true,"result":null,"normalized_result":null}'
rwa_issue_lot_tx_hash=""
rwa_duplicate_issue_rejection=""
rwa_report_nav_tx_hash=""
rwa_request_redemption_tx_hash=""
rwa_settle_redemption_tx_hash=""
rwa_market_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
rwa_redemption_terms_view_json='{"ok":true,"result":null,"normalized_result":null}'
rwa_redemption_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
dlmm_disabled_hook_rejection=""
dlmm_disable_hook_tx_hash=""
dlmm_configure_hook_tx_hash=""
dlmm_place_limit_order_tx_hash=""
dlmm_schedule_twamm_tx_hash=""
dlmm_record_execution_tx_hash=""
dlmm_hook_quote_view_json='{"ok":true,"result":null,"normalized_result":null}'
twamm_order_state_view_json='{"ok":true,"result":null,"normalized_result":null}'

if [[ "$smoke_scope" != "foundation" ]]; then
source "$SORASWAP_ROOT/scripts/smoke_intent.sh"
source "$SORASWAP_ROOT/scripts/smoke_vault.sh"

source "$SORASWAP_ROOT/scripts/smoke_operator.sh"

source "$SORASWAP_ROOT/scripts/smoke_margin.sh"

source "$SORASWAP_ROOT/scripts/smoke_rwa.sh"

source "$SORASWAP_ROOT/scripts/smoke_hooks.sh"
fi

launchpad_token_creation_json='null'
launchpad_tx_hash=""
launchpad_config_vesting_tx_hash=""
launchpad_close_tx_hash=""
launchpad_claim_inventory_tx_hash=""
launchpad_claim_tx_hash=""
launchpad_seed_inventory_tx_hash=""
launchpad_configure_seed_tx_hash=""
launchpad_seed_liquidity_tx_hash=""
launchpad_finalize_activation_tx_hash=""
launchpad_mirror_view_json='{"ok":true,"result":null,"normalized_result":null}'
launchpad_mirror_accounting_view_json='{"ok":true,"result":null,"normalized_result":null}'
launchpad_activation_view_json='{"ok":true,"result":null,"normalized_result":null}'
launchpad_activation_shares=0
refund_sale_init_tx_hash=""
refund_sale_config_tx_hash=""
refund_sale_contribute_tx_hash=""
refund_sale_close_tx_hash=""
refund_sale_refund_tx_hash=""
refund_allocation_mirror_view_json='{"ok":true,"result":null,"normalized_result":null}'
referral_config_tx_hash=""
referral_tiers_tx_hash=""
referral_parent_bind_tx_hash=""
referral_bind_tx_hash=""
referral_accrue_tx_hash=""
referral_claim_tx_hash=""
referral_parent_claim_tx_hash=""
referral_mirror_view_json='{"ok":true,"result":null,"normalized_result":null}'
farm_forecast_inputs_json='null'
farm_config_tx_hash=""
farm_fund_tx_hash=""
farm_stake_tx_hash=""
farm_sync_claim_tx_hash=""
farm_claim_tx_hash=""
farm_sync_unstake_tx_hash=""
farm_unstake_tx_hash=""
farm_mirror_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_open_tx_hash=""
perps_funding_tx_hash=""
perps_add_margin_tx_hash=""
perps_remove_margin_tx_hash=""
perps_close_tx_hash=""
perps_liquidation_open_tx_hash=""
perps_liquidation_queue_tx_hash=""
perps_liquidation_recover_tx_hash=""
perps_liquidation_requeue_tx_hash=""
perps_liquidation_execute_tx_hash=""
perps_entry_oracle_tx_hash=""
perps_funding_oracle_tx_hash=""
perps_remove_oracle_tx_hash=""
perps_close_oracle_tx_hash=""
perps_liquidation_entry_oracle_tx_hash=""
perps_liquidation_queue_oracle_tx_hash=""
perps_liquidation_recover_oracle_tx_hash=""
perps_liquidation_requeue_oracle_tx_hash=""
perps_liquidation_execute_oracle_tx_hash=""
perps_last_oracle_slot=0
options_shout_renew_tx_hash=""
options_shout_fund_tx_hash=""
options_shout_buy_tx_hash=""
options_shout_record_tx_hash=""
options_shout_final_mark_tx_hash=""
options_shout_exercise_tx_hash=""
options_outperformance_renew_tx_hash=""
options_outperformance_fund_tx_hash=""
options_outperformance_buy_tx_hash=""
options_outperformance_settle_tx_hash=""
options_outperformance_exercise_tx_hash=""
cover_register_tx_hash=""
cover_reserve_topup_tx_hash=""
cover_arm_tx_hash=""
cover_trigger_hashes='{"cover_trigger_1":null,"cover_trigger_2":null,"cover_trigger_3":null,"cover_trigger_4":null}'
cover_claim_tx_hash=""
perps_engine_config_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_funding_balance_before_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_funding_balance_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_position_after_add_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_position_after_remove_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_collateral_pool_before_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_collateral_pool_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_market_oracle_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_market_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_market_risk_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_automation_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_position_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_recovery_position_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_recovery_position_liquidation_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_liquidation_position_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_liquidation_position_liquidation_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_liquidation_queue_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_liquidation_recovery_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_liquidation_requeue_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_liquidation_execute_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_liquidation_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
options_factory_config_view_json='{"ok":true,"result":null,"normalized_result":null}'
options_factory_treasury_view_json='{"ok":true,"result":null,"normalized_result":null}'
options_factory_treasury_before_result='[0,0,0,0,0]'
options_factory_treasury_expected_json='null'
options_factory_shout_series_view_json='{"ok":true,"result":null,"normalized_result":null}'
options_factory_outperformance_series_view_json='{"ok":true,"result":null,"normalized_result":null}'
options_factory_automation_view_json='{"ok":true,"result":null,"normalized_result":null}'
options_factory_shout_position_view_json='{"ok":true,"result":null,"normalized_result":null}'
options_factory_outperformance_position_view_json='{"ok":true,"result":null,"normalized_result":null}'
cover_manager_config_view_json='{"ok":true,"result":null,"normalized_result":null}'
cover_reserve_view_json='{"ok":true,"result":null,"normalized_result":null}'
cover_reserve_before_result='null'
cover_schedule_json='null'
cover_reserve_expected_json='null'
cover_reserve_topup=0
cover_automation_view_json='{"ok":true,"result":null,"normalized_result":null}'
cover_policy_view_json='{"ok":true,"result":null,"normalized_result":null}'
trigger_registration_evidence_json='{"registered_triggers":[],"registered_trigger_ids":[],"active_trigger_ids":[],"expected_trigger_ids":[],"expected_trigger_details":[],"missing_expected_trigger_ids":[]}'
epoch_auction_native_close_evidence_json='{"ok":false}'
epoch_auction_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
dlmm_range_governor_view_json='{"ok":true,"result":null,"normalized_result":null}'
twamm_trigger_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
options_factory_lifecycle_view_json='{"ok":true,"result":null,"normalized_result":null}'
cover_lifecycle_view_json='{"ok":true,"result":null,"normalized_result":null}'
launchpad_lifecycle_view_json='{"ok":true,"result":null,"normalized_result":null}'
vault_lifecycle_view_json='{"ok":true,"result":null,"normalized_result":null}'
perps_lifecycle_view_json='{"ok":true,"result":null,"normalized_result":null}'
conditional_escrow_open_tx_hash=""
conditional_escrow_execute_tx_hash=""
conditional_escrow_state_view_json='{"ok":true,"result":null,"normalized_result":null}'
job_enqueue_tx_hash=""
job_config_tx_hash=""
job_assign_executor_tx_hash=""
job_cron_tx_hash=""
job_dispatch_tx_hash=""
job_pause_tx_hash=""
job_resume_tx_hash=""
job_retry_tx_hash=""
job_retry_dispatch_tx_hash=""
job_complete_tx_hash=""
job_mirror_view_json='{"ok":true,"result":null,"normalized_result":null}'

if [[ "$smoke_scope" != "foundation" ]]; then
soraswap_prepare_perps_smoke
soraswap_check_perps_market
launchpad_token_creation_json="$(smoke_launchpad_token_creation "$config" "$launchpad_sale_factory_contract" "$xor_id" "$smoke_run_id")"
launchpad_current_slot="$(soraswap_current_block_height "$config")"
if ! soraswap_block_height_gte "$launchpad_current_slot" 1; then
  echo "unable to determine current block height before launchpad smoke claim-slot setup" >&2
  exit 1
fi
if [[ -z "$launchpad_claim_slot" ]]; then
  launchpad_claim_slot="$(soraswap_offset_block_height "$launchpad_current_slot" "$launchpad_claim_delay_slots")"
elif soraswap_block_height_gte "$launchpad_current_slot" "$launchpad_claim_slot"; then
  echo "SORASWAP_LAUNCHPAD_CLAIM_SLOT must be greater than current block height $launchpad_current_slot when lifecycle triggers are active; got $launchpad_claim_slot" >&2
  exit 1
fi
launchpad_claim_end_slot="$(soraswap_offset_block_height "$launchpad_claim_slot" 1)"
soraswap_require_launchpad_sale_window "$config" "$launchpad_sale_factory_contract" "local smoke launchpad sale" \
  "$launchpad_claim_slot" "$launchpad_current_slot" || exit 1
launchpad_config_vesting_tx_hash="$(call_contract_and_wait "$config" "$launchpad_sale_factory_contract" init_sale "$(
  jq -cn \
    --arg sale "$sale_name" \
    --arg sale_asset "$launchpad_sale_asset_id" \
    --arg payment_asset "$xor_id" \
    --arg treasury "$vault_account" \
    --arg unit_price "1" \
    --arg soft_cap "1" \
    --arg hard_cap "100000" \
    --arg claim_start_slot "$launchpad_claim_slot" \
    --arg claim_end_slot "$launchpad_claim_end_slot" \
    '{
      sale: $sale,
      sale_asset: $sale_asset,
      payment_asset: $payment_asset,
      treasury: $treasury,
      unit_price: $unit_price,
      soft_cap: $soft_cap,
      hard_cap: $hard_cap,
      claim_start_slot: $claim_start_slot,
      claim_end_slot: $claim_end_slot
    }'
  )")"
launchpad_tx_hash="$(call_contract_and_wait "$config" "$launchpad_sale_factory_contract" contribute_recorded "$(
  jq -cn \
    --arg sale "$sale_name" \
    --arg allocation "$launchpad_allocation_id" \
    --arg payment_amount "$launchpad_payment_amount" \
    '{
      sale: $sale,
      allocation: $allocation,
      payment_amount: $payment_amount
    }'
)")"
launchpad_seed_inventory_tx_hash="$(call_contract_and_wait "$config" "$launchpad_sale_factory_contract" deposit_seed_inventory "$(
  jq -cn \
    --arg sale "$sale_name" \
    --arg amount "$launchpad_seed_sale_amount" \
    '{
      sale: $sale,
      amount: $amount
    }'
)")"
launchpad_configure_seed_tx_hash="$(call_contract_and_wait "$config" "$launchpad_sale_factory_contract" configure_seed_liquidity "$(
  jq -cn \
    --arg sale "$sale_name" \
    --arg payment_amount "$launchpad_seed_payment_amount" \
    --arg sale_amount "$launchpad_seed_sale_amount" \
    '{
      sale: $sale,
      payment_amount: $payment_amount,
      sale_amount: $sale_amount
    }'
)")"
launchpad_finalize_activation_tx_hash="$(call_contract_and_wait "$config" "$launchpad_sale_factory_contract" finalize_sale_activation "$(
  jq -cn \
    --arg sale "$sale_name" \
    --arg claim_inventory_amount "$launchpad_claim_inventory_amount" \
    '{
      sale: $sale,
      claim_inventory_amount: $claim_inventory_amount
    }'
)")"
soraswap_wait_for_block_height_at_least "$config" "$launchpad_claim_end_slot" "launchpad allocation claim"
launchpad_claim_tx_hash="$(call_contract_and_wait "$config" "$launchpad_sale_factory_contract" claim_allocation "$(
  jq -cn \
    --arg allocation "$launchpad_allocation_id" \
    '{
      allocation: $allocation
    }'
)")"
refund_sale_current_slot="$(soraswap_current_block_height "$config")"
if ! soraswap_block_height_gte "$refund_sale_current_slot" 1; then
  echo "unable to determine current block height before refund-sale smoke claim-slot setup" >&2
  exit 1
fi
refund_sale_claim_slot="$(soraswap_offset_block_height "$refund_sale_current_slot" "$refund_sale_claim_delay_slots")"
refund_sale_claim_end_slot="$(soraswap_offset_block_height "$refund_sale_claim_slot" 1)"
soraswap_require_launchpad_sale_window "$config" "$launchpad_sale_factory_contract" "local smoke refund sale" \
  "$refund_sale_claim_slot" "$refund_sale_current_slot" || exit 1
refund_sale_init_tx_hash="$(call_contract_and_wait "$config" "$launchpad_sale_factory_contract" init_sale "$(
  jq -cn \
    --arg sale "$refund_sale_name" \
    --arg sale_asset "$launchpad_sale_asset_id" \
    --arg payment_asset "$xor_id" \
    --arg treasury "$vault_account" \
    --arg unit_price "1" \
    --arg soft_cap "$refund_soft_cap" \
    --arg hard_cap "100000" \
    --arg claim_start_slot "$refund_sale_claim_slot" \
    --arg claim_end_slot "$refund_sale_claim_end_slot" \
    '{
      sale: $sale,
      sale_asset: $sale_asset,
      payment_asset: $payment_asset,
      treasury: $treasury,
      unit_price: $unit_price,
      soft_cap: $soft_cap,
      hard_cap: $hard_cap,
      claim_start_slot: $claim_start_slot,
      claim_end_slot: $claim_end_slot
    }'
)")"
refund_sale_config_tx_hash=""
refund_sale_contribute_tx_hash="$(call_contract_and_wait "$config" "$launchpad_sale_factory_contract" contribute_recorded "$(
  jq -cn \
    --arg sale "$refund_sale_name" \
    --arg allocation "$refund_allocation_id" \
    --arg payment_amount "$refund_payment_amount" \
    '{
      sale: $sale,
      allocation: $allocation,
      payment_amount: $payment_amount
    }'
)")"
refund_sale_close_tx_hash="$(call_contract_and_wait "$config" "$launchpad_sale_factory_contract" close_sale "$(
  jq -cn \
    --arg sale "$refund_sale_name" \
    '{ sale: $sale }'
)")"
refund_sale_refund_tx_hash="$(call_contract_and_wait "$config" "$launchpad_sale_factory_contract" refund_allocation "$(
  jq -cn \
    --arg allocation "$refund_allocation_id" \
    '{
      allocation: $allocation
    }'
)")"
refund_allocation_mirror_view_json="$(submit_contract_view "$config" "$launchpad_sale_factory_contract" mirror_allocation "$SORASWAP_SMOKE_GAS_LIMIT" "$(
  jq -cn \
    --arg allocation "$refund_allocation_id" \
    '{ allocation: $allocation }'
)")"

soraswap_run_referral_smoke

source "$SORASWAP_ROOT/scripts/smoke_farm.sh"
launchpad_activation_view_json="$(submit_contract_view "$config" "$launchpad_sale_factory_contract" activation_state "$SORASWAP_SMOKE_GAS_LIMIT" "$(
  jq -cn \
    --arg sale "$sale_name" \
    '{ sale: $sale }'
)")"
launchpad_activation_shares="$(jq -er '.result[1]' <<<"$launchpad_activation_view_json")"

perps_market_oracle_state_before_view_json="$(submit_contract_view "$config" "$perps_engine_contract" market_oracle_state "$SORASWAP_SMOKE_GAS_LIMIT" '{"market_id":"1"}')"
perps_market_oracle_slot_before="$(jq -er '.result[3]' <<<"$perps_market_oracle_state_before_view_json")"
soraswap_observe_oracle_slot "$perps_market_oracle_slot_before"

soraswap_prepare_perps_positions
publish_perps_market_oracle \
  perps_entry_oracle_tx_hash \
  "$perps_entry_price_bps" \
  "$perps_entry_price_bps" \
  101
soraswap_expect_perps_next_id "$perps_position_id" >/dev/null
perps_open_payload_json="$(
  jq -cn \
    --arg market_id "1" \
    --arg size "$perps_size" \
    --arg margin "$perps_initial_collateral" \
    --arg requested_leverage_bps "$perps_requested_leverage_bps" \
    '{
      market_id: $market_id,
      size: $size,
      margin: $margin,
      requested_leverage_bps: $requested_leverage_bps
    }'
)"
perps_open_output=""
perps_open_status=0
set +e
perps_open_output="$(call_contract_and_wait "$config" "$perps_engine_contract" open_position "$perps_open_payload_json" 2>&1)"
perps_open_status=$?
set -e
if (( perps_open_status == 0 )); then
  perps_open_tx_hash="$perps_open_output"
else
  echo "local smoke perps open diagnostics:" >&2
  echo "  call output: $(soraswap_redact_sensitive_text "$perps_open_output")" >&2
  echo "  payload: $perps_open_payload_json" >&2
  echo "  user xor balance: $(asset_value_for_account_id "$config" "$xor_id" "$SORASWAP_AUTHORITY")" >&2
  echo "  user usdt balance: $(asset_value_for_account_id "$config" "$usdt_id" "$SORASWAP_AUTHORITY")" >&2
  echo "  user n3x balance: $(asset_value_for_account_id "$config" "$n3x_id" "$SORASWAP_AUTHORITY")" >&2
  echo "  perps subject usdt balance: $(asset_value_for_account_id "$config" "$usdt_id" "$perps_engine_contract_subject")" >&2
  echo "  perps engine config: $(contract_view_result_json "$(submit_contract_view "$config" "$perps_engine_contract" engine_config "$SORASWAP_SMOKE_GAS_LIMIT" null)")" >&2
  echo "  perps collateral pool: $(contract_view_result_json "$(submit_contract_view "$config" "$perps_engine_contract" collateral_pool_state "$SORASWAP_SMOKE_GAS_LIMIT" null)")" >&2
  echo "  perps market oracle: $(contract_view_result_json "$(submit_contract_view "$config" "$perps_engine_contract" market_oracle_state "$SORASWAP_SMOKE_GAS_LIMIT" '{"market_id":"1"}')")" >&2
  echo "  perps market state: $(contract_view_result_json "$(submit_contract_view "$config" "$perps_engine_contract" market_state "$SORASWAP_SMOKE_GAS_LIMIT" '{"market_id":"1"}')")" >&2
  exit 1
fi
soraswap_confirm_perps_open "$perps_position_id" "$perps_initial_collateral" "$perps_liquidation_position_id"
publish_perps_market_oracle \
  perps_funding_oracle_tx_hash \
  "$perps_funding_mark_price_bps" \
  "$perps_funding_index_price_bps" \
  102
perps_funding_tx_hash="$(call_contract_and_wait \
  "$config" \
  "$perps_engine_contract" \
  sync_funding \
  '{"market_id":"1"}')"
perps_add_margin_tx_hash="$(call_contract_and_wait "$config" "$perps_engine_contract" add_margin "$(
  jq -cn \
    --arg position_id "$perps_position_id" \
    --arg amount "$perps_add_collateral" \
    '{
      position_id: $position_id,
      amount: $amount
    }'
)")"
perps_position_after_add_view_json="$(soraswap_expect_perps_margin "$perps_position_id" "$perps_margin_after_add" after-add)"
publish_perps_market_oracle \
  perps_remove_oracle_tx_hash \
  "$perps_entry_price_bps" \
  "$perps_entry_price_bps" \
  103
perps_remove_margin_tx_hash="$(call_contract_and_wait "$config" "$perps_engine_contract" remove_margin "$(
  jq -cn \
    --arg position_id "$perps_position_id" \
    --arg amount "$perps_remove_collateral" \
    '{
      position_id: $position_id,
      amount: $amount
    }'
)")"
perps_position_after_remove_view_json="$(soraswap_expect_perps_margin "$perps_position_id" "$perps_margin_after_remove" after-remove)"
publish_perps_market_oracle \
  perps_close_oracle_tx_hash \
  "$perps_exit_mark_price_bps" \
  "$perps_exit_mark_price_bps" \
  104
perps_close_tx_hash="$(call_contract_and_wait "$config" "$perps_engine_contract" close_position "$(
  jq -cn \
    --arg position_id "$perps_position_id" \
    '{ position_id: $position_id }'
)")"
publish_perps_market_oracle \
  perps_liquidation_entry_oracle_tx_hash \
  "$perps_entry_price_bps" \
  "$perps_entry_price_bps" \
  170
soraswap_expect_perps_next_id "$perps_liquidation_position_id" >/dev/null
perps_liquidation_open_tx_hash="$(call_contract_and_wait "$config" "$perps_engine_contract" open_position "$(
  jq -cn \
    --arg market_id "1" \
    --arg size "$perps_size" \
    --arg margin "$perps_liquidation_collateral" \
    --arg requested_leverage_bps "$perps_liquidation_requested_leverage_bps" \
    '{
      market_id: $market_id,
      size: $size,
      margin: $margin,
      requested_leverage_bps: $requested_leverage_bps
    }'
)")"
soraswap_confirm_perps_open "$perps_liquidation_position_id" "$perps_liquidation_collateral" "$perps_next_position_id"
source "$SORASWAP_ROOT/scripts/smoke_perps_liquidation.sh"

source "$SORASWAP_ROOT/scripts/smoke_options.sh"

source "$SORASWAP_ROOT/scripts/smoke_cover.sh"

perps_engine_config_view_json="$(soraswap_expect_perps_next_id "$perps_next_position_id")"
perps_collateral_pool_view_json="$(submit_contract_view "$config" "$perps_engine_contract" collateral_pool_state "$SORASWAP_SMOKE_GAS_LIMIT")"
perps_market_oracle_view_json="$(submit_contract_view "$config" "$perps_engine_contract" market_oracle_state "$SORASWAP_SMOKE_GAS_LIMIT" '{"market_id":"1"}')"
perps_market_state_view_json="$(submit_contract_view "$config" "$perps_engine_contract" market_state "$SORASWAP_SMOKE_GAS_LIMIT" '{"market_id":"1"}')"
perps_market_risk_view_json="$(submit_contract_view "$config" "$perps_engine_contract" risk_state "$SORASWAP_SMOKE_GAS_LIMIT" '{"market_id":"1"}')"
perps_automation_view_json="$(submit_contract_view "$config" "$perps_engine_contract" automation_state "$SORASWAP_SMOKE_GAS_LIMIT")"
perps_position_state_view_json="$(submit_contract_view "$config" "$perps_engine_contract" position_state "$SORASWAP_SMOKE_GAS_LIMIT" "$(
  jq -cn --arg position_id "$perps_position_id" '{ position_id: $position_id }'
)")"
perps_liquidation_position_state_view_json="$(submit_contract_view "$config" "$perps_engine_contract" position_state "$SORASWAP_SMOKE_GAS_LIMIT" "$(
  jq -cn --arg position_id "$perps_liquidation_position_id" '{ position_id: $position_id }'
)")"
perps_liquidation_position_liquidation_view_json="$(submit_contract_view "$config" "$perps_engine_contract" position_liquidation_state "$SORASWAP_SMOKE_GAS_LIMIT" "$(
  jq -cn --arg position_id "$perps_liquidation_position_id" '{ position_id: $position_id }'
)")"
perps_liquidation_state_view_json="$(submit_contract_view "$config" "$perps_engine_contract" liquidation_state "$SORASWAP_SMOKE_GAS_LIMIT" '{"market_id":"1"}')"
options_factory_config_view_json="$(submit_contract_view "$config" "$options_factory_contract" factory_config "$SORASWAP_SMOKE_GAS_LIMIT")"
options_factory_treasury_view_json="$(submit_contract_view "$config" "$options_factory_contract" treasury_state "$SORASWAP_SMOKE_GAS_LIMIT")"
options_factory_shout_series_view_json="$(submit_contract_view "$config" "$options_factory_contract" series_state "$SORASWAP_SMOKE_GAS_LIMIT" '{"series_id":"1"}')"
options_factory_outperformance_series_view_json="$(submit_contract_view "$config" "$options_factory_contract" series_state "$SORASWAP_SMOKE_GAS_LIMIT" '{"series_id":"2"}')"
options_factory_automation_view_json="$(submit_contract_view "$config" "$options_factory_contract" automation_state "$SORASWAP_SMOKE_GAS_LIMIT")"
options_factory_shout_position_view_json="$(submit_contract_view "$config" "$options_factory_contract" position_state "$SORASWAP_SMOKE_GAS_LIMIT" "$(
  jq -cn --arg position_id "$options_shout_position_id" '{ position_id: $position_id }'
)")"
options_factory_outperformance_position_view_json="$(submit_contract_view "$config" "$options_factory_contract" position_state "$SORASWAP_SMOKE_GAS_LIMIT" "$(
  jq -cn --arg position_id "$options_outperformance_position_id" '{ position_id: $position_id }'
)")"
cover_manager_config_view_json="$(submit_contract_view "$config" "$cover_policy_manager_contract" manager_config "$SORASWAP_SMOKE_GAS_LIMIT")"
cover_automation_view_json="$(submit_contract_view "$config" "$cover_policy_manager_contract" automation_state "$SORASWAP_SMOKE_GAS_LIMIT")"

automation_wait_args=()
source "$SORASWAP_ROOT/scripts/smoke_automation.sh"
fi

source "$SORASWAP_ROOT/scripts/smoke_escrow.sh"
epoch_auction_native_close_evidence_json="$(soraswap_prove_epoch_auction_native_close "$config" "$batch_epoch_auction_contract" "$SORASWAP_SMOKE_GAS_LIMIT")"
epoch_auction_state_view_json="$(submit_contract_view "$config" "$batch_epoch_auction_contract" epoch_state "$SORASWAP_SMOKE_GAS_LIMIT")"
dlmm_range_governor_view_json="$(submit_contract_view "$config" "$dlmm_pool_contract" range_governor_state "$SORASWAP_SMOKE_GAS_LIMIT")"
if [[ "$smoke_scope" != "foundation" ]]; then
  twamm_trigger_state_view_json="$(submit_contract_view "$config" "$dlmm_hooks_manager_contract" twamm_trigger_state "$SORASWAP_SMOKE_GAS_LIMIT")"
  options_factory_lifecycle_view_json="$(submit_contract_view "$config" "$options_factory_contract" trigger_lifecycle_state "$SORASWAP_SMOKE_GAS_LIMIT")"
  cover_lifecycle_view_json="$(submit_contract_view "$config" "$cover_policy_manager_contract" trigger_lifecycle_state "$SORASWAP_SMOKE_GAS_LIMIT")"
  launchpad_lifecycle_view_json="$(submit_contract_view "$config" "$launchpad_sale_factory_contract" trigger_lifecycle_state "$SORASWAP_SMOKE_GAS_LIMIT")"
  vault_lifecycle_view_json="$(submit_contract_view "$config" "$vaults_manager_contract" trigger_lifecycle_state "$SORASWAP_SMOKE_GAS_LIMIT")"
  perps_lifecycle_view_json="$(submit_contract_view "$config" "$perps_engine_contract" trigger_lifecycle_state "$SORASWAP_SMOKE_GAS_LIMIT")"
fi

n3x_assert_view_json="$(submit_contract_view "$config" "$n3x_hub_contract" assert_initialized "$SORASWAP_SMOKE_GAS_LIMIT")"
n3x_mirror_view_json="$(submit_contract_view "$config" "$n3x_hub_contract" mirror_state "$SORASWAP_SMOKE_GAS_LIMIT")"
verify_n3x_smoke_state "$n3x_mirror_view_json" "$n3x_assert_view_json"
router_assert_view_json="$(submit_contract_view "$config" "$dlmm_router_contract" assert_router_config "$SORASWAP_SMOKE_GAS_LIMIT" "$(
  jq -cn \
    --arg default_fee_pips "$pool_fee_pips" \
    '{ default_fee_pips: $default_fee_pips }'
)")"
router_contract_binding_view_json="$(submit_contract_view "$config" "$dlmm_router_contract" contract_binding "$SORASWAP_SMOKE_GAS_LIMIT")"
router_execution_view_json="$(submit_contract_view "$config" "$dlmm_router_contract" execution_binding "$SORASWAP_SMOKE_GAS_LIMIT")"
router_mirror_view_json="$(submit_contract_view "$config" "$dlmm_router_contract" mirror_state "$SORASWAP_SMOKE_GAS_LIMIT")"
pool_mirror_view_json="$(submit_contract_view "$config" "$dlmm_pool_contract" mirror_state "$SORASWAP_SMOKE_GAS_LIMIT")"

if [[ "$smoke_scope" != "foundation" ]]; then
launchpad_mirror_view_json="$(submit_contract_view "$config" "$launchpad_sale_factory_contract" mirror_sale "$SORASWAP_SMOKE_GAS_LIMIT" "$(
  jq -cn \
    --arg sale "$sale_name" \
    '{ sale: $sale }'
)")"
launchpad_mirror_accounting_view_json="$(submit_contract_view "$config" "$launchpad_sale_factory_contract" mirror_sale_accounting "$SORASWAP_SMOKE_GAS_LIMIT" "$(
  jq -cn \
    --arg sale "$sale_name" \
    '{ sale: $sale }'
)")"
fi

n3x_mirror_view_json="$(soraswap_exact_numeric_view "$n3x_mirror_view_json")"
pool_mirror_view_json="$(soraswap_exact_numeric_view "$pool_mirror_view_json")"
decoded_state_ints='{}'
decoded_state_ints="$(jq -c '. + $add' \
  --argjson add "$(contract_view_result_object "$n3x_mirror_view_json" \
    soraswap_n3x_hub_initialized \
    soraswap_n3x_basket_usdt \
    soraswap_n3x_basket_usdc \
    soraswap_n3x_basket_kusd \
    soraswap_n3x_total_n3x \
    soraswap_n3x_mint_fee_bps \
    soraswap_n3x_redeem_fee_bps \
    soraswap_n3x_mint_fees_accrued \
    soraswap_n3x_redeem_fees_accrued \
    soraswap_n3x_target_usdt_bps \
    soraswap_n3x_target_usdc_bps \
    soraswap_n3x_target_kusd_bps)" \
  <<<"$decoded_state_ints")"
decoded_state_ints="$(jq -c '. + $add' \
  --argjson add "$(dlmm_router_mirror_state_object "$router_mirror_view_json")" \
  <<<"$decoded_state_ints")"
decoded_state_ints="$(jq -c '. + $add' \
  --argjson add "$(contract_view_result_object "$pool_mirror_view_json" \
    soraswap_dlmm_pool_initialized \
    soraswap_dlmm_pool_active_bin \
    soraswap_dlmm_pool_fee_pips \
    soraswap_dlmm_pool_bin_step \
    soraswap_dlmm_pool_reserve_base \
    soraswap_dlmm_pool_reserve_quote \
    soraswap_dlmm_pool_active_liquidity \
    soraswap_dlmm_pool_active_share_supply \
    soraswap_dlmm_pool_impact_cap_bps \
    soraswap_dlmm_pool_min_reserve_base \
    soraswap_dlmm_pool_min_reserve_quote \
    soraswap_dlmm_pool_max_bins_per_swap \
    soraswap_dlmm_pool_bin_liquidity_cap)" \
  <<<"$decoded_state_ints")"
if [[ "$smoke_scope" != "foundation" ]]; then
  decoded_state_ints="$(jq -c '. + $add' \
    --argjson add "$(contract_view_result_object "$launchpad_mirror_view_json" \
      soraswap_launchpad_sale_exists \
      soraswap_launchpad_raised \
      soraswap_launchpad_sold \
      soraswap_launchpad_closed \
      soraswap_launchpad_successful \
      soraswap_launchpad_seeded \
      soraswap_launchpad_seed_inventory \
      soraswap_launchpad_claim_inventory \
      soraswap_launchpad_claimed_supply \
      soraswap_launchpad_refunded_payment \
      soraswap_launchpad_seed_payment_used \
      soraswap_launchpad_seed_sale_used \
      soraswap_launchpad_seed_activation_shares)" \
    <<<"$decoded_state_ints")"
  decoded_state_ints="$(jq -c '. + $add' \
    --argjson add "$(contract_view_result_object "$launchpad_mirror_accounting_view_json" \
      soraswap_launchpad_accounting_raised \
      soraswap_launchpad_treasury_payment_released \
      soraswap_launchpad_accounting_refunded_payment \
      soraswap_launchpad_accounting_seed_payment_used)" \
    <<<"$decoded_state_ints")"
  decoded_state_ints="$(jq -c '. + $add' \
    --argjson add "$(contract_view_result_object "$launchpad_activation_view_json" \
      soraswap_launchpad_activation_seeded \
      soraswap_launchpad_activation_shares)" \
    <<<"$decoded_state_ints")"
  decoded_state_ints="$(jq -c '. + $add' \
    --argjson add "$(contract_view_result_object "$refund_allocation_mirror_view_json" \
      soraswap_launchpad_allocation_registered \
      soraswap_launchpad_allocation_payment_amount \
      soraswap_launchpad_allocation_sale_amount \
      soraswap_launchpad_allocation_claimed \
      soraswap_launchpad_allocation_refunded)" \
    <<<"$decoded_state_ints")"
  decoded_state_ints="$(jq -c '. + $add' --argjson add "$referral_decoded_json" <<<"$decoded_state_ints")"
  decoded_state_ints="$(jq -c '. + $add' \
    --argjson add "$(contract_view_result_object "$farm_mirror_view_json" \
      soraswap_farm_position_registered \
      soraswap_farm_stake \
      soraswap_farm_accrued \
      soraswap_farm_claimed \
      soraswap_farm_total_staked \
      soraswap_farm_reward_budget \
      soraswap_farm_reward_distributed \
      soraswap_farm_reward_rate)" \
    <<<"$decoded_state_ints")"
  decoded_state_ints="$(jq -c '. + $add' \
    --argjson add "$(contract_view_result_object "$job_mirror_view_json" \
      soraswap_automation_job_registered \
      soraswap_automation_executor_bound \
      soraswap_automation_job_payload_hash \
      soraswap_automation_job_status \
      soraswap_automation_retry_count \
      soraswap_automation_next_slot \
      soraswap_automation_cron_interval_slots \
      soraswap_automation_max_retries \
      soraswap_automation_retry_delay_slots \
      soraswap_automation_last_run_slot \
      soraswap_automation_run_count)" \
    <<<"$decoded_state_ints")"
fi

launchpad_expected_activation_value="$launchpad_activation_shares"
launchpad_seed_base=0
launchpad_seed_quote=0
if [[ "$smoke_scope" != foundation ]]; then
  launchpad_seed_base="$launchpad_seed_payment_amount"
  launchpad_seed_quote="$launchpad_seed_sale_amount"
fi
dlmm_expected="$(dlmm_smoke_forecast "$launchpad_seed_base" "$launchpad_seed_quote" "$launchpad_activation_shares")"
read -r expected_active_bin expected_swap_out expected_pool_reserve_base expected_pool_reserve_quote \
  expected_active_share_supply expected_active_liquidity <<<"$dlmm_expected"
if ! jq -e --arg bin "$expected_active_bin" --arg base "$expected_pool_reserve_base" \
    --arg quote "$expected_pool_reserve_quote" --arg value "$expected_active_liquidity" --arg supply "$expected_active_share_supply" \
    '.ok == true and .result[1] == $bin and .result[4:8] == [$base, $quote, $value, $supply]' \
    <<<"$pool_mirror_view_json" >/dev/null; then
  echo "DLMM mirror_state differs from the exact pre-swap reserve, fee and LP share calculation" >&2
  jq -c --arg expected "$dlmm_expected" '{expected: $expected, actual: .result}' <<<"$pool_mirror_view_json" >&2
  exit 1
fi

if [[ "$smoke_scope" == "foundation" ]]; then
farm_expected_accrued=0
farm_expected_stake=0
farm_expected_claim=0
farm_expected_total_staked=0
farm_expected_reward_budget=0
farm_expected_reward_distributed=0
farm_reward_rate_live=0
perps_expected_funding_sync=0
perps_expected_remove_payout=0
perps_expected_realized_pnl=0
perps_expected_close_payout=0
perps_liquidation_keeper_reward=0
perps_liquidation_owner_residual=0
perps_liquidation_realized_pnl=0
perps_liquidation_payouts=0
perps_collateral_pool_expected_json='null'
options_shout_settled_payout=0
options_outperformance_settled_payout=0
cover_expected_claim_payout=0
automation_expected_next_slot=0
automation_retry_run_slot=0
automation_cron_interval_slots=0
automation_expected_run_count=0
automation_schedule_json='null'
job_mirror_result_json='null'
twamm_start_slot='null'
fi

if [[ "$smoke_scope" != "foundation" ]]; then
options_factory_treasury_expected_json="$(soraswap_options_expected_treasury "$options_factory_treasury_before_result" \
  --writer-balances "$options_shout_free_before_renewal" "$options_shout_free_after_renewal" \
    "$options_outperformance_free_before_renewal" "$options_outperformance_free_after_renewal")"

cover_expected_claim_payout="$cover_payout_amount"
fi
if ! jq -e \
  --argjson expected_fee_pips "$pool_fee_pips" \
  --argjson expected_bin_step "$pool_bin_step" \
  --argjson expected_active_bin "$expected_active_bin" \
  --argjson expected_active_liquidity "$expected_active_liquidity" \
  --argjson expected_active_share_supply "$expected_active_share_supply" \
  --argjson expected_pool_reserve_base "$expected_pool_reserve_base" \
  --argjson expected_pool_reserve_quote "$expected_pool_reserve_quote" \
  --argjson expected_impact_cap_bps "$pool_impact_cap_bps" \
  --argjson expected_min_reserve_base "$pool_min_reserve_base" \
  --argjson expected_min_reserve_quote "$pool_min_reserve_quote" \
  --argjson expected_max_bins_per_swap "$pool_max_bins_per_swap" \
  --argjson expected_bin_liquidity_cap "$pool_bin_liquidity_cap" \
  '
    .soraswap_dlmm_pool_initialized == 1 and
    .soraswap_dlmm_pool_active_bin == $expected_active_bin and
    .soraswap_dlmm_pool_fee_pips == $expected_fee_pips and
    .soraswap_dlmm_pool_bin_step == $expected_bin_step and
    .soraswap_dlmm_pool_reserve_base >= $expected_min_reserve_base and
    .soraswap_dlmm_pool_reserve_quote >= $expected_min_reserve_quote and
    .soraswap_dlmm_pool_impact_cap_bps == $expected_impact_cap_bps and
    .soraswap_dlmm_pool_min_reserve_base == $expected_min_reserve_base and
    .soraswap_dlmm_pool_min_reserve_quote == $expected_min_reserve_quote and
    .soraswap_dlmm_pool_max_bins_per_swap == $expected_max_bins_per_swap and
    .soraswap_dlmm_pool_bin_liquidity_cap == $expected_bin_liquidity_cap and
    .soraswap_dlmm_router_initialized == 1 and
    .soraswap_dlmm_router_default_fee_pips == $expected_fee_pips and
    .soraswap_dlmm_router_paused == 0
  ' <<<"$decoded_state_ints" >/dev/null; then
  echo "local decoded contract state did not match expected post-smoke values" >&2
  jq '.' <<<"$decoded_state_ints" >&2
  exit 1
fi

assert_view_result_equals "dlmm router contract binding" "$router_contract_binding_view_json" '1'
assert_view_result_equals "dlmm router execution binding" "$router_execution_view_json" '1'

if [[ "$smoke_scope" != "foundation" ]]; then
soraswap_assert_launchpad_settlement
soraswap_assert_referral_settlement
if ! jq -e \
  --argjson expected_launchpad_payment "$launchpad_payment_amount" \
  --argjson expected_launchpad_sale "$launchpad_expected_sale" \
  --argjson expected_launchpad_claim_inventory "$launchpad_expected_remaining_inventory" \
  --argjson expected_launchpad_claimed_supply "$launchpad_expected_sale" \
  --argjson expected_launchpad_refunded_payment 0 \
  --argjson expected_launchpad_treasury_payment_released "$launchpad_expected_treasury" \
  --argjson expected_seed_payment_amount "$launchpad_seed_payment_amount" \
  --argjson expected_seed_sale_amount "$launchpad_seed_sale_amount" \
  --argjson expected_refund_payment_amount "$refund_payment_amount" \
  --argjson expected_refund_sale_amount "$launchpad_expected_refund_sale" \
  --argjson expected_referral_claim_threshold "$referral_claim_threshold" \
  --argjson expected_referral_direct_share_bps "$referral_direct_share_bps" \
  --argjson expected_referral_parent_share_bps "$referral_parent_share_bps" \
  --argjson expected_referral_member_total "$referral_expected_member_share" \
  --argjson expected_referral_parent_total "$referral_expected_parent_share" \
  --argjson expected_farm_accrued "$farm_expected_accrued" \
  --argjson expected_farm_stake "$farm_expected_stake" \
  --argjson expected_farm_claim "$farm_expected_claim" \
  --argjson expected_farm_total_staked "$farm_expected_total_staked" \
  --argjson expected_farm_reward_budget "$farm_expected_reward_budget" \
  --argjson expected_farm_reward_distributed "$farm_expected_reward_distributed" \
  --argjson expected_farm_reward_rate "$farm_reward_rate_live" \
  --argjson expected_automation_next_slot "$automation_expected_next_slot" \
  --argjson expected_automation_retry_run_slot "$automation_retry_run_slot" \
  --argjson expected_automation_max_retries "$automation_max_retries" \
  --argjson expected_automation_cron_interval_slots "$automation_cron_interval_slots" \
  --argjson expected_automation_retry_delay_slots "$automation_retry_delay_slots" \
  --argjson expected_automation_run_count "$automation_expected_run_count" \
  '
    .soraswap_launchpad_sale_exists == 1 and
    .soraswap_launchpad_raised == $expected_launchpad_payment and
    .soraswap_launchpad_sold == $expected_launchpad_sale and
    .soraswap_launchpad_closed == 1 and
    .soraswap_launchpad_successful == 1 and
    .soraswap_launchpad_seeded == 1 and
    .soraswap_launchpad_seed_inventory == 0 and
    .soraswap_launchpad_seed_payment_used == $expected_seed_payment_amount and
    .soraswap_launchpad_seed_sale_used == $expected_seed_sale_amount and
    .soraswap_launchpad_claim_inventory == $expected_launchpad_claim_inventory and
    .soraswap_launchpad_claimed_supply == $expected_launchpad_claimed_supply and
    .soraswap_launchpad_refunded_payment == $expected_launchpad_refunded_payment and
    .soraswap_launchpad_activation_seeded == 1 and
    .soraswap_launchpad_activation_shares > 0 and
    .soraswap_launchpad_seed_activation_shares == .soraswap_launchpad_activation_shares and
    .soraswap_launchpad_accounting_raised == $expected_launchpad_payment and
    .soraswap_launchpad_treasury_payment_released == $expected_launchpad_treasury_payment_released and
    .soraswap_launchpad_accounting_refunded_payment == $expected_launchpad_refunded_payment and
    .soraswap_launchpad_accounting_seed_payment_used == $expected_seed_payment_amount and
    .soraswap_launchpad_allocation_registered == 1 and
    .soraswap_launchpad_allocation_payment_amount == $expected_refund_payment_amount and
    .soraswap_launchpad_allocation_sale_amount == $expected_refund_sale_amount and
    .soraswap_launchpad_allocation_claimed == 0 and
    .soraswap_launchpad_allocation_refunded == 1 and
    .soraswap_referral_bound == 1 and
    .soraswap_referral_parent_bound == 1 and
    .soraswap_referral_claim_threshold == $expected_referral_claim_threshold and
    .soraswap_referral_direct_share_bps == $expected_referral_direct_share_bps and
    .soraswap_referral_parent_share_bps == $expected_referral_parent_share_bps and
    .soraswap_referral_accrued == 0 and
    .soraswap_referral_total_accrued == $expected_referral_member_total and
    .soraswap_referral_total_claimed == $expected_referral_member_total and
    .soraswap_referral_claim_count == 1 and
    .soraswap_referral_parent_accrued == 0 and
    .soraswap_referral_parent_total_accrued == $expected_referral_parent_total and
    .soraswap_referral_parent_total_claimed == $expected_referral_parent_total and
    .soraswap_referral_parent_claim_count == 1 and
    .soraswap_farm_position_registered == 1 and
    .soraswap_farm_stake == $expected_farm_stake and
    .soraswap_farm_total_staked == $expected_farm_total_staked and
    .soraswap_farm_reward_rate == $expected_farm_reward_rate and
    .soraswap_farm_claimed == $expected_farm_claim and
    .soraswap_farm_accrued == $expected_farm_accrued and
    .soraswap_farm_reward_budget == $expected_farm_reward_budget and
    .soraswap_farm_reward_distributed == $expected_farm_reward_distributed and
    .soraswap_automation_job_registered == 1 and
    .soraswap_automation_executor_bound == 1 and
    .soraswap_automation_job_payload_hash == 123456 and
    .soraswap_automation_job_status == 1 and
    .soraswap_automation_retry_count == 0 and
    .soraswap_automation_cron_interval_slots == $expected_automation_cron_interval_slots and
    .soraswap_automation_max_retries == $expected_automation_max_retries and
    .soraswap_automation_retry_delay_slots == $expected_automation_retry_delay_slots and
    .soraswap_automation_last_run_slot == $expected_automation_retry_run_slot and
    .soraswap_automation_next_slot == $expected_automation_next_slot and
    .soraswap_automation_run_count == $expected_automation_run_count
  ' <<<"$decoded_state_ints" >/dev/null; then
  echo "local decoded full-scope contract state did not match expected post-smoke values" >&2
  jq -n \
    --argjson actual "$decoded_state_ints" \
    --argjson expected_farm_stake "$farm_expected_stake" \
    --argjson expected_farm_claim "$farm_expected_claim" \
    --argjson expected_farm_accrued "$farm_expected_accrued" \
    --argjson expected_farm_reward_budget "$farm_expected_reward_budget" \
    --argjson expected_farm_reward_distributed "$farm_expected_reward_distributed" \
    --argjson expected_farm_total_staked "$farm_expected_total_staked" \
    --argjson expected_farm_reward_rate "$farm_reward_rate_live" \
    --argjson expected_automation_max_retries "$automation_max_retries" \
    --argjson expected_automation_cron_interval_slots "$automation_cron_interval_slots" \
    --argjson expected_automation_retry_delay_slots "$automation_retry_delay_slots" \
    --argjson expected_automation_run_count "$automation_expected_run_count" \
    --argjson expected_automation_retry_run_slot "$automation_retry_run_slot" \
    --argjson expected_automation_next_slot "$automation_expected_next_slot" \
    '{
      expected_invariants: {
        farm: {
          stake: $expected_farm_stake,
          total_staked: $expected_farm_total_staked,
          reward_rate: $expected_farm_reward_rate,
          claimed: $expected_farm_claim,
          accrued: $expected_farm_accrued,
          reward_budget: $expected_farm_reward_budget,
          distributed: $expected_farm_reward_distributed
        },
        automation: {
          max_retries: $expected_automation_max_retries,
          cron_interval_slots: $expected_automation_cron_interval_slots,
          retry_delay_slots: $expected_automation_retry_delay_slots,
          run_count: $expected_automation_run_count,
          last_run_slot: $expected_automation_retry_run_slot,
          next_slot: $expected_automation_next_slot
        }
      },
      actual: $actual
    }' >&2
  exit 1
fi

assert_view_result_equals \
  "perps collateral pool" \
  "$perps_collateral_pool_view_json" \
  "$perps_collateral_pool_expected_json"
assert_view_result_equals "perps market oracle" "$perps_market_oracle_view_json" "$(jq -cn \
  --argjson mark_price_bps "$perps_liquidation_stress_mark_price_bps" \
  --argjson oracle_slot "$perps_last_oracle_slot" \
  '[ $mark_price_bps, $mark_price_bps, 25, $oracle_slot, 174 ]')"
assert_view_result_equals "perps market state" "$perps_market_state_view_json" "$(jq -cn --argjson open_interest_cap "$perps_open_interest_cap" --argjson max_leverage_bps "$perps_max_leverage_bps" --argjson maintenance_margin_bps "$perps_maintenance_margin_bps" --argjson liquidation_fee_bps "$perps_liquidation_fee_bps" --argjson funding_bps "$perps_funding_bps" --argjson funding_interval_slots "$perps_funding_interval_slots" --argjson oracle_stale_slots "$perps_oracle_stale_slots" --argjson backlog_limit "$perps_backlog_limit" '[ 1, 1, 0, $open_interest_cap, $max_leverage_bps, $maintenance_margin_bps, $liquidation_fee_bps, $funding_bps, $funding_interval_slots, $oracle_stale_slots, 0, 0, $backlog_limit ]')"
assert_view_result_equals "perps risk state" "$perps_market_risk_view_json" "$(jq -cn --argjson open_interest_cap "$perps_open_interest_cap" '[ 0, $open_interest_cap, 0, 0, 0, 0, 0, 0 ]')"
assert_view_result_equals "perps automation" "$perps_automation_view_json" '[1,201,202,4,6,0,0]'
assert_view_result_equals "perps position state" "$perps_position_state_view_json" "$(soraswap_perps_expected_position_state 2 "$perps_entry_price_bps" "$perps_exit_mark_price_bps" 0 0 "$perps_expected_realized_pnl")"
assert_view_result_equals "perps recovery position state" "$perps_recovery_position_state_view_json" "$perps_recovery_expected_json"
assert_view_result_equals "perps recovery position liquidation state" "$perps_recovery_position_liquidation_view_json" '[0,0,0]'
assert_view_result_equals "perps liquidation position state" "$perps_liquidation_position_state_view_json" "$(soraswap_perps_expected_position_state 4 "$perps_entry_price_bps" "$perps_liquidation_stress_mark_price_bps" 0 0 "$perps_liquidation_realized_pnl")"
assert_view_result_equals "perps liquidation position liquidation state" "$perps_liquidation_position_liquidation_view_json" "$(jq -cn --argjson keeper_reward "$perps_liquidation_keeper_reward" --argjson owner_residual "$perps_liquidation_owner_residual" '[ 0, $keeper_reward, $owner_residual ]')"
assert_view_result_matches_any "perps liquidation state" "$perps_liquidation_state_view_json" '[[0,0,0,1,0,0,1],[0,0,0,0,0,0,0]]'
options_factory_outperformance_last_settlement_slot="$(contract_view_result_json "$options_factory_outperformance_series_view_json" | jq -er '.[9]')"
if ! soraswap_block_height_gte "$options_factory_outperformance_last_settlement_slot" "$options_outperformance_expiry_slot"; then
  echo "local smoke options factory outperformance settlement slot precedes expiry: settlement=$options_factory_outperformance_last_settlement_slot expiry=$options_outperformance_expiry_slot" >&2
  exit 1
fi
assert_view_result_equals "options factory config" "$options_factory_config_view_json" "$(jq -cn \
  --arg settlement_asset "$usdt_id" \
  --arg custody_account "$options_factory_contract_subject" \
  --arg oracle_account "$SORASWAP_ACTIVE_ORACLE_ACCOUNT" \
  --argjson next_position_id $(( options_outperformance_position_id + 1 )) \
  '[ $settlement_asset, $custody_account, $oracle_account, 0, $next_position_id, 213, 5, 8, 0 ]')"
soraswap_assert_options_result "treasury" "$options_factory_treasury_view_json" "$options_factory_treasury_expected_json"
assert_view_result_equals "options factory shout series" "$options_factory_shout_series_view_json" "$(jq -cn --argjson max_notional "$options_shout_max_notional" --argjson premium_bps "$options_shout_base_premium_bps" --argjson collateral_multiplier_bps "$options_collateral_multiplier_bps" --argjson pause_threshold_bps "$options_factory_pause_threshold_bps" --argjson bump_percent_bps "$options_factory_bump_percent_bps" '[ 1, 1, $max_notional, $premium_bps, $collateral_multiplier_bps, 0, 0, $pause_threshold_bps, $bump_percent_bps, 0 ]')"
assert_view_result_equals "options factory outperformance series" "$options_factory_outperformance_series_view_json" "$(jq -cn --argjson max_notional "$options_outperformance_max_notional" --argjson premium_bps "$options_outperformance_base_premium_bps" --argjson collateral_multiplier_bps "$options_collateral_multiplier_bps" --argjson pause_threshold_bps "$options_factory_pause_threshold_bps" --argjson bump_percent_bps "$options_factory_bump_percent_bps" --argjson last_settlement_slot "$options_factory_outperformance_last_settlement_slot" '[ 1, 2, $max_notional, $premium_bps, $collateral_multiplier_bps, 0, 0, $pause_threshold_bps, $bump_percent_bps, $last_settlement_slot ]')"
assert_view_result_equals "options factory automation" "$options_factory_automation_view_json" '[1,213,5,8,0,0,0]'
soraswap_assert_options_result "shout position" "$options_factory_shout_position_view_json" "$(jq -cn --args '$ARGS.positional' -- \
  1 1 1 "$options_shout_notional" "$options_shout_premium_paid" 0 2 "$options_shout_settled_payout" 1)"
soraswap_assert_options_result "outperformance position" "$options_factory_outperformance_position_view_json" "$(jq -cn --args '$ARGS.positional' -- \
  1 2 2 "$options_outperformance_notional" "$options_outperformance_premium_paid" 0 2 "$options_outperformance_settled_payout" 1)"
assert_view_result_equals "cover manager config" "$cover_manager_config_view_json" "$(jq -cn \
  --arg settlement_asset "$usdt_id" \
  --arg custody_account "$cover_policy_manager_contract_subject" \
  --arg oracle_account "$SORASWAP_ACTIVE_ORACLE_ACCOUNT" \
  --argjson required_observations "$cover_required_observations" \
  --argjson stale_slots "$cover_oracle_stale_slots" \
  '[ $settlement_asset, $custody_account, $oracle_account, 0, $required_observations, 301, 3, 10, $stale_slots ]')"
assert_view_result_equals "cover automation" "$cover_automation_view_json" '[1,301,3,10,0,0,0]'
fi

restore_local_smoke_periodic_triggers
trigger_registration_evidence_json="$(soraswap_collect_trigger_registration_evidence "$config")"
soraswap_assert_expected_triggers_registered "$trigger_registration_evidence_json"

report_dir="$SORASWAP_ROOT/deployments/local"
timestamp="$(env TZ=UTC date '+%Y%m%dT%H%M%SZ')"
latest_report="$report_dir/smoke.latest.json"
timestamped_report="$report_dir/smoke.${timestamp}.json"
if ! chain_fingerprint_json="$(current_chain_fingerprint_json "$config")"; then
  echo "local smoke failed to derive chain fingerprint from $(soraswap_display_path "$config"); run make local-up and rerun make smoke-local" >&2
  exit 1
fi
mkdir -p "$report_dir"

report_json="$(jq -n \
  --arg generated_at "$timestamp" \
  --arg authority "$SORASWAP_AUTHORITY" \
  --arg client_config "$(soraswap_display_path "$config")" \
  --argjson chain_fingerprint "$chain_fingerprint_json" \
  --arg smoke_scope "$smoke_scope" \
  --arg base_asset_alias "$SORASWAP_BASE_ASSET_ALIAS" \
  --arg xor_asset_id "$xor_id" \
  --arg usdt_asset_id "$usdt_id" \
  --argjson before_n3x "$before_n3x" \
  --argjson after_mint_n3x "$after_mint_n3x" \
  --argjson after_burn_n3x "$after_burn_n3x" \
  --argjson expected_swap_out "$expected_swap_out" \
  --argjson expected_active_bin "$expected_active_bin" \
  --argjson expected_active_liquidity "$expected_active_liquidity" \
  --argjson expected_active_share_supply "$expected_active_share_supply" \
  --argjson expected_pool_reserve_base "$expected_pool_reserve_base" \
  --argjson expected_pool_reserve_quote "$expected_pool_reserve_quote" \
  --argjson expected_launchpad_activation_value "$launchpad_expected_activation_value" \
  --argjson expected_referral_accrual "$referral_expected_accrual" \
  --argjson expected_referral_asset_scale "$referral_expected_asset_scale" \
  --argjson expected_referral_member_total "$referral_expected_member_share" \
  --argjson expected_referral_parent_total "$referral_expected_parent_share" \
  --argjson expected_farm_accrued "$farm_expected_accrued" \
  --argjson expected_farm_stake "$farm_expected_stake" \
  --argjson expected_farm_claim "$farm_expected_claim" \
  --argjson expected_perps_funding_sync "$perps_expected_funding_sync" \
  --argjson expected_perps_remove_payout "$perps_expected_remove_payout" \
  --argjson expected_perps_realized_pnl "$perps_expected_realized_pnl" \
  --argjson expected_perps_close_payout "$perps_expected_close_payout" \
  --argjson expected_perps_liquidation_keeper_reward "$perps_liquidation_keeper_reward" \
  --argjson expected_perps_liquidation_owner_residual "$perps_liquidation_owner_residual" \
  --argjson expected_perps_liquidation_realized_pnl "$perps_liquidation_realized_pnl" \
  --argjson expected_perps_liquidation_payout "$perps_liquidation_payouts" \
  --argjson expected_perps_collateral_pool "$perps_collateral_pool_expected_json" \
  --argjson expected_options_shout_payout "$options_shout_settled_payout" \
  --argjson expected_options_outperformance_payout "$options_outperformance_settled_payout" \
  --argjson expected_options_factory_treasury "$options_factory_treasury_expected_json" \
  --argjson expected_cover_claim_payout "$cover_expected_claim_payout" \
  --argjson expected_cover_reserve "$cover_reserve_expected_json" \
  --argjson expected_automation_next_slot "$automation_expected_next_slot" \
  --argjson expected_automation_retry_run_slot "$automation_retry_run_slot" \
  --argjson expected_automation_cron_interval_slots "$automation_cron_interval_slots" \
  --argjson expected_automation_run_count "$automation_expected_run_count" \
  --argjson expected_n3x_mint_fee "$n3x_expected_mint_fee" \
  --argjson expected_n3x_redeem_fees "$n3x_expected_redeem_fees" \
  --arg n3x_config_tx_hash "$n3x_config_tx_hash" \
  --arg mint_tx_hash "$mint_tx_hash" \
  --arg burn_tx_hash "$burn_tx_hash" \
  --arg dlmm_swap_tx_hash "$dlmm_swap_tx_hash" \
  --arg dlmm_collect_position_fees_tx_hash "$dlmm_collect_position_fees_tx_hash" \
  --arg dlmm_remove_position_tx_hash "$dlmm_remove_position_tx_hash" \
  --argjson launchpad_token_creation "$launchpad_token_creation_json" \
  --arg launchpad_tx_hash "$launchpad_tx_hash" \
  --arg launchpad_config_vesting_tx_hash "$launchpad_config_vesting_tx_hash" \
  --arg launchpad_close_tx_hash "$launchpad_close_tx_hash" \
  --arg launchpad_claim_inventory_tx_hash "$launchpad_claim_inventory_tx_hash" \
  --arg launchpad_claim_tx_hash "$launchpad_claim_tx_hash" \
  --arg launchpad_seed_inventory_tx_hash "$launchpad_seed_inventory_tx_hash" \
  --arg launchpad_configure_seed_tx_hash "$launchpad_configure_seed_tx_hash" \
  --arg launchpad_seed_liquidity_tx_hash "$launchpad_seed_liquidity_tx_hash" \
  --arg launchpad_finalize_activation_tx_hash "$launchpad_finalize_activation_tx_hash" \
  --arg referral_config_tx_hash "$referral_config_tx_hash" \
  --arg referral_tiers_tx_hash "$referral_tiers_tx_hash" \
  --arg referral_parent_bind_tx_hash "$referral_parent_bind_tx_hash" \
  --arg referral_bind_tx_hash "$referral_bind_tx_hash" \
  --arg referral_accrue_tx_hash "$referral_accrue_tx_hash" \
  --arg referral_claim_tx_hash "$referral_claim_tx_hash" \
  --arg referral_parent_claim_tx_hash "$referral_parent_claim_tx_hash" \
  --arg farm_config_tx_hash "$farm_config_tx_hash" \
  --arg farm_fund_tx_hash "$farm_fund_tx_hash" \
  --arg farm_stake_tx_hash "$farm_stake_tx_hash" \
  --arg farm_sync_claim_tx_hash "$farm_sync_claim_tx_hash" \
  --arg farm_claim_tx_hash "$farm_claim_tx_hash" \
  --arg farm_sync_unstake_tx_hash "$farm_sync_unstake_tx_hash" \
  --arg farm_unstake_tx_hash "$farm_unstake_tx_hash" \
  --arg perps_open_tx_hash "$perps_open_tx_hash" \
  --arg perps_funding_tx_hash "$perps_funding_tx_hash" \
  --arg perps_add_margin_tx_hash "$perps_add_margin_tx_hash" \
  --arg perps_remove_margin_tx_hash "$perps_remove_margin_tx_hash" \
  --arg perps_close_tx_hash "$perps_close_tx_hash" \
  --arg perps_liquidation_open_tx_hash "$perps_liquidation_open_tx_hash" \
  --arg perps_liquidation_queue_tx_hash "$perps_liquidation_queue_tx_hash" \
  --arg perps_liquidation_recover_tx_hash "$perps_liquidation_recover_tx_hash" \
  --arg perps_liquidation_requeue_tx_hash "$perps_liquidation_requeue_tx_hash" \
  --arg perps_liquidation_execute_tx_hash "$perps_liquidation_execute_tx_hash" \
  --arg perps_entry_oracle_tx_hash "$perps_entry_oracle_tx_hash" \
  --arg perps_funding_oracle_tx_hash "$perps_funding_oracle_tx_hash" \
  --arg perps_remove_oracle_tx_hash "$perps_remove_oracle_tx_hash" \
  --arg perps_close_oracle_tx_hash "$perps_close_oracle_tx_hash" \
  --arg perps_liquidation_entry_oracle_tx_hash "$perps_liquidation_entry_oracle_tx_hash" \
  --arg perps_liquidation_queue_oracle_tx_hash "$perps_liquidation_queue_oracle_tx_hash" \
  --arg perps_liquidation_recover_oracle_tx_hash "$perps_liquidation_recover_oracle_tx_hash" \
  --arg perps_liquidation_requeue_oracle_tx_hash "$perps_liquidation_requeue_oracle_tx_hash" \
  --arg perps_liquidation_execute_oracle_tx_hash "$perps_liquidation_execute_oracle_tx_hash" \
  --arg options_shout_renew_tx_hash "$options_shout_renew_tx_hash" \
  --arg options_shout_fund_tx_hash "$options_shout_fund_tx_hash" \
  --arg options_shout_buy_tx_hash "$options_shout_buy_tx_hash" \
  --arg options_shout_record_tx_hash "$options_shout_record_tx_hash" \
  --arg options_shout_final_mark_tx_hash "$options_shout_final_mark_tx_hash" \
  --arg options_shout_exercise_tx_hash "$options_shout_exercise_tx_hash" \
  --arg options_outperformance_renew_tx_hash "$options_outperformance_renew_tx_hash" \
  --arg options_outperformance_fund_tx_hash "$options_outperformance_fund_tx_hash" \
  --arg options_outperformance_buy_tx_hash "$options_outperformance_buy_tx_hash" \
  --arg options_outperformance_settle_tx_hash "$options_outperformance_settle_tx_hash" \
  --arg options_outperformance_exercise_tx_hash "$options_outperformance_exercise_tx_hash" \
  --arg cover_reserve_topup_tx_hash "$cover_reserve_topup_tx_hash" \
  --arg cover_register_tx_hash "$cover_register_tx_hash" \
  --arg cover_arm_tx_hash "$cover_arm_tx_hash" \
  --argjson cover_trigger_hashes "$cover_trigger_hashes" \
  --argjson cover_schedule "$cover_schedule_json" \
  --argjson cover_reserve_before "$cover_reserve_before_result" \
  --arg cover_claim_tx_hash "$cover_claim_tx_hash" \
  --arg job_enqueue_tx_hash "$job_enqueue_tx_hash" \
  --arg job_config_tx_hash "$job_config_tx_hash" \
  --arg job_assign_executor_tx_hash "$job_assign_executor_tx_hash" \
  --arg job_cron_tx_hash "$job_cron_tx_hash" \
  --arg job_dispatch_tx_hash "$job_dispatch_tx_hash" \
  --arg job_pause_tx_hash "$job_pause_tx_hash" \
  --arg job_resume_tx_hash "$job_resume_tx_hash" \
  --arg job_retry_tx_hash "$job_retry_tx_hash" \
  --arg job_retry_dispatch_tx_hash "$job_retry_dispatch_tx_hash" \
  --arg job_complete_tx_hash "$job_complete_tx_hash" \
  --arg refund_sale_init_tx_hash "$refund_sale_init_tx_hash" \
  --arg refund_sale_config_tx_hash "$refund_sale_config_tx_hash" \
  --arg refund_sale_contribute_tx_hash "$refund_sale_contribute_tx_hash" \
  --arg refund_sale_close_tx_hash "$refund_sale_close_tx_hash" \
  --arg refund_sale_refund_tx_hash "$refund_sale_refund_tx_hash" \
  --arg intent_open_tx_hash "$intent_open_tx_hash" \
  --arg intent_fill_tx_hash "$intent_fill_tx_hash" \
  --arg intent_replay_rejection "$intent_replay_rejection" \
  --arg vault_share_asset_rejection "$vault_share_asset_rejection" \
  --arg vault_share_mint_rejection "$vault_share_mint_rejection" \
  --arg vault_deposit_tx_hash "$vault_deposit_tx_hash" \
  --arg vault_request_redeem_tx_hash "$vault_request_redeem_tx_hash" \
  --arg vault_claim_redeem_tx_hash "$vault_claim_redeem_tx_hash" \
  --arg operator_register_tx_hash "$operator_register_tx_hash" \
  --arg operator_bond_tx_hash "$operator_bond_tx_hash" \
  --arg operator_heartbeat_tx_hash "$operator_heartbeat_tx_hash" \
  --arg operator_accrue_fees_tx_hash "$operator_accrue_fees_tx_hash" \
  --arg operator_claim_fees_tx_hash "$operator_claim_fees_tx_hash" \
  --arg operator_unbonded_rejection "$operator_unbonded_rejection" \
  --arg margin_register_market_tx_hash "$margin_register_market_tx_hash" \
  --arg margin_deposit_collateral_tx_hash "$margin_deposit_collateral_tx_hash" \
  --arg margin_approve_exposure_tx_hash "$margin_approve_exposure_tx_hash" \
  --arg margin_lock_exposure_tx_hash "$margin_lock_exposure_tx_hash" \
  --arg margin_liquidate_account_tx_hash "$margin_liquidate_account_tx_hash" \
  --arg margin_unhealthy_withdraw_rejection "$margin_unhealthy_withdraw_rejection" \
  --arg rwa_issue_lot_tx_hash "$rwa_issue_lot_tx_hash" \
  --arg rwa_report_nav_tx_hash "$rwa_report_nav_tx_hash" \
  --arg rwa_request_redemption_tx_hash "$rwa_request_redemption_tx_hash" \
  --arg rwa_settle_redemption_tx_hash "$rwa_settle_redemption_tx_hash" \
  --arg rwa_duplicate_issue_rejection "$rwa_duplicate_issue_rejection" \
  --arg dlmm_disable_hook_tx_hash "$dlmm_disable_hook_tx_hash" \
  --arg dlmm_configure_hook_tx_hash "$dlmm_configure_hook_tx_hash" \
  --arg dlmm_place_limit_order_tx_hash "$dlmm_place_limit_order_tx_hash" \
  --arg dlmm_schedule_twamm_tx_hash "$dlmm_schedule_twamm_tx_hash" \
  --arg dlmm_record_execution_tx_hash "$dlmm_record_execution_tx_hash" \
  --arg dlmm_disabled_hook_rejection "$dlmm_disabled_hook_rejection" \
  --arg conditional_escrow_open_tx_hash "$conditional_escrow_open_tx_hash" \
  --arg conditional_escrow_execute_tx_hash "$conditional_escrow_execute_tx_hash" \
  --argjson trigger_registration_evidence "$trigger_registration_evidence_json" \
  --argjson conditional_escrow_completion "$conditional_escrow_completion_json" \
  --argjson epoch_auction_native_close_evidence "$epoch_auction_native_close_evidence_json" \
  --argjson n3x_roundtrip "$n3x_roundtrip_json" \
  --argjson n3x_quote_result "$(soraswap_numeric_scalar_json "$n3x_quote_view_json")" \
  --argjson redeem_quote_result "$(soraswap_numeric_scalar_json "$redeem_quote_view_json")" \
  --argjson router_bin_quote_result "$(contract_view_result_json "$router_bin_quote_view_json")" \
  --argjson n3x_assert_result "$(soraswap_numeric_scalar_json "$n3x_assert_view_json")" \
  --argjson n3x_mirror_result "$(soraswap_numeric_tuple_json "$n3x_mirror_view_json")" \
  --argjson router_assert_result "$(contract_view_result_json "$router_assert_view_json")" \
  --argjson router_contract_binding_result "$(contract_view_result_json "$router_contract_binding_view_json")" \
  --argjson router_execution_result "$(contract_view_result_json "$router_execution_view_json")" \
  --argjson router_mirror_result "$(contract_view_result_json "$router_mirror_view_json")" \
  --argjson pool_mirror_result "$(contract_view_result_json "$pool_mirror_view_json")" \
  --argjson launchpad_mirror_result "$(contract_view_result_json "$launchpad_mirror_view_json")" \
  --argjson launchpad_mirror_accounting_result "$(contract_view_result_json "$launchpad_mirror_accounting_view_json")" \
  --argjson launchpad_activation_result "$(contract_view_result_json "$launchpad_activation_view_json")" \
  --argjson refund_allocation_mirror_result "$(contract_view_result_json "$refund_allocation_mirror_view_json")" \
  --argjson referral_mirror_result "$(soraswap_numeric_tuple_json "$referral_mirror_view_json")" \
  --argjson farm_forecast_inputs "$farm_forecast_inputs_json" \
  --argjson farm_mirror_result "$(soraswap_numeric_tuple_json "$farm_mirror_view_json")" \
  --argjson perps_engine_config_result "$(contract_view_result_json "$perps_engine_config_view_json")" \
  --argjson perps_funding_balance_before_result "$(soraswap_numeric_tuple_json "$perps_funding_balance_before_view_json")" \
  --argjson perps_funding_balance_result "$(soraswap_numeric_tuple_json "$perps_funding_balance_view_json")" \
  --argjson perps_position_after_add_result "$(soraswap_numeric_tuple_json "$perps_position_after_add_view_json")" \
  --argjson perps_position_after_remove_result "$(soraswap_numeric_tuple_json "$perps_position_after_remove_view_json")" \
  --argjson perps_collateral_pool_before_result "$(contract_view_result_json "$perps_collateral_pool_before_view_json")" \
  --argjson perps_collateral_pool_result "$(contract_view_result_json "$perps_collateral_pool_view_json")" \
  --argjson perps_market_oracle_result "$(contract_view_result_json "$perps_market_oracle_view_json")" \
  --argjson perps_market_state_result "$(contract_view_result_json "$perps_market_state_view_json")" \
  --argjson perps_market_risk_result "$(contract_view_result_json "$perps_market_risk_view_json")" \
  --argjson perps_automation_result "$(contract_view_result_json "$perps_automation_view_json")" \
  --argjson perps_position_state_result "$(contract_view_result_json "$perps_position_state_view_json")" \
  --argjson perps_recovery_position_state_result "$(contract_view_result_json "$perps_recovery_position_state_view_json")" \
  --argjson perps_recovery_position_liquidation_result "$(contract_view_result_json "$perps_recovery_position_liquidation_view_json")" \
  --argjson perps_liquidation_position_state_result "$(contract_view_result_json "$perps_liquidation_position_state_view_json")" \
  --argjson perps_liquidation_position_liquidation_result "$(contract_view_result_json "$perps_liquidation_position_liquidation_view_json")" \
  --argjson perps_liquidation_queue_state_result "$(contract_view_result_json "$perps_liquidation_queue_state_view_json")" \
  --argjson perps_liquidation_recovery_state_result "$(contract_view_result_json "$perps_liquidation_recovery_state_view_json")" \
  --argjson perps_liquidation_requeue_state_result "$(contract_view_result_json "$perps_liquidation_requeue_state_view_json")" \
  --argjson perps_liquidation_execute_state_result "$(contract_view_result_json "$perps_liquidation_execute_state_view_json")" \
  --argjson perps_liquidation_state_result "$(contract_view_result_json "$perps_liquidation_state_view_json")" \
  --argjson options_factory_config_result "$(contract_view_result_json "$options_factory_config_view_json")" \
  --argjson options_factory_treasury_result "$(soraswap_numeric_tuple_json "$options_factory_treasury_view_json")" \
  --argjson options_factory_shout_series_result "$(contract_view_result_json "$options_factory_shout_series_view_json")" \
  --argjson options_factory_outperformance_series_result "$(contract_view_result_json "$options_factory_outperformance_series_view_json")" \
  --argjson options_factory_automation_result "$(contract_view_result_json "$options_factory_automation_view_json")" \
  --argjson options_factory_shout_position_result "$(soraswap_numeric_tuple_json "$options_factory_shout_position_view_json")" \
  --argjson options_factory_outperformance_position_result "$(soraswap_numeric_tuple_json "$options_factory_outperformance_position_view_json")" \
  --argjson cover_manager_config_result "$(contract_view_result_json "$cover_manager_config_view_json")" \
  --argjson cover_reserve_result "$(soraswap_numeric_tuple_json "$cover_reserve_view_json")" \
  --argjson cover_automation_result "$(contract_view_result_json "$cover_automation_view_json")" \
  --argjson cover_policy_result "$(soraswap_numeric_tuple_json "$cover_policy_view_json")" \
  --argjson job_mirror_result "$job_mirror_result_json" \
  --argjson automation_schedule "${automation_schedule_json:-null}" \
  --argjson intent_state_result "$(contract_view_result_json "$intent_state_view_json")" \
  --argjson vault_redemption "$vault_redemption_json" \
  --argjson vault_state_result "$(soraswap_numeric_tuple_json "$vault_state_view_json")" \
  --argjson vault_state_before_result "$(soraswap_numeric_tuple_json "$vault_state_before_view_json")" \
  --argjson vault_pending_assets_result "$(soraswap_numeric_scalar_json "$vault_pending_assets_view_json")" \
  --argjson operator_state_result "$(contract_view_result_json "$operator_state_view_json")" \
  --argjson margin_proof "$margin_proof_json" \
  --argjson margin_account_health_result "$(contract_view_result_json "$margin_account_health_view_json")" \
  --argjson rwa_market_state_result "$(contract_view_result_json "$rwa_market_state_view_json")" \
  --argjson rwa_redemption_terms_result "$(contract_view_result_json "$rwa_redemption_terms_view_json")" \
  --argjson rwa_redemption_state_result "$(contract_view_result_json "$rwa_redemption_state_view_json")" \
  --argjson dlmm_hook_quote_result "$(contract_view_result_json "$dlmm_hook_quote_view_json")" \
  --argjson twamm_start_slot "${twamm_start_slot:-null}" \
  --argjson twamm_order_state_result "$(contract_view_result_json "$twamm_order_state_view_json")" \
  --argjson epoch_auction_state_result "$(soraswap_numeric_tuple_json "$epoch_auction_state_view_json")" \
  --argjson dlmm_range_governor_result "$(contract_view_result_json "$dlmm_range_governor_view_json")" \
  --argjson twamm_trigger_state_result "$(contract_view_result_json "$twamm_trigger_state_view_json")" \
  --argjson options_factory_lifecycle_result "$(contract_view_result_json "$options_factory_lifecycle_view_json")" \
  --argjson cover_lifecycle_result "$(contract_view_result_json "$cover_lifecycle_view_json")" \
  --argjson launchpad_lifecycle_result "$(contract_view_result_json "$launchpad_lifecycle_view_json")" \
  --argjson vault_lifecycle_result "$(contract_view_result_json "$vault_lifecycle_view_json")" \
  --argjson perps_lifecycle_result "$(contract_view_result_json "$perps_lifecycle_view_json")" \
  --argjson conditional_escrow_state_result "$(contract_view_result_json "$conditional_escrow_state_view_json")" \
  --argjson decoded_state_ints "$decoded_state_ints" \
  '
    def nullable_tx:
      if . == "" then null else . end;

    {
    generated_at: $generated_at,
    status: "completed",
    environment: "local",
    authority: $authority,
    client_config: $client_config,
    chain_fingerprint: $chain_fingerprint,
    smoke_scope: $smoke_scope,
    base_asset_alias: $base_asset_alias,
    xor_asset_id: $xor_asset_id,
    usdt_asset_id: $usdt_asset_id,
    balances: {
      n3x_before: $before_n3x,
      n3x_after_mint: $after_mint_n3x,
      n3x_after_burn: $after_burn_n3x
    },
    expectations: {
      expected_swap_out: $expected_swap_out,
      expected_active_bin: $expected_active_bin,
      expected_active_liquidity: $expected_active_liquidity,
      expected_active_share_supply: $expected_active_share_supply,
      expected_pool_reserve_base: $expected_pool_reserve_base,
      expected_pool_reserve_quote: $expected_pool_reserve_quote,
      expected_launchpad_activation_value: $expected_launchpad_activation_value,
      expected_referral_accrual: $expected_referral_accrual,
      expected_referral_asset_scale: $expected_referral_asset_scale,
      expected_referral_member_total: $expected_referral_member_total,
      expected_referral_parent_total: $expected_referral_parent_total,
      expected_farm_accrued: $expected_farm_accrued,
      expected_farm_stake: $expected_farm_stake,
      expected_farm_claim: $expected_farm_claim,
      expected_perps_funding_sync: $expected_perps_funding_sync,
      expected_perps_remove_payout: $expected_perps_remove_payout,
      expected_perps_realized_pnl: $expected_perps_realized_pnl,
      expected_perps_close_payout: $expected_perps_close_payout,
      expected_perps_liquidation_keeper_reward: $expected_perps_liquidation_keeper_reward,
      expected_perps_liquidation_owner_residual: $expected_perps_liquidation_owner_residual,
      expected_perps_liquidation_realized_pnl: $expected_perps_liquidation_realized_pnl,
      expected_perps_liquidation_payout: $expected_perps_liquidation_payout,
      expected_perps_collateral_pool: $expected_perps_collateral_pool,
      expected_options_shout_payout: $expected_options_shout_payout,
      expected_options_outperformance_payout: $expected_options_outperformance_payout,
      expected_options_factory_treasury: ($expected_options_factory_treasury | if . == null then null else map(tonumber) end),
      expected_cover_claim_payout: $expected_cover_claim_payout,
      expected_cover_reserve: $expected_cover_reserve,
      expected_automation_next_slot: $expected_automation_next_slot,
      expected_automation_retry_run_slot: $expected_automation_retry_run_slot,
      expected_automation_cron_interval_slots: $expected_automation_cron_interval_slots,
      expected_automation_run_count: $expected_automation_run_count,
      expected_n3x_mint_fee: $expected_n3x_mint_fee,
      expected_n3x_redeem_fees: $expected_n3x_redeem_fees,
      expected_intent_state: $intent_state_result,
      expected_vault_state: $vault_state_result,
      expected_operator_state: $operator_state_result,
      expected_margin_account_health: $margin_account_health_result,
      expected_rwa_market_state: $rwa_market_state_result,
      twamm_start_slot: $twamm_start_slot,
      expected_dlmm_hook_quote: $dlmm_hook_quote_result
    },
    tx_hashes: ({
      n3x_init_only_config: ($n3x_config_tx_hash | nullable_tx),
      n3x_deposit_and_mint: ($mint_tx_hash | nullable_tx),
      n3x_burn_and_redeem: ($burn_tx_hash | nullable_tx),
      dlmm_router_route_swap: ($dlmm_swap_tx_hash | nullable_tx),
      dlmm_pool_collect_position_fees: ($dlmm_collect_position_fees_tx_hash | nullable_tx),
      dlmm_pool_remove_position_liquidity: ($dlmm_remove_position_tx_hash | nullable_tx),
      launchpad_create_token_sale: ($launchpad_token_creation.transaction_hash | nullable_tx),
      launchpad_contribute: ($launchpad_tx_hash | nullable_tx),
      launchpad_init_only_vesting: ($launchpad_config_vesting_tx_hash | nullable_tx),
      launchpad_close: ($launchpad_close_tx_hash | nullable_tx),
      launchpad_deposit_claim_inventory: ($launchpad_claim_inventory_tx_hash | nullable_tx),
      launchpad_claim_allocation: ($launchpad_claim_tx_hash | nullable_tx),
      launchpad_deposit_seed_inventory: ($launchpad_seed_inventory_tx_hash | nullable_tx),
      launchpad_configure_seed_liquidity: ($launchpad_configure_seed_tx_hash | nullable_tx),
      launchpad_seed_liquidity: ($launchpad_seed_liquidity_tx_hash | nullable_tx),
      launchpad_finalize_activation: ($launchpad_finalize_activation_tx_hash | nullable_tx),
      launchpad_refund_sale_init: ($refund_sale_init_tx_hash | nullable_tx),
      launchpad_refund_sale_init_only_config: ($refund_sale_config_tx_hash | nullable_tx),
      launchpad_refund_sale_contribute: ($refund_sale_contribute_tx_hash | nullable_tx),
      launchpad_refund_sale_close: ($refund_sale_close_tx_hash | nullable_tx),
      launchpad_refund_allocation: ($refund_sale_refund_tx_hash | nullable_tx),
      referral_init_only_config: ($referral_config_tx_hash | nullable_tx),
      referral_init_only_tiers: ($referral_tiers_tx_hash | nullable_tx),
      referral_bind_parent: ($referral_parent_bind_tx_hash | nullable_tx),
      referral_bind: ($referral_bind_tx_hash | nullable_tx),
      referral_accrue: ($referral_accrue_tx_hash | nullable_tx),
      referral_claim: ($referral_claim_tx_hash | nullable_tx),
      referral_parent_claim: ($referral_parent_claim_tx_hash | nullable_tx),
      farms_init_only_config: ($farm_config_tx_hash | nullable_tx),
      farms_fund_rewards: ($farm_fund_tx_hash | nullable_tx),
      farms_stake: ($farm_stake_tx_hash | nullable_tx),
      farms_sync_claim_slot: ($farm_sync_claim_tx_hash | nullable_tx),
      farms_claim: ($farm_claim_tx_hash | nullable_tx),
      farms_sync_unstake_slot: ($farm_sync_unstake_tx_hash | nullable_tx),
      farms_unstake: ($farm_unstake_tx_hash | nullable_tx),
      perps_open_position: ($perps_open_tx_hash | nullable_tx),
      perps_sync_funding: ($perps_funding_tx_hash | nullable_tx),
      perps_add_margin: ($perps_add_margin_tx_hash | nullable_tx),
      perps_remove_margin: ($perps_remove_margin_tx_hash | nullable_tx),
      perps_close_position: ($perps_close_tx_hash | nullable_tx),
      perps_open_liquidation_position: ($perps_liquidation_open_tx_hash | nullable_tx),
      perps_liquidation_queue_pass: ($perps_liquidation_queue_tx_hash | nullable_tx),
      perps_liquidation_recovery_pass: ($perps_liquidation_recover_tx_hash | nullable_tx),
      perps_liquidation_requeue_pass: ($perps_liquidation_requeue_tx_hash | nullable_tx),
      perps_liquidation_execute_pass: ($perps_liquidation_execute_tx_hash | nullable_tx),
      perps_publish_entry_oracle: ($perps_entry_oracle_tx_hash | nullable_tx),
      perps_publish_funding_oracle: ($perps_funding_oracle_tx_hash | nullable_tx),
      perps_publish_remove_oracle: ($perps_remove_oracle_tx_hash | nullable_tx),
      perps_publish_close_oracle: ($perps_close_oracle_tx_hash | nullable_tx),
      perps_publish_liquidation_entry_oracle: ($perps_liquidation_entry_oracle_tx_hash | nullable_tx),
      perps_publish_liquidation_queue_oracle: ($perps_liquidation_queue_oracle_tx_hash | nullable_tx),
      perps_publish_liquidation_recovery_oracle: ($perps_liquidation_recover_oracle_tx_hash | nullable_tx),
      perps_publish_liquidation_requeue_oracle: ($perps_liquidation_requeue_oracle_tx_hash | nullable_tx),
      perps_publish_liquidation_execute_oracle: ($perps_liquidation_execute_oracle_tx_hash | nullable_tx),
      options_renew_shout: ($options_shout_renew_tx_hash | nullable_tx),
      options_fund_shout_collateral: ($options_shout_fund_tx_hash | nullable_tx),
      options_buy_shout: ($options_shout_buy_tx_hash | nullable_tx),
      options_publish_shout_mark: ($options_shout_record_tx_hash | nullable_tx),
      options_publish_shout_final_mark: ($options_shout_final_mark_tx_hash | nullable_tx),
      options_exercise_shout: ($options_shout_exercise_tx_hash | nullable_tx),
      options_renew_outperformance: ($options_outperformance_renew_tx_hash | nullable_tx),
      options_fund_outperformance_collateral: ($options_outperformance_fund_tx_hash | nullable_tx),
      options_buy_outperformance: ($options_outperformance_buy_tx_hash | nullable_tx),
      options_settle_outperformance_series: ($options_outperformance_settle_tx_hash | nullable_tx),
      options_exercise_outperformance: ($options_outperformance_exercise_tx_hash | nullable_tx),
      cover_fund_reserve: ($cover_reserve_topup_tx_hash | nullable_tx),
      cover_register_policy: ($cover_register_tx_hash | nullable_tx),
      cover_arm: ($cover_arm_tx_hash | nullable_tx),
      cover_route_claim: ($cover_claim_tx_hash | nullable_tx),
      automation_enqueue: ($job_enqueue_tx_hash | nullable_tx),
      automation_configure: ($job_config_tx_hash | nullable_tx),
      automation_assign_executor: ($job_assign_executor_tx_hash | nullable_tx),
      automation_configure_cron: ($job_cron_tx_hash | nullable_tx),
      automation_dispatch: ($job_dispatch_tx_hash | nullable_tx),
      automation_pause: ($job_pause_tx_hash | nullable_tx),
      automation_resume: ($job_resume_tx_hash | nullable_tx),
      automation_retry: ($job_retry_tx_hash | nullable_tx),
      automation_retry_dispatch: ($job_retry_dispatch_tx_hash | nullable_tx),
      automation_complete_run: ($job_complete_tx_hash | nullable_tx),
      intent_open: ($intent_open_tx_hash | nullable_tx),
      intent_fill: ($intent_fill_tx_hash | nullable_tx),
      vault_deposit: ($vault_deposit_tx_hash | nullable_tx),
      vault_request_redeem: ($vault_request_redeem_tx_hash | nullable_tx),
      vault_claim_redeem: ($vault_claim_redeem_tx_hash | nullable_tx),
      operator_register: ($operator_register_tx_hash | nullable_tx),
      operator_bond: ($operator_bond_tx_hash | nullable_tx),
      operator_heartbeat: ($operator_heartbeat_tx_hash | nullable_tx),
      operator_accrue_fees: ($operator_accrue_fees_tx_hash | nullable_tx),
      operator_claim_fees: ($operator_claim_fees_tx_hash | nullable_tx),
      margin_register_market: ($margin_register_market_tx_hash | nullable_tx),
      margin_deposit_collateral: ($margin_deposit_collateral_tx_hash | nullable_tx),
      margin_approve_exposure: ($margin_approve_exposure_tx_hash | nullable_tx),
      margin_lock_exposure: ($margin_lock_exposure_tx_hash | nullable_tx),
      margin_liquidate_account: ($margin_liquidate_account_tx_hash | nullable_tx),
      rwa_issue_lot: ($rwa_issue_lot_tx_hash | nullable_tx),
      rwa_report_nav: ($rwa_report_nav_tx_hash | nullable_tx),
      rwa_request_redemption: ($rwa_request_redemption_tx_hash | nullable_tx),
      rwa_settle_redemption: ($rwa_settle_redemption_tx_hash | nullable_tx),
      dlmm_disable_hook: ($dlmm_disable_hook_tx_hash | nullable_tx),
      dlmm_configure_hook: ($dlmm_configure_hook_tx_hash | nullable_tx),
      dlmm_place_limit_order: ($dlmm_place_limit_order_tx_hash | nullable_tx),
      dlmm_schedule_twamm: ($dlmm_schedule_twamm_tx_hash | nullable_tx),
      dlmm_record_hook_execution: ($dlmm_record_execution_tx_hash | nullable_tx),
      conditional_escrow_open: ($conditional_escrow_open_tx_hash | nullable_tx),
      conditional_escrow_execute_trigger: ($conditional_escrow_execute_tx_hash | nullable_tx)
    } + $cover_trigger_hashes),
    trigger_evidence: ($trigger_registration_evidence + {
      completions: {
        conditional_escrow_execute: $conditional_escrow_completion
      },
      epoch_auction_native_close: $epoch_auction_native_close_evidence
    }),
    rejection_evidence: {
      intent_replay: $intent_replay_rejection,
      unregistered_operator: $operator_unbonded_rejection,
      unhealthy_margin_withdraw: $margin_unhealthy_withdraw_rejection,
      vault_share_asset_already_bound: $vault_share_asset_rejection,
      vault_share_asset_is_underlying: $vault_share_mint_rejection,
      duplicate_rwa_issue: $rwa_duplicate_issue_rejection,
      disabled_dlmm_hook: $dlmm_disabled_hook_rejection
    },
    view_results: {
      n3x_quote_mint: $n3x_quote_result,
      n3x_roundtrip: $n3x_roundtrip,
      n3x_quote_redeem: $redeem_quote_result,
      dlmm_router_quote_bin: $router_bin_quote_result,
      n3x_assert_initialized: $n3x_assert_result,
      n3x_mirror_state: $n3x_mirror_result,
      dlmm_router_assert_config: $router_assert_result,
      dlmm_router_contract_binding: $router_contract_binding_result,
      dlmm_router_execution_binding: $router_execution_result,
      dlmm_router_mirror_state: $router_mirror_result,
      dlmm_pool_mirror_state: $pool_mirror_result,
      launchpad_token_creation: $launchpad_token_creation,
      launchpad_mirror_sale: $launchpad_mirror_result,
      launchpad_mirror_sale_accounting: $launchpad_mirror_accounting_result,
      launchpad_activation_state: $launchpad_activation_result,
      launchpad_mirror_refund_allocation: $refund_allocation_mirror_result,
      referral_mirror_member: $referral_mirror_result,
      farm_forecast_inputs: $farm_forecast_inputs,
      farms_mirror_position: $farm_mirror_result,
      perps_engine_config: $perps_engine_config_result,
      perps_funding_balance_before: $perps_funding_balance_before_result,
      perps_funding_balance: $perps_funding_balance_result,
      perps_position_after_add: $perps_position_after_add_result,
      perps_position_after_remove: $perps_position_after_remove_result,
      perps_collateral_pool_before: $perps_collateral_pool_before_result,
      perps_collateral_pool: $perps_collateral_pool_result,
      perps_market_oracle: $perps_market_oracle_result,
      perps_market_state: $perps_market_state_result,
      perps_market_risk: $perps_market_risk_result,
      perps_automation_state: $perps_automation_result,
      perps_position_state: $perps_position_state_result,
      perps_recovery_position_state: $perps_recovery_position_state_result,
      perps_recovery_position_liquidation_state: $perps_recovery_position_liquidation_result,
      perps_liquidation_position_state: $perps_liquidation_position_state_result,
      perps_liquidation_position_liquidation_state: $perps_liquidation_position_liquidation_result,
      perps_liquidation_queue_state: $perps_liquidation_queue_state_result,
      perps_liquidation_recovery_state: $perps_liquidation_recovery_state_result,
      perps_liquidation_requeue_state: $perps_liquidation_requeue_state_result,
      perps_liquidation_execute_state: $perps_liquidation_execute_state_result,
      perps_liquidation_state: $perps_liquidation_state_result,
      options_factory_config: $options_factory_config_result,
      options_factory_treasury: $options_factory_treasury_result,
      options_factory_shout_series: $options_factory_shout_series_result,
      options_factory_outperformance_series: $options_factory_outperformance_series_result,
      options_factory_automation: $options_factory_automation_result,
      options_factory_shout_position: $options_factory_shout_position_result,
      options_factory_outperformance_position: $options_factory_outperformance_position_result,
      cover_manager_config: $cover_manager_config_result,
      cover_reserve: $cover_reserve_result,
      cover_automation_state: $cover_automation_result,
      cover_schedule: $cover_schedule,
      cover_reserve_before: ($cover_reserve_before | if . == null then null else map(tonumber) end),
      cover_policy_state: $cover_policy_result,
      automation_mirror_job: $job_mirror_result,
      automation_schedule: $automation_schedule,
      intent_state: $intent_state_result,
      vault_state: $vault_state_result,
      vault_redemption: $vault_redemption,
      vault_state_before: $vault_state_before_result,
      vault_pending_assets: $vault_pending_assets_result,
      operator_state: $operator_state_result,
      margin_market_state: $margin_proof.market,
      margin_exposure_approval: $margin_proof.approval,
      margin_locked_health: $margin_proof.locked,
      margin_account_health: $margin_account_health_result,
      rwa_market_state: $rwa_market_state_result,
      rwa_redemption_terms: $rwa_redemption_terms_result,
      rwa_redemption_state: $rwa_redemption_state_result,
      dlmm_hook_quote: $dlmm_hook_quote_result,
      twamm_order_state: $twamm_order_state_result,
      epoch_auction_state: $epoch_auction_state_result,
      dlmm_range_governor: $dlmm_range_governor_result,
      twamm_trigger_state: $twamm_trigger_state_result,
      options_factory_lifecycle: $options_factory_lifecycle_result,
      cover_lifecycle: $cover_lifecycle_result,
      launchpad_lifecycle: $launchpad_lifecycle_result,
      vault_lifecycle: $vault_lifecycle_result,
      perps_lifecycle: $perps_lifecycle_result,
      conditional_escrow_state: $conditional_escrow_state_result
    },
    decoded_state_ints: $decoded_state_ints
  }')"

soraswap_write_json_report_pair "$report_json" "$latest_report" "$timestamped_report"

print_smoke_tx "n3x config" "$n3x_config_tx_hash"
echo "local smoke n3x quote result: $(contract_view_result_json "$n3x_quote_view_json")"
print_smoke_tx "mint" "$mint_tx_hash"
echo "local smoke n3x redeem quote result: $(contract_view_result_json "$redeem_quote_view_json")"
print_smoke_tx "burn" "$burn_tx_hash"
echo "local smoke router bin quote result: $(contract_view_result_json "$router_bin_quote_view_json")"
print_smoke_tx "dlmm swap" "$dlmm_swap_tx_hash"
print_smoke_tx "dlmm collect-fees" "$dlmm_collect_position_fees_tx_hash"
print_smoke_tx "dlmm remove-position" "$dlmm_remove_position_tx_hash"
print_smoke_tx "launchpad" "$launchpad_tx_hash"
print_smoke_tx "launchpad vesting-config" "$launchpad_config_vesting_tx_hash"
print_smoke_tx "launchpad close" "$launchpad_close_tx_hash"
print_smoke_tx "launchpad claim-inventory" "$launchpad_claim_inventory_tx_hash"
print_smoke_tx "launchpad claim" "$launchpad_claim_tx_hash"
print_smoke_tx "launchpad seed-inventory" "$launchpad_seed_inventory_tx_hash"
print_smoke_tx "launchpad configure-seed" "$launchpad_configure_seed_tx_hash"
print_smoke_tx "launchpad seed-liquidity" "$launchpad_seed_liquidity_tx_hash"
print_smoke_tx "launchpad finalize-activation" "$launchpad_finalize_activation_tx_hash"
echo "local smoke launchpad activation result: $(contract_view_result_json "$launchpad_activation_view_json")"
print_smoke_tx "refund-sale init" "$refund_sale_init_tx_hash"
print_smoke_tx "refund-sale config" "$refund_sale_config_tx_hash"
print_smoke_tx "refund-sale contribute" "$refund_sale_contribute_tx_hash"
print_smoke_tx "refund-sale close" "$refund_sale_close_tx_hash"
print_smoke_tx "refund allocation" "$refund_sale_refund_tx_hash"
print_smoke_tx "referral config" "$referral_config_tx_hash"
print_smoke_tx "referral tiers" "$referral_tiers_tx_hash"
print_smoke_tx "referral parent-bind" "$referral_parent_bind_tx_hash"
print_smoke_tx "referral bind" "$referral_bind_tx_hash"
print_smoke_tx "referral accrue" "$referral_accrue_tx_hash"
print_smoke_tx "referral claim" "$referral_claim_tx_hash"
print_smoke_tx "referral parent-claim" "$referral_parent_claim_tx_hash"
echo "local smoke referral mirror result: $(soraswap_numeric_tuple_json "$referral_mirror_view_json")"
print_smoke_tx "farm config" "$farm_config_tx_hash"
print_smoke_tx "farm fund" "$farm_fund_tx_hash"
print_smoke_tx "farm stake" "$farm_stake_tx_hash"
print_smoke_tx "farm sync-claim-slot" "$farm_sync_claim_tx_hash"
print_smoke_tx "farm claim" "$farm_claim_tx_hash"
print_smoke_tx "farm sync-unstake-slot" "$farm_sync_unstake_tx_hash"
print_smoke_tx "farm unstake" "$farm_unstake_tx_hash"
echo "local smoke farm mirror result: $(contract_view_result_json "$farm_mirror_view_json")"
print_smoke_tx "perps open-position" "$perps_open_tx_hash"
print_smoke_tx "perps sync-funding" "$perps_funding_tx_hash"
print_smoke_tx "perps add-margin" "$perps_add_margin_tx_hash"
print_smoke_tx "perps remove-margin" "$perps_remove_margin_tx_hash"
print_smoke_tx "perps close-position" "$perps_close_tx_hash"
print_smoke_tx "perps open-liquidation-position" "$perps_liquidation_open_tx_hash"
print_smoke_tx "perps liquidation-queue-pass" "$perps_liquidation_queue_tx_hash"
print_smoke_tx "perps liquidation-recovery-pass" "$perps_liquidation_recover_tx_hash"
print_smoke_tx "perps liquidation-requeue-pass" "$perps_liquidation_requeue_tx_hash"
print_smoke_tx "perps liquidation-execute-pass" "$perps_liquidation_execute_tx_hash"
print_smoke_tx "perps publish-entry-oracle" "$perps_entry_oracle_tx_hash"
print_smoke_tx "perps publish-funding-oracle" "$perps_funding_oracle_tx_hash"
print_smoke_tx "perps publish-remove-oracle" "$perps_remove_oracle_tx_hash"
print_smoke_tx "perps publish-close-oracle" "$perps_close_oracle_tx_hash"
print_smoke_tx "perps publish-liquidation-entry-oracle" "$perps_liquidation_entry_oracle_tx_hash"
print_smoke_tx "perps publish-liquidation-queue-oracle" "$perps_liquidation_queue_oracle_tx_hash"
print_smoke_tx "perps publish-liquidation-recovery-oracle" "$perps_liquidation_recover_oracle_tx_hash"
print_smoke_tx "perps publish-liquidation-requeue-oracle" "$perps_liquidation_requeue_oracle_tx_hash"
print_smoke_tx "perps publish-liquidation-execute-oracle" "$perps_liquidation_execute_oracle_tx_hash"
echo "local smoke perps engine config: $(contract_view_result_json "$perps_engine_config_view_json")"
echo "local smoke perps collateral pool: $(contract_view_result_json "$perps_collateral_pool_view_json")"
echo "local smoke perps market oracle: $(contract_view_result_json "$perps_market_oracle_view_json")"
echo "local smoke perps market state: $(contract_view_result_json "$perps_market_state_view_json")"
echo "local smoke perps market risk: $(contract_view_result_json "$perps_market_risk_view_json")"
echo "local smoke perps automation state: $(contract_view_result_json "$perps_automation_view_json")"
echo "local smoke perps position state: $(contract_view_result_json "$perps_position_state_view_json")"
echo "local smoke perps recovery position state: $(contract_view_result_json "$perps_recovery_position_state_view_json")"
echo "local smoke perps recovery position liquidation state: $(contract_view_result_json "$perps_recovery_position_liquidation_view_json")"
echo "local smoke perps liquidation position state: $(contract_view_result_json "$perps_liquidation_position_state_view_json")"
echo "local smoke perps liquidation position liquidation state: $(contract_view_result_json "$perps_liquidation_position_liquidation_view_json")"
echo "local smoke perps liquidation state: $(contract_view_result_json "$perps_liquidation_state_view_json")"
echo "local smoke options factory config: $(contract_view_result_json "$options_factory_config_view_json")"
echo "local smoke options factory treasury: $(soraswap_numeric_tuple_json "$options_factory_treasury_view_json")"
echo "local smoke options factory shout series: $(contract_view_result_json "$options_factory_shout_series_view_json")"
echo "local smoke options factory outperformance series: $(contract_view_result_json "$options_factory_outperformance_series_view_json")"
print_smoke_tx "options fund-shout-collateral" "$options_shout_fund_tx_hash"
print_smoke_tx "options buy-shout" "$options_shout_buy_tx_hash"
print_smoke_tx "options publish-shout-mark" "$options_shout_record_tx_hash"
print_smoke_tx "options publish-shout-final-mark" "$options_shout_final_mark_tx_hash"
print_smoke_tx "options exercise-shout" "$options_shout_exercise_tx_hash"
print_smoke_tx "options fund-outperformance-collateral" "$options_outperformance_fund_tx_hash"
print_smoke_tx "options buy-outperformance" "$options_outperformance_buy_tx_hash"
print_smoke_tx "options settle-outperformance" "$options_outperformance_settle_tx_hash"
print_smoke_tx "options exercise-outperformance" "$options_outperformance_exercise_tx_hash"
echo "local smoke options factory shout position: $(soraswap_numeric_tuple_json "$options_factory_shout_position_view_json")"
echo "local smoke options factory outperformance position: $(soraswap_numeric_tuple_json "$options_factory_outperformance_position_view_json")"
print_smoke_tx "cover fund-reserve" "$cover_reserve_topup_tx_hash"
print_smoke_tx "cover register-policy" "$cover_register_tx_hash"
print_smoke_tx "cover arm" "$cover_arm_tx_hash"
jq -r 'to_entries[] | select(.value != null) | "local smoke committed \(.key) tx: \(.value)"' <<<"$cover_trigger_hashes"
print_smoke_tx "cover claim" "$cover_claim_tx_hash"
echo "local smoke cover manager config: $(contract_view_result_json "$cover_manager_config_view_json")"
echo "local smoke cover reserve: $(soraswap_numeric_tuple_json "$cover_reserve_view_json")"
echo "local smoke cover automation state: $(contract_view_result_json "$cover_automation_view_json")"
echo "local smoke cover policy state: $(soraswap_numeric_tuple_json "$cover_policy_view_json")"
print_smoke_tx "automation enqueue" "$job_enqueue_tx_hash"
print_smoke_tx "automation config" "$job_config_tx_hash"
print_smoke_tx "automation assign-executor" "$job_assign_executor_tx_hash"
print_smoke_tx "automation cron" "$job_cron_tx_hash"
print_smoke_tx "automation dispatch" "$job_dispatch_tx_hash"
print_smoke_tx "automation pause" "$job_pause_tx_hash"
print_smoke_tx "automation resume" "$job_resume_tx_hash"
print_smoke_tx "automation retry" "$job_retry_tx_hash"
print_smoke_tx "automation retry-dispatch" "$job_retry_dispatch_tx_hash"
print_smoke_tx "automation complete-run" "$job_complete_tx_hash"
echo "local smoke automation mirror result: $(contract_view_result_json "$job_mirror_view_json")"
print_smoke_tx "intent open" "$intent_open_tx_hash"
print_smoke_tx "intent fill" "$intent_fill_tx_hash"
echo "local smoke intent state: $(contract_view_result_json "$intent_state_view_json")"
print_smoke_tx "vault deposit" "$vault_deposit_tx_hash"
print_smoke_tx "vault request-redeem" "$vault_request_redeem_tx_hash"
print_smoke_tx "vault claim-redeem" "$vault_claim_redeem_tx_hash"
echo "local smoke vault state: $(contract_view_result_json "$vault_state_view_json")"
echo "local smoke vault pending assets: $(contract_view_result_json "$vault_pending_assets_view_json")"
print_smoke_tx "operator register" "$operator_register_tx_hash"
print_smoke_tx "operator bond" "$operator_bond_tx_hash"
print_smoke_tx "operator heartbeat" "$operator_heartbeat_tx_hash"
print_smoke_tx "operator accrue-fees" "$operator_accrue_fees_tx_hash"
print_smoke_tx "operator claim-fees" "$operator_claim_fees_tx_hash"
echo "local smoke operator state: $(contract_view_result_json "$operator_state_view_json")"
print_smoke_tx "margin register-market" "$margin_register_market_tx_hash"
print_smoke_tx "margin deposit-collateral" "$margin_deposit_collateral_tx_hash"
print_smoke_tx "margin approve-exposure" "$margin_approve_exposure_tx_hash"
print_smoke_tx "margin lock-exposure" "$margin_lock_exposure_tx_hash"
print_smoke_tx "margin liquidate" "$margin_liquidate_account_tx_hash"
echo "local smoke margin account health: $(contract_view_result_json "$margin_account_health_view_json")"
print_smoke_tx "rwa issue-lot" "$rwa_issue_lot_tx_hash"
print_smoke_tx "rwa report-nav" "$rwa_report_nav_tx_hash"
print_smoke_tx "rwa request-redemption" "$rwa_request_redemption_tx_hash"
print_smoke_tx "rwa settle-redemption" "$rwa_settle_redemption_tx_hash"
echo "local smoke rwa market state: $(contract_view_result_json "$rwa_market_state_view_json")"
print_smoke_tx "dlmm hook configure" "$dlmm_configure_hook_tx_hash"
print_smoke_tx "dlmm hook limit-order" "$dlmm_place_limit_order_tx_hash"
print_smoke_tx "dlmm hook twamm" "$dlmm_schedule_twamm_tx_hash"
print_smoke_tx "dlmm hook execution" "$dlmm_record_execution_tx_hash"
echo "local smoke dlmm hook quote: $(contract_view_result_json "$dlmm_hook_quote_view_json")"
echo "local smoke dlmm twamm order state: $(contract_view_result_json "$twamm_order_state_view_json")"
print_smoke_tx "conditional-escrow open" "$conditional_escrow_open_tx_hash"
print_smoke_tx "conditional-escrow execute-trigger" "$conditional_escrow_execute_tx_hash"
echo "local smoke epoch auction state: $(soraswap_numeric_tuple_json "$epoch_auction_state_view_json")"
echo "local smoke dlmm range governor: $(contract_view_result_json "$dlmm_range_governor_view_json")"
echo "local smoke twamm trigger state: $(contract_view_result_json "$twamm_trigger_state_view_json")"
echo "local smoke conditional escrow state: $(contract_view_result_json "$conditional_escrow_state_view_json")"
echo "local smoke decoded state ints: $(jq -c '.decoded_state_ints' <<<"$report_json")"
echo "local smoke report: $(soraswap_display_path "$timestamped_report")"
