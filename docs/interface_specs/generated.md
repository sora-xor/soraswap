# Contract Interface Schema

Manifest: `./iroha.contracts.toml`

## n3x.n3x_hub

- Manifest: `./artifacts/compiled/n3x/n3x_hub.manifest.json`
- Public entries: `14`
- State keys: `22`

### main

- Kind: `view`
- Return: `quantity`
- Sample payload:

```json
{}
```

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "kusd_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "mint_fee_bps": "0",
  "n3x_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "redeem_fee_bps": "0",
  "target_kusd_bps": "0",
  "target_usdc_bps": "0",
  "target_usdt_bps": "0",
  "usdc_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "usdt_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "vault_account": "<account-address>"
}
```

### quote_mint

- Kind: `view`
- Return: `quantity`
- Sample payload:

```json
{
  "kusd_in": "0",
  "usdc_in": "0",
  "usdt_in": "0"
}
```

### quote_redeem

- Kind: `view`
- Return: `quantity`
- Sample payload:

```json
{
  "n3x_amount": "0"
}
```

### quote_redemption_assets

- Kind: `view`
- Return: `(quantity, quantity, quantity)`
- Sample payload:

```json
{
  "n3x_amount": "0"
}
```

### assert_initialized

- Kind: `view`
- Return: `quantity`
- Sample payload:

```json
{}
```

### target_tolerance_bps

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### hub_config

- Kind: `view`
- Return: `(AssetDefinitionId, AssetDefinitionId, AssetDefinitionId, AssetDefinitionId, AccountId, int, int, int, int, int)`
- Sample payload:

```json
{}
```

### mirror_state

- Kind: `view`
- Return: `(int, quantity, quantity, quantity, quantity, int, int, quantity, quantity, int, int, int)`
- Sample payload:

```json
{}
```

### fee_reserve_state

- Kind: `view`
- Return: `(quantity, quantity, quantity, quantity, quantity)`
- Sample payload:

```json
{}
```

### deposit_and_mint

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "kusd_in": "0",
  "usdc_in": "0",
  "usdt_in": "0"
}
```

### burn_and_redeem

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "n3x_amount": "0"
}
```

### set_target_tolerance_bps

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "tolerance_bps": "0"
}
```

### claim_fees

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "recipient": "<account-address>"
}
```

## dlmm.dlmm_pool

- Manifest: `./artifacts/compiled/dlmm/dlmm_pool.manifest.json`
- Public entries: `29`
- State keys: `36`

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "active_bin": "0",
  "base_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "bin_liquidity_cap": "0",
  "bin_step": "0",
  "fee_pips": "0",
  "impact_cap_bps": "0",
  "launchpad_executor": "<account-address>",
  "max_bins_per_swap": "0",
  "min_reserve_base": "0",
  "min_reserve_quote": "0",
  "quote_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "vault_account": "<account-address>"
}
```

### execution_account

- Kind: `view`
- Return: `AccountId`
- Sample payload:

```json
{}
```

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### add_position_liquidity

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "base_amount": "0",
  "bin_id": "0",
  "min_shares_out": "0",
  "position_id": "sample",
  "quote_amount": "0"
}
```

### seed_bin

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "base_amount": "0",
  "bin_id": "0",
  "position_id": "sample",
  "quote_amount": "0"
}
```

### seed_launchpad_liquidity

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "amount_in": "0",
  "min_out": "0"
}
```

### remove_position_liquidity

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "position_id": "sample",
  "shares": "0"
}
```

### collect_position_fees

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "position_id": "sample"
}
```

### swap_exact_in

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "amount_in": "0",
  "input_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "min_out": "0"
}
```

### swap_exact_in_base

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "amount_in": "0",
  "min_out": "0"
}
```

### swap_exact_in_quote

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "amount_in": "0",
  "min_out": "0"
}
```

### quote_exact_in

- Kind: `view`
- Return: `quantity`
- Sample payload:

```json
{
  "amount_in": "0",
  "input_is_base": "0",
  "min_out": "0",
  "require_full_fill": false
}
```

### renounce_admin

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### configure_range_governor

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "cadence_slots": "0",
  "enabled": "0",
  "max_active_bin_drift": "0",
  "max_fee_pips": "0",
  "target_active_bin": "0"
}
```

### native_range_governor_tick

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### mirror_state

- Kind: `view`
- Return: `(int, int, int, int, quantity, quantity, quantity, quantity, int, quantity, quantity, int, quantity)`
- Sample payload:

```json
{}
```

### pool_config

- Kind: `view`
- Return: `(AssetDefinitionId, AssetDefinitionId, AccountId, int, int, int)`
- Sample payload:

```json
{}
```

### configured_base_asset

- Kind: `view`
- Return: `AssetDefinitionId`
- Sample payload:

```json
{}
```

### configured_quote_asset

- Kind: `view`
- Return: `AssetDefinitionId`
- Sample payload:

```json
{}
```

### configured_vault_account

- Kind: `view`
- Return: `AccountId`
- Sample payload:

```json
{}
```

### launchpad_binding

- Kind: `view`
- Return: `(AccountId, int)`
- Sample payload:

```json
{}
```

### custody_account

- Kind: `view`
- Return: `AccountId`
- Sample payload:

```json
{}
```

### risk_config

- Kind: `view`
- Return: `(int, quantity, quantity, int, quantity)`
- Sample payload:

```json
{}
```

### mirror_bin

- Kind: `view`
- Return: `(quantity, quantity, quantity, decimal, decimal, quantity, quantity)`
- Sample payload:

```json
{
  "bin_id": "0"
}
```

### mirror_bin_index

- Kind: `view`
- Return: `(int, int, int, int)`
- Sample payload:

```json
{
  "bin_id": "0"
}
```

### mirror_position

- Kind: `view`
- Return: `(int, int, quantity, decimal, decimal, quantity, quantity)`
- Sample payload:

```json
{
  "position_id": "sample"
}
```

### quote_position_fees

- Kind: `view`
- Return: `(quantity, quantity)`
- Sample payload:

```json
{
  "position_id": "sample"
}
```

### range_governor_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int, int)`
- Sample payload:

```json
{}
```

### admin_state

- Kind: `view`
- Return: `(AccountId, int)`
- Sample payload:

```json
{}
```

## dlmm.dlmm_router

- Manifest: `./artifacts/compiled/dlmm/dlmm_router.manifest.json`
- Public entries: `19`
- State keys: `16`

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "base_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "default_fee_pips": "0",
  "guardian": "<account-address>",
  "pool_contract": "0x",
  "quote_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw"
}
```

### execution_account

- Kind: `view`
- Return: `AccountId`
- Sample payload:

```json
{}
```

### set_nested_transfer_permission

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "enabled": false,
  "transfer_permission": {}
}
```

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### set_paused

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "paused": "0"
}
```

### assert_router_config

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{
  "default_fee_pips": "0"
}
```

### router_config

- Kind: `view`
- Return: `(AssetDefinitionId, AssetDefinitionId, int, AccountId, bytes, int)`
- Sample payload:

```json
{}
```

### router_assets

- Kind: `view`
- Return: `(AssetDefinitionId, AssetDefinitionId)`
- Sample payload:

```json
{}
```

### mirror_state

- Kind: `view`
- Return: `(int, int, int)`
- Sample payload:

```json
{}
```

### execution_binding

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### contract_binding

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### swap_history_head

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### mirror_swap_history

- Kind: `view`
- Return: `(AccountId, int, quantity, quantity, quantity, int)`
- Sample payload:

```json
{
  "record_id": "0"
}
```

### quote_direct

- Kind: `view`
- Return: `quantity`
- Sample payload:

```json
{
  "amount_in": "0",
  "input_is_base": "0",
  "min_out": "0"
}
```

### quote_bin

- Kind: `view`
- Return: `quantity`
- Sample payload:

```json
{
  "amount_in": "0",
  "bin_id": "0",
  "bin_liquidity_cap": "0",
  "bin_step": "0",
  "fee_pips": "0",
  "input_is_base": "0",
  "min_reserve_base": "0",
  "min_reserve_quote": "0",
  "reserve_base": "0",
  "reserve_quote": "0"
}
```

### select_best_quote

- Kind: `view`
- Return: `quantity`
- Sample payload:

```json
{
  "direct_out": "0",
  "via_base_out": "0"
}
```

### route_swap

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "amount_in": "0",
  "input_is_base": "0",
  "min_out": "0"
}
```

### route_exact_in_base

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "amount_in": "0",
  "min_out": "0"
}
```

### route_exact_in_quote

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "amount_in": "0",
  "min_out": "0"
}
```

## batch_amm.epoch_auction

- Manifest: `./artifacts/compiled/batch_amm/epoch_auction.manifest.json`
- Public entries: `13`
- State keys: `50`

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "base_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "custody_account": "<account-address>",
  "guardian": "<account-address>",
  "quote_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw"
}
```

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### enter_paused

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### exit_paused

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### configure_epoch

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "end_slot": "0",
  "epoch_id": "0",
  "lower_tick": "0",
  "max_orders": "0",
  "start_slot": "0",
  "tick_step": "0",
  "upper_tick": "0"
}
```

### submit_order

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0",
  "limit_tick": "0",
  "order_id": "sample",
  "side": "0"
}
```

### cancel_order

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "order_id": "sample"
}
```

### close_epoch

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### native_epoch_auction_close

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### settle_order

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "order_id": "sample"
}
```

### epoch_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int, int, int, quantity, int)`
- Sample payload:

```json
{}
```

### auction_config

- Kind: `view`
- Return: `(int, int, int)`
- Sample payload:

```json
{}
```

### order_state

- Kind: `view`
- Return: `(int, int, int, quantity, int, int, quantity, quantity, quantity)`
- Sample payload:

```json
{
  "order_id": "sample"
}
```

## launchpad.liquidity_executor

- Manifest: `./artifacts/compiled/launchpad/liquidity_executor.manifest.json`
- Public entries: `9`
- State keys: `14`

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "base_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "guardian": "<account-address>",
  "pool_contract": "0x",
  "quote_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "sale_factory_account": "<account-address>"
}
```

### execution_account

- Kind: `view`
- Return: `AccountId`
- Sample payload:

```json
{}
```

### set_nested_transfer_permission

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "enabled": false,
  "transfer_permission": {}
}
```

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### set_paused

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "paused": "0"
}
```

### executor_config

- Kind: `view`
- Return: `(bytes, AssetDefinitionId, AssetDefinitionId, AccountId, AccountId, AccountId, AccountId, int)`
- Sample payload:

```json
{}
```

### seed_count

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### liquidity_state

- Kind: `view`
- Return: `(int, quantity, quantity, quantity, int)`
- Sample payload:

```json
{}
```

### seed_liquidity

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "amount_in": "0",
  "min_out": "0"
}
```

## launchpad.sale_factory

- Manifest: `./artifacts/compiled/launchpad/sale_factory.manifest.json`
- Public entries: `32`
- State keys: `53`

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "executor_contract": "0x",
  "guardian": "<account-address>"
}
```

### set_nested_transfer_permission

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "enabled": false,
  "transfer_permission": {}
}
```

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### enter_withdrawal_only

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### exit_withdrawal_only

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### set_seed_grace_slots

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "slots": "0"
}
```

### set_max_sale_duration_slots

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "slots": "0"
}
```

### configure_trigger_lifecycle

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "cadence_slots": "0",
  "enabled": "0",
  "max_items_per_tick": "0"
}
```

### init_sale

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "claim_end_slot": "0",
  "claim_start_slot": "0",
  "hard_cap": "0",
  "payment_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "sale": "sample",
  "sale_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "soft_cap": "0",
  "treasury": "<account-address>",
  "unit_price": "0"
}
```

### create_token_sale

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "claim_end_slot": "0",
  "claim_inventory": "0",
  "claim_start_slot": "0",
  "hard_cap": "0",
  "initial_supply": "0",
  "owning_domain": "sample.universal",
  "payment_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "sale": "sample",
  "sale_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "seed_inventory": "0",
  "soft_cap": "0",
  "treasury": "<account-address>",
  "unit_price": "0"
}
```

### contribute_recorded

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "allocation": "sample",
  "payment_amount": "0",
  "sale": "sample"
}
```

### close_sale

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "sale": "sample"
}
```

### close_due_sale

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "sale": "sample"
}
```

### deposit_seed_inventory

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "amount": "0",
  "sale": "sample"
}
```

### deposit_claim_inventory

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "amount": "0",
  "sale": "sample"
}
```

### configure_seed_liquidity

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "payment_amount": "0",
  "sale": "sample",
  "sale_amount": "0"
}
```

### seed_liquidity

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "sale": "sample"
}
```

### finalize_sale_activation

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "claim_inventory_amount": "0",
  "sale": "sample"
}
```

### claim_allocation

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "allocation": "sample"
}
```

### refund_allocation

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "allocation": "sample"
}
```

### withdraw_inventory

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "sale": "sample"
}
```

### native_lifecycle_tick

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### sale_config

- Kind: `view`
- Return: `(AssetDefinitionId, AssetDefinitionId, AccountId, decimal, quantity, quantity, int, int)`
- Sample payload:

```json
{
  "sale": "sample"
}
```

### mirror_sale

- Kind: `view`
- Return: `(int, quantity, quantity, int, int, int, quantity, quantity, quantity, quantity, quantity, quantity, quantity)`
- Sample payload:

```json
{
  "sale": "sample"
}
```

### mirror_sale_accounting

- Kind: `view`
- Return: `(quantity, quantity, quantity, quantity)`
- Sample payload:

```json
{
  "sale": "sample"
}
```

### sale_token_state

- Kind: `view`
- Return: `(int, quantity, quantity, quantity)`
- Sample payload:

```json
{
  "sale": "sample"
}
```

### mirror_allocation

- Kind: `view`
- Return: `(int, quantity, quantity, quantity, int)`
- Sample payload:

```json
{
  "allocation": "sample"
}
```

### factory_config

- Kind: `view`
- Return: `(AccountId, AccountId, AccountId, bytes, int)`
- Sample payload:

```json
{}
```

### activation_state

- Kind: `view`
- Return: `(int, quantity)`
- Sample payload:

```json
{
  "sale": "sample"
}
```

### max_sale_duration_slots

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### seed_window

- Kind: `view`
- Return: `(int, int)`
- Sample payload:

```json
{
  "sale": "sample"
}
```

### trigger_lifecycle_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int)`
- Sample payload:

```json
{}
```

## referral.registry

- Manifest: `./artifacts/compiled/referral/registry.manifest.json`
- Public entries: `8`
- State keys: `11`

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "claim_threshold": "0",
  "direct_share_bps": "0",
  "parent_share_bps": "0",
  "reward_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "treasury": "<account-address>"
}
```

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### bind_member

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "member": "sample"
}
```

### bind_member_with_parent

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "member": "sample",
  "parent_member": "sample"
}
```

### accrue

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0",
  "member": "sample"
}
```

### claim

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "member": "sample"
}
```

### registry_config

- Kind: `view`
- Return: `(AssetDefinitionId, AccountId, quantity, int, int)`
- Sample payload:

```json
{}
```

### mirror_member

- Kind: `view`
- Return: `(int, quantity, int, int, quantity, quantity, quantity, int, int, quantity, quantity, quantity, int)`
- Sample payload:

```json
{
  "member": "sample"
}
```

## automation.job_queue

- Manifest: `./artifacts/compiled/automation/job_queue.manifest.json`
- Public entries: `14`
- State keys: `11`

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### enqueue

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "job": "sample",
  "payload_hash": "0"
}
```

### assign_executor

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "executor": "<account-address>",
  "job": "sample"
}
```

### configure_job

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "job": "sample",
  "max_retries": "0",
  "next_slot": "0",
  "retry_delay_slots": "0"
}
```

### configure_cron

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "interval_slots": "0",
  "job": "sample"
}
```

### mark_running

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "job": "sample"
}
```

### dispatch_job

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "job": "sample"
}
```

### mark_done

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "job": "sample"
}
```

### complete_run

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "job": "sample"
}
```

### retry

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "job": "sample"
}
```

### pause_job

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "job": "sample"
}
```

### resume_job

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "job": "sample"
}
```

### cancel_job

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "job": "sample"
}
```

### mirror_job

- Kind: `view`
- Return: `(int, int, int, int, int, int, int, int, int, int, int)`
- Sample payload:

```json
{
  "job": "sample"
}
```

## farms.farm

- Manifest: `./artifacts/compiled/farms/farm.manifest.json`
- Public entries: `11`
- State keys: `18`

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "reward_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "reward_rate": "0",
  "stake_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "treasury": "<account-address>"
}
```

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### sync_slot

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{}
```

### fund_rewards

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "amount": "0"
}
```

### stake

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0",
  "position": "sample"
}
```

### unstake

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0",
  "position": "sample"
}
```

### claim

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "position": "sample"
}
```

### farm_config

- Kind: `view`
- Return: `(AssetDefinitionId, AssetDefinitionId, AccountId, quantity)`
- Sample payload:

```json
{}
```

### farm_state

- Kind: `view`
- Return: `(int, int, int, decimal)`
- Sample payload:

```json
{}
```

### position_reward_debt

- Kind: `view`
- Return: `(int, decimal)`
- Sample payload:

```json
{
  "position": "sample"
}
```

### mirror_position

- Kind: `view`
- Return: `(int, quantity, quantity, quantity, quantity, quantity, quantity, quantity)`
- Sample payload:

```json
{
  "position": "sample"
}
```

## perps.perps_engine

- Manifest: `./artifacts/compiled/perps/perps_engine.manifest.json`
- Public entries: `39`
- State keys: `83`

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "collateral_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "custody_account": "<account-address>",
  "oracle_account": "<account-address>"
}
```

### sync_automation

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "backlog_cap": "0",
  "cadence_slots": "0",
  "executor": "<account-address>",
  "funding_job_id": "0",
  "liquidation_job_id": "0",
  "safe_mode": "0"
}
```

### configure_trigger_lifecycle

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "cadence_slots": "0",
  "enabled": "0",
  "max_items_per_tick": "0"
}
```

### native_lifecycle_tick

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### engine_config

- Kind: `view`
- Return: `(AssetDefinitionId, AccountId, AccountId, int, int, int, int, int, int)`
- Sample payload:

```json
{}
```

### collateral_pool_state

- Kind: `view`
- Return: `(AccountId, int, int, int)`
- Sample payload:

```json
{}
```

### market_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int, int, int, int, int, int, int)`
- Sample payload:

```json
{
  "market_id": "0"
}
```

### market_oracle_state

- Kind: `view`
- Return: `(int, int, int, int, int)`
- Sample payload:

```json
{
  "market_id": "0"
}
```

### position_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int, int, int, int, int)`
- Sample payload:

```json
{
  "position_id": "0"
}
```

### liquidation_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int)`
- Sample payload:

```json
{
  "market_id": "0"
}
```

### trigger_lifecycle_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int)`
- Sample payload:

```json
{}
```

### market_pending_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int)`
- Sample payload:

```json
{
  "market_id": "0"
}
```

### market_funding_state

- Kind: `view`
- Return: `(int, int, int, int)`
- Sample payload:

```json
{
  "market_id": "0"
}
```

### funding_balance_state

- Kind: `view`
- Return: `(int, int)`
- Sample payload:

```json
{}
```

### position_funding_state

- Kind: `view`
- Return: `(int, int, int)`
- Sample payload:

```json
{
  "position_id": "0"
}
```

### position_funding_owed

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{
  "position_id": "0"
}
```

### funding_owed_state

- Kind: `view`
- Return: `(int, int, int)`
- Sample payload:

```json
{
  "market_id": "0"
}
```

### position_liquidation_state

- Kind: `view`
- Return: `(int, int, int)`
- Sample payload:

```json
{
  "position_id": "0"
}
```

### risk_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int, int)`
- Sample payload:

```json
{
  "market_id": "0"
}
```

### automation_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int)`
- Sample payload:

```json
{}
```

### fund_collateral_pool

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "amount": "0"
}
```

### publish_market_oracle

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "attestation_hash": "0",
  "confidence_bps": "0",
  "index_price_bps": "0",
  "mark_price_bps": "0",
  "market_id": "0",
  "oracle_slot": "0",
  "status_flags": "0"
}
```

### withdraw_collateral_surplus

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "amount": "0",
  "recipient": "<account-address>"
}
```

### claim_funding_owed

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "position_id": "0"
}
```

### configure_oracle_account

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "oracle_account": "<account-address>"
}
```

### configure_market_change_delay

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "delay_slots": "0"
}
```

### enter_withdrawal_only

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### exit_withdrawal_only

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### open_position

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "margin": "0",
  "market_id": "0",
  "requested_leverage_bps": "0",
  "size": "0"
}
```

### add_margin

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "amount": "0",
  "position_id": "0"
}
```

### remove_margin

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "amount": "0",
  "position_id": "0"
}
```

### sync_funding

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "market_id": "0"
}
```

### run_liquidation_pass

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "market_id": "0",
  "max_positions": "0"
}
```

### close_position

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "position_id": "0"
}
```

### register_market

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "backlog_limit": "0",
  "funding_bps": "0",
  "funding_interval_slots": "0",
  "liquidation_fee_bps": "0",
  "liquidation_stress_limit": "0",
  "maintenance_margin_bps": "0",
  "max_leverage_bps": "0",
  "open_interest_cap": "0",
  "oracle_stale_slots": "0",
  "utilisation_clamp_bps": "0"
}
```

### update_market

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "active": "0",
  "backlog_limit": "0",
  "funding_bps": "0",
  "funding_interval_slots": "0",
  "guard_flags": "0",
  "liquidation_fee_bps": "0",
  "liquidation_stress_limit": "0",
  "maintenance_margin_bps": "0",
  "market_id": "0",
  "max_leverage_bps": "0",
  "open_interest_cap": "0",
  "oracle_stale_slots": "0",
  "utilisation_clamp_bps": "0"
}
```

### heartbeat

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "current_backlog": "0",
  "market_id": "0",
  "safe_mode": "0"
}
```

### modify_position

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "margin_delta": "0",
  "position_id": "0",
  "requested_leverage_bps": "0",
  "size_delta": "0"
}
```

## options.factory

- Manifest: `./artifacts/compiled/options/factory.manifest.json`
- Public entries: `37`
- State keys: `67`

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "factory_account": "<account-address>",
  "guardian": "<account-address>",
  "oracle_authority": "<account-address>",
  "settlement_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "stale_slots": "0"
}
```

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### enter_withdrawal_only

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### exit_withdrawal_only

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### configure_oracle_authority

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "oracle_authority": "<account-address>"
}
```

### configure_oracle_stale_slots

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "stale_slots": "0"
}
```

### withdraw_surplus

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0",
  "recipient": "<account-address>"
}
```

### sync_automation

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "backlog_cap": "0",
  "cadence_slots": "0",
  "executor": "<account-address>",
  "job_id": "0",
  "safe_mode": "0"
}
```

### heartbeat

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "current_backlog": "0",
  "safe_mode": "0"
}
```

### configure_trigger_lifecycle

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "cadence_slots": "0",
  "enabled": "0",
  "max_items_per_tick": "0"
}
```

### sync_series

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "collateral_multiplier_bps": "0",
  "expiry_slot": "0",
  "max_notional": "0",
  "option_kind": "0",
  "premium_bps": "0",
  "series_id": "0",
  "strike_bps": "0"
}
```

### configure_utilisation_guard

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "bump_activate_bps": "0",
  "bump_deactivate_bps": "0",
  "bump_percent_bps": "0",
  "pause_threshold_bps": "0",
  "series_id": "0"
}
```

### fund_series_collateral

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0",
  "series_id": "0"
}
```

### withdraw_series_collateral

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0",
  "series_id": "0"
}
```

### close_series

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "series_id": "0"
}
```

### buy_shout

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "notional": "0",
  "series_id": "0"
}
```

### buy_outperformance

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "notional": "0",
  "series_id": "0"
}
```

### settle_outperformance_series

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "attestation_hash": "0",
  "base_return_bps": "0",
  "final_mark": "0",
  "final_quote_mark": "0",
  "oracle_slot": "0",
  "quote_return_bps": "0",
  "series_id": "0"
}
```

### settle_shout_series

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "attestation_hash": "0",
  "final_mark_bps": "0",
  "oracle_slot": "0",
  "series_id": "0"
}
```

### publish_shout_mark

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "attestation_hash": "0",
  "mark_price_bps": "0",
  "oracle_slot": "0",
  "position_id": "0"
}
```

### exercise_shout_position

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "position_id": "0"
}
```

### exercise_outperformance_position

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "position_id": "0"
}
```

### settle_expired_position

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "position_id": "0"
}
```

### native_lifecycle_tick

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### factory_config

- Kind: `view`
- Return: `(AssetDefinitionId, AccountId, AccountId, int, int, int, int, int, int)`
- Sample payload:

```json
{}
```

### oracle_stale_slots

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### treasury_state

- Kind: `view`
- Return: `(quantity, quantity, quantity, quantity, quantity)`
- Sample payload:

```json
{}
```

### series_state

- Kind: `view`
- Return: `(int, int, quantity, int, int, quantity, int, int, int, int)`
- Sample payload:

```json
{
  "series_id": "0"
}
```

### series_guard

- Kind: `view`
- Return: `(int, int, int, int, int)`
- Sample payload:

```json
{
  "series_id": "0"
}
```

### series_collateral

- Kind: `view`
- Return: `(int, int, AccountId, quantity, int)`
- Sample payload:

```json
{
  "series_id": "0"
}
```

### live_series_count

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### series_terms

- Kind: `view`
- Return: `(int, int)`
- Sample payload:

```json
{
  "series_id": "0"
}
```

### position_state

- Kind: `view`
- Return: `(int, int, int, quantity, quantity, quantity, int, quantity, int)`
- Sample payload:

```json
{
  "position_id": "0"
}
```

### series_settlement

- Kind: `view`
- Return: `(decimal, decimal, int, int, int)`
- Sample payload:

```json
{
  "series_id": "0"
}
```

### series_returns

- Kind: `view`
- Return: `(int, int)`
- Sample payload:

```json
{
  "series_id": "0"
}
```

### automation_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int)`
- Sample payload:

```json
{}
```

### trigger_lifecycle_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int)`
- Sample payload:

```json
{}
```

## cover.policy_manager

- Manifest: `./artifacts/compiled/cover/policy_manager.manifest.json`
- Public entries: `29`
- State keys: `57`

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "cover_account": "<account-address>",
  "default_required_observations": "0",
  "guardian": "<account-address>",
  "oracle_authority": "<account-address>",
  "oracle_stale_slots": "0",
  "settlement_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw"
}
```

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### enter_withdrawal_only

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### exit_withdrawal_only

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### configure_oracle_authority

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "oracle_authority": "<account-address>"
}
```

### configure_oracle_stale_slots

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "stale_slots": "0"
}
```

### configure_product_terms

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "max_term_slots": "0",
  "min_breach_duration_slots": "0",
  "min_payout": "0",
  "min_premium_rate_bps": "0",
  "min_range_width_bps": "0",
  "min_required_observations": "0",
  "min_term_slots": "0"
}
```

### sync_automation

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "backlog_cap": "0",
  "cadence_slots": "0",
  "executor": "<account-address>",
  "job_id": "0",
  "safe_mode": "0"
}
```

### heartbeat

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "current_backlog": "0",
  "safe_mode": "0"
}
```

### configure_trigger_lifecycle

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "cadence_slots": "0",
  "enabled": "0",
  "max_items_per_tick": "0"
}
```

### fund_reserve

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0"
}
```

### withdraw_surplus

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0",
  "recipient": "<account-address>"
}
```

### register_policy

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "breach_duration_slots": "0",
  "covered_notional": "0",
  "lower_bound": "0",
  "payout_amount": "0",
  "premium_paid": "0",
  "required_observations": "0",
  "term_slots": "0",
  "upper_bound": "0"
}
```

### record_observation

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "attestation_hash": "0",
  "observed_price": "0",
  "oracle_slot": "0",
  "policy_id": "0",
  "status_flags": "0"
}
```

### route_claim

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "policy_id": "0"
}
```

### push_claim

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "policy_id": "0"
}
```

### expire_policy

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "policy_id": "0"
}
```

### native_lifecycle_tick

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### manager_config

- Kind: `view`
- Return: `(AssetDefinitionId, AccountId, AccountId, int, int, int, int, int, int)`
- Sample payload:

```json
{}
```

### reserve_state

- Kind: `view`
- Return: `(quantity, quantity, quantity, quantity, quantity)`
- Sample payload:

```json
{}
```

### policy_state

- Kind: `view`
- Return: `(int, decimal, decimal, quantity, int, int, quantity, quantity, int, int, int, quantity)`
- Sample payload:

```json
{
  "policy_id": "0"
}
```

### policy_observation

- Kind: `view`
- Return: `(decimal, int, int, int)`
- Sample payload:

```json
{
  "policy_id": "0"
}
```

### policy_schedule

- Kind: `view`
- Return: `(int, int, int, int, int)`
- Sample payload:

```json
{
  "policy_id": "0"
}
```

### policy_claim_window

- Kind: `view`
- Return: `(int, int)`
- Sample payload:

```json
{
  "policy_id": "0"
}
```

### product_terms

- Kind: `view`
- Return: `(int, int, int, int, int, int, quantity, int)`
- Sample payload:

```json
{}
```

### next_policy_id

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### live_policy_count

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### automation_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int)`
- Sample payload:

```json
{}
```

### trigger_lifecycle_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int)`
- Sample payload:

```json
{}
```

## bridge.sccp_bridge

- Manifest: `./artifacts/compiled/bridge/sccp_bridge.manifest.json`
- Public entries: `27`
- State keys: `32`

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "guardian": "<account-address>",
  "listing_fee_amount": "0",
  "listing_fee_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "proof_authority": "<account-address>",
  "treasury": "<account-address>"
}
```

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### set_proof_authority

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "proof_authority": "<account-address>"
}
```

### set_registry_enabled

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "enabled": "0"
}
```

### register_bridge_asset

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "asset_key": "sample",
  "decimals": "0",
  "home_domain": "0"
}
```

### bind_asset_vault

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "asset_key": "sample",
  "vault_account": "<account-address>"
}
```

### activate_route

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "asset_key": "sample",
  "remote_domain": "0",
  "route": "sample"
}
```

### activate_route_governed

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "asset_key": "sample",
  "message_id": "sample",
  "remote_domain": "0",
  "route": "sample"
}
```

### pause_route

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "route": "sample"
}
```

### emergency_pause_asset

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "asset_key": "sample"
}
```

### lift_asset_pause

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "asset_key": "sample"
}
```

### resume_route

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "route": "sample"
}
```

### lock_to_remote

- Kind: `kotoage`
- Return: `int`
- Sample payload:

```json
{
  "amount": "0",
  "recipient": "sample",
  "route": "sample",
  "transfer": "sample"
}
```

### finalize_inbound

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0",
  "message_id": "sample",
  "recipient": "<account-address>",
  "route": "sample"
}
```

### listing_config

- Kind: `view`
- Return: `(AssetDefinitionId, AccountId, quantity, int)`
- Sample payload:

```json
{}
```

### bridge_authorities

- Kind: `view`
- Return: `(AccountId, AccountId, AccountId)`
- Sample payload:

```json
{}
```

### mirror_asset

- Kind: `view`
- Return: `(int, int, int, quantity)`
- Sample payload:

```json
{
  "asset_key": "sample"
}
```

### asset_config

- Kind: `view`
- Return: `(AssetDefinitionId, AccountId, int, int)`
- Sample payload:

```json
{
  "asset_key": "sample"
}
```

### asset_vault_bound

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{
  "asset_key": "sample"
}
```

### asset_vault_account

- Kind: `view`
- Return: `AccountId`
- Sample payload:

```json
{
  "asset_key": "sample"
}
```

### asset_custody

- Kind: `view`
- Return: `(int, quantity)`
- Sample payload:

```json
{
  "asset_key": "sample"
}
```

### mirror_route

- Kind: `view`
- Return: `(int, int, int, int)`
- Sample payload:

```json
{
  "route": "sample"
}
```

### route_config

- Kind: `view`
- Return: `(Name, int, AssetDefinitionId, AccountId)`
- Sample payload:

```json
{
  "route": "sample"
}
```

### route_provenance

- Kind: `view`
- Return: `(int, Name)`
- Sample payload:

```json
{
  "route": "sample"
}
```

### mirror_outbound

- Kind: `view`
- Return: `(int, quantity, int, int)`
- Sample payload:

```json
{
  "transfer": "sample"
}
```

### outbound_config

- Kind: `view`
- Return: `(Name, AccountId, Name, quantity)`
- Sample payload:

```json
{
  "transfer": "sample"
}
```

### inbound_consumed

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{
  "message_id": "sample"
}
```

## intents.settlement_router

- Manifest: `./artifacts/compiled/intents/settlement_router.manifest.json`
- Public entries: `7`
- State keys: `15`

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "custody_account": "<account-address>",
  "fee_account": "<account-address>"
}
```

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### router_config

- Kind: `view`
- Return: `(AccountId, AccountId)`
- Sample payload:

```json
{}
```

### open_intent

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount_in": "0",
  "deadline_slot": "0",
  "input_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "intent_id": "sample",
  "min_out": "0",
  "nonce": "0",
  "output_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "solver_fee_bps": "0"
}
```

### cancel_intent

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "intent_id": "sample"
}
```

### fill_intent

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount_out": "0",
  "intent_id": "sample"
}
```

### intent_state

- Kind: `view`
- Return: `(int, int, quantity, quantity, int, int, int, int, quantity, quantity)`
- Sample payload:

```json
{
  "intent_id": "sample"
}
```

## vaults.manager

- Manifest: `./artifacts/compiled/vaults/manager.manifest.json`
- Public entries: `16`
- State keys: `26`

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{}
```

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### configure_trigger_lifecycle

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "cadence_slots": "0",
  "enabled": "0",
  "max_items_per_tick": "0"
}
```

### register_vault

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "async_redeem": "0",
  "custody_account": "<account-address>",
  "share_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "strategy_code": "0",
  "underlying_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "vault_id": "sample"
}
```

### set_redeem_delay

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "delay_slots": "0",
  "vault_id": "sample"
}
```

### deposit

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0",
  "vault_id": "sample"
}
```

### request_redeem

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "request_id": "sample",
  "shares": "0",
  "vault_id": "sample"
}
```

### claim_redeem

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "request_id": "sample"
}
```

### native_lifecycle_tick

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### vault_state

- Kind: `view`
- Return: `(int, int, int, quantity, quantity)`
- Sample payload:

```json
{
  "vault_id": "sample"
}
```

### vault_binding

- Kind: `view`
- Return: `(AssetDefinitionId, AssetDefinitionId, AccountId)`
- Sample payload:

```json
{
  "vault_id": "sample"
}
```

### vault_pending_assets

- Kind: `view`
- Return: `quantity`
- Sample payload:

```json
{
  "vault_id": "sample"
}
```

### redeem_delay_slots

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{
  "vault_id": "sample"
}
```

### request_claim_slot

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{
  "request_id": "sample"
}
```

### request_state

- Kind: `view`
- Return: `(int, quantity, int)`
- Sample payload:

```json
{
  "request_id": "sample"
}
```

### trigger_lifecycle_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int)`
- Sample payload:

```json
{}
```

## operators.registry

- Manifest: `./artifacts/compiled/operators/registry.manifest.json`
- Public entries: `11`
- State keys: `14`

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### register_operator

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "bond_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "bond_vault": "<account-address>",
  "fee_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "fee_vault": "<account-address>",
  "min_bond": "0",
  "operator_owner": "<account-address>",
  "service": "sample"
}
```

### bond

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0",
  "service": "sample"
}
```

### request_unbond

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0",
  "service": "sample"
}
```

### withdraw_bond

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "service": "sample"
}
```

### set_unbond_delay

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "slots": "0"
}
```

### heartbeat

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "health_bps": "0",
  "service": "sample",
  "slot": "0"
}
```

### accrue_fees

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0",
  "service": "sample"
}
```

### claim_fees

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "service": "sample"
}
```

### operator_state

- Kind: `view`
- Return: `(int, quantity, quantity, decimal, int, quantity, int)`
- Sample payload:

```json
{
  "service": "sample"
}
```

### unbond_state

- Kind: `view`
- Return: `(quantity, int, int)`
- Sample payload:

```json
{
  "service": "sample"
}
```

## margin.portfolio_margin

- Manifest: `./artifacts/compiled/margin/portfolio_margin.manifest.json`
- Public entries: `13`
- State keys: `13`

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### register_market

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "collateral_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "collateral_vault": "<account-address>",
  "liquidation_threshold_bps": "0",
  "market_id": "sample",
  "risk_weight_bps": "0"
}
```

### set_liquidation_penalty

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "market_id": "sample",
  "penalty_bps": "0"
}
```

### deposit_collateral

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "account_key": "sample",
  "amount": "0",
  "market_id": "sample"
}
```

### withdraw_collateral

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "account_key": "sample",
  "amount": "0"
}
```

### approve_exposure

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "account_key": "sample",
  "market_id": "sample",
  "max_exposure": "0"
}
```

### lock_exposure

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "account_key": "sample",
  "exposure_delta": "0",
  "market_id": "sample"
}
```

### release_exposure

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "account_key": "sample",
  "exposure_delta": "0",
  "market_id": "sample"
}
```

### liquidate_account

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "account_key": "sample"
}
```

### market_state

- Kind: `view`
- Return: `(int, decimal, decimal)`
- Sample payload:

```json
{
  "market_id": "sample"
}
```

### liquidation_penalty_bps

- Kind: `view`
- Return: `decimal`
- Sample payload:

```json
{
  "market_id": "sample"
}
```

### exposure_approval

- Kind: `view`
- Return: `quantity`
- Sample payload:

```json
{
  "account_key": "sample"
}
```

### account_health

- Kind: `view`
- Return: `(int, quantity, quantity, decimal, int)`
- Sample payload:

```json
{
  "account_key": "sample"
}
```

## rwa.market

- Manifest: `./artifacts/compiled/rwa/market.manifest.json`
- Public entries: `12`
- State keys: `16`

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### execution_account

- Kind: `view`
- Return: `AccountId`
- Sample payload:

```json
{}
```

### issue_lot

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "initial_nav_per_share": "0",
  "market_id": "sample",
  "nav_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "share_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "total_shares": "0"
}
```

### report_nav

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "market_id": "sample",
  "nav_per_share": "0",
  "status": "0",
  "total_shares": "0"
}
```

### set_settlement_window

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "market_id": "sample",
  "window_slots": "0"
}
```

### request_redemption

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "market_id": "sample",
  "min_payout": "0",
  "redemption_id": "sample",
  "shares": "0"
}
```

### settle_redemption

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "redemption_id": "sample"
}
```

### cancel_redemption

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "redemption_id": "sample"
}
```

### rwa_market_state

- Kind: `view`
- Return: `(int, decimal, quantity, int)`
- Sample payload:

```json
{
  "market_id": "sample"
}
```

### settlement_window_slots

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{
  "market_id": "sample"
}
```

### redemption_terms

- Kind: `view`
- Return: `(decimal, quantity, int)`
- Sample payload:

```json
{
  "redemption_id": "sample"
}
```

### redemption_state

- Kind: `view`
- Return: `(int, quantity, quantity, int)`
- Sample payload:

```json
{
  "redemption_id": "sample"
}
```

## dlmm_hooks.hook_manager

- Manifest: `./artifacts/compiled/dlmm_hooks/hook_manager.manifest.json`
- Public entries: `21`
- State keys: `45`

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "base_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "custody_account": "<account-address>",
  "guardian": "<account-address>",
  "quote_asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "router_contract": "0x"
}
```

### set_nested_transfer_permission

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "enabled": false,
  "transfer_permission": {}
}
```

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### configure_hook_policy

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "enabled": "0",
  "hook_id": "sample",
  "max_fee_pips": "0",
  "phase": "0"
}
```

### configure_trigger_twamm

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "cadence_slots": "0",
  "enabled": "0",
  "max_orders_per_tick": "0"
}
```

### configure_twamm_limits

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "max_consecutive_skips": "0",
  "max_wait_slots": "0",
  "min_slice_base": "0",
  "min_slice_quote": "0"
}
```

### enter_withdrawal_only

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### exit_withdrawal_only

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### place_limit_order

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount_in": "0",
  "hook_id": "sample",
  "min_out": "0",
  "order_id": "sample"
}
```

### record_execution

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount_in": "0",
  "amount_out": "0",
  "order_id": "sample"
}
```

### schedule_twamm

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "input_is_base": "0",
  "interval_slots": "0",
  "min_total_out": "0",
  "order_id": "sample",
  "slice_in": "0",
  "start_slot": "0",
  "total_in": "0"
}
```

### cancel_twamm

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "order_id": "sample"
}
```

### remove_stale_twamm

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "order_id": "sample"
}
```

### claim_twamm

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "order_id": "sample"
}
```

### native_twamm_tick

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{}
```

### hook_policy

- Kind: `view`
- Return: `(int, int, int, int)`
- Sample payload:

```json
{
  "hook_id": "sample"
}
```

### quote_hooked_swap

- Kind: `view`
- Return: `(quantity, quantity, quantity, quantity, int)`
- Sample payload:

```json
{
  "order_id": "sample"
}
```

### twamm_order_state

- Kind: `view`
- Return: `(int, quantity, quantity, quantity, quantity, quantity, int, int, int)`
- Sample payload:

```json
{
  "order_id": "sample"
}
```

### twamm_order_skips

- Kind: `view`
- Return: `(int, int)`
- Sample payload:

```json
{
  "order_id": "sample"
}
```

### twamm_limits

- Kind: `view`
- Return: `(quantity, quantity, int, int)`
- Sample payload:

```json
{}
```

### twamm_trigger_state

- Kind: `view`
- Return: `(int, int, int, int, int, int, int)`
- Sample payload:

```json
{}
```

## escrow.conditional_escrow

- Manifest: `./artifacts/compiled/escrow/conditional_escrow.manifest.json`
- Public entries: `9`
- State keys: `10`

### hajimari

- Kind: `hajimari`
- Return: `()`
- Sample payload:

```json
{
  "escrow_account": "<account-address>"
}
```

### main

- Kind: `view`
- Return: `int`
- Sample payload:

```json
{}
```

### open_escrow

- Kind: `kotoage`
- Return: `()`
- Sample payload:

```json
{
  "amount": "0",
  "asset": "6TEAJqbb8oEPmLncoNiMRbLEK6tw",
  "condition_code": "0",
  "escrow_id": "sample",
  "expiry_slot": "0",
  "taker": "<account-address>"
}
```

### accept_escrow

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "condition_code": "0",
  "escrow_id": "sample"
}
```

### native_by_call_settle

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{}
```

### cancel_escrow

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "escrow_id": "sample"
}
```

### refund_expired

- Kind: `kotoage`
- Return: `quantity`
- Sample payload:

```json
{
  "escrow_id": "sample"
}
```

### escrow_state

- Kind: `view`
- Return: `(int, quantity, int, int, int, int)`
- Sample payload:

```json
{
  "escrow_id": "sample"
}
```

### escrow_config

- Kind: `view`
- Return: `AccountId`
- Sample payload:

```json
{}
```
