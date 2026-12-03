# Launchpad Interface

Contracts:
- `contracts/launchpad/sale_factory.ko`
- `contracts/launchpad/liquidity_executor.ko`

`sale_factory.ko` lifecycle and entrypoints:
- `hajimari(executor_contract, guardian)`
- `main() -> int`
- `enter_withdrawal_only()`
- `exit_withdrawal_only()`
- `configure_trigger_lifecycle(cadence_slots, max_items_per_tick, enabled)`
- `native_lifecycle_tick()`
- `init_sale(sale, sale_asset, payment_asset, treasury, unit_price, soft_cap, hard_cap, claim_start_slot, claim_end_slot)`
- `create_token_sale(sale, owning_domain, sale_asset, payment_asset, treasury, initial_supply, claim_inventory, seed_inventory, unit_price, soft_cap, hard_cap, claim_start_slot, claim_end_slot)`
- `contribute_recorded(sale, allocation, payment_amount) -> quantity`
- `close_sale(sale)`
- `deposit_seed_inventory(sale, amount) -> quantity`
- `deposit_claim_inventory(sale, amount) -> quantity`
- `configure_seed_liquidity(sale, payment_amount, sale_amount)`
- `seed_liquidity(sale) -> quantity`
- `finalize_sale_activation(sale, claim_inventory_amount) -> quantity`
- `claim_allocation(allocation) -> quantity`
- `refund_allocation(allocation) -> quantity`
- `sale_config(sale) -> (AssetDefinitionId, AssetDefinitionId, AccountId, decimal, quantity, quantity, int, int)`
- `mirror_sale(sale) -> (int, quantity, quantity, int, int, int, quantity, quantity, quantity, quantity, quantity, quantity, quantity)`
- `mirror_sale_accounting(sale) -> (quantity, quantity, quantity, quantity)`
- `sale_token_state(sale) -> (int, quantity, quantity, quantity)`
- `mirror_allocation(allocation) -> (int, quantity, quantity, quantity, int)`
- `factory_config() -> (AccountId, AccountId, AccountId, bytes, int)`
- `activation_state(sale) -> (int, quantity)`
- `trigger_lifecycle_state() -> (int, int, int, int, int, int, int)`

`liquidity_executor.ko` lifecycle and entrypoints:
- `hajimari(pool_contract, base_asset, quote_asset, sale_factory_account, guardian)`
- `main() -> int`
- `set_paused(paused)`
- `executor_config() -> (bytes, AssetDefinitionId, AssetDefinitionId, AccountId, AccountId, AccountId, AccountId, int)`
- `seed_count() -> int`
- `liquidity_state() -> (int, quantity, quantity, quantity, int)`
- `seed_liquidity(amount_in, min_out) -> quantity`

Notes:
- Both contracts derive custody from `context::seiyaku_subject()` during `hajimari(...)`. The deployer cannot inject or later rebind either custody account.
- `create_token_sale(...)` is an owner-only atomic token launch. Its explicit `owning_domain: DomainId` must already belong to the exact factory subject; the native executor rejects a missing or foreign home. It registers a once-mintable sale asset with 28 fractional digits and global balances, mints `initial_supply` into factory custody, reserves the claim and seed inventories there, and transfers only the unreserved surplus to the treasury. Claim inventory must cover `hard_cap / unit_price`, the combined inventory cannot exceed supply, and the ordinary sale limits, claim window, and withdrawal-only checks still apply. `sale_token_state(...)` exposes creation status, initial supply, and remaining inventories.
- Bootstrap provisions `launchpad-<24 hex digest>.universal`, derived from the exact factory address, as a dedicated issuance home. It acquires an absent domain through native SNS planning, transfers only an authority-owned domain to that factory subject, and verifies ownership. A redeployed factory receives a distinct home. Callers may use another home they have explicitly provisioned to the factory; the `launchpad.universal` deployment-alias namespace remains independently owned.
- Owner, guardian, factory subject, and executor subject are separate authorities. Both contracts start fail-closed: the factory starts withdrawal-only and the executor starts paused. Only the owner can open their forward paths; the guardian can close them.
- Factory-to-executor and executor-to-pool calls use Iroha's artifact-pinned typed interface `(amount_in: quantity, min_out: quantity) -> quantity`. On this custody-only path, `amount_in` is the base/payment deposit and `min_out` is the quote/sale deposit; `min_out` is not a slippage threshold.
- `configure_seed_liquidity(...)` records only the per-sale asset amounts. Position identity and bin selection are not caller-controlled: the pool owns one executor position at its immutable initialization bin.
- `finalize_sale_activation(...)` is the canonical production activation path. It closes the sale if needed, optionally stages claim inventory, invokes the pinned executor, records the returned shares per sale, and releases only the payment proceeds left after seeding.
- Failed nested calls roll back the factory-to-executor transfers, executor-to-pool transfers, and all activation accounting in the same transaction.
- Recorded allocations through `contribute_recorded(...)` are the only purchase path. Allocation ownership is caller-bound, and claim-window checks use `block_height()` internally.
- `soraswap_launchpad_lifecycle_tick` is a bounded time trigger registered on `schedule(start_ms: 20000, period_ms: 120000)`. It closes due sales; liquidity activation remains an explicit sale-owner path so an automation callback cannot choose custody, position, or bin parameters.

Nested input delegation uses `set_nested_transfer_permission(transfer_permission: Json, enabled: bool)` under `Admin` plus the contract's owner check. The method accepts only the native `CanTransferAsset` permission name and obtains the grantee from the artifact-pinned target's `execution_account() -> AccountId` view. `enabled` grants or revokes the exact source bucket. Native permission validation requires the source to be the executing contract subject; an owner's role does not authorize a foreign source or a definition-wide transfer token. Bootstrap grants only the configured base and quote buckets and verifies the target's effective permissions before unpausing.

Contributions round the purchased allocation down at the registered sale asset’s precision. Vesting calculates the cumulative vested quantity with the same precision in a single multiply-and-divide. The final claim unlocks the full purchased allocation.
