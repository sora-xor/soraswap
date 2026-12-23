# Launchpad Interface

Contracts:
- `contracts/launchpad/sale_factory.ko`
- `contracts/launchpad/liquidity_executor.ko`

`sale_factory.ko` lifecycle and entrypoints:
- `hajimari(executor_contract, guardian)`
- `main() -> int`
- `enter_withdrawal_only()`
- `exit_withdrawal_only()`
- `set_seed_grace_slots(slots)`
- `set_max_sale_duration_slots(slots)`
- `configure_trigger_lifecycle(cadence_slots, max_items_per_tick, enabled)`
- `native_lifecycle_tick()`
- `init_sale(sale, sale_asset, payment_asset, treasury, unit_price, soft_cap, hard_cap, claim_start_slot, claim_end_slot)`
- `create_token_sale(sale, owning_domain, sale_asset, payment_asset, treasury, initial_supply, claim_inventory, seed_inventory, unit_price, soft_cap, hard_cap, claim_start_slot, claim_end_slot)`
- `contribute_recorded(sale, allocation, payment_amount) -> quantity`
- `close_sale(sale)`
- `close_due_sale(sale)`
- `deposit_seed_inventory(sale, amount) -> quantity`
- `deposit_claim_inventory(sale, amount) -> quantity`
- `configure_seed_liquidity(sale, payment_amount, sale_amount)`
- `seed_liquidity(sale) -> quantity`
- `finalize_sale_activation(sale, claim_inventory_amount) -> quantity`
- `claim_allocation(allocation) -> quantity`
- `refund_allocation(allocation) -> quantity`
- `withdraw_inventory(sale) -> quantity`
- `sale_config(sale) -> (AssetDefinitionId, AssetDefinitionId, AccountId, decimal, quantity, quantity, int, int)`
- `mirror_sale(sale) -> (int, quantity, quantity, int, int, int, quantity, quantity, quantity, quantity, quantity, quantity, quantity)`
- `mirror_sale_accounting(sale) -> (quantity, quantity, quantity, quantity)`
- `sale_token_state(sale) -> (int, quantity, quantity, quantity)`
- `mirror_allocation(allocation) -> (int, quantity, quantity, quantity, int)`
- `factory_config() -> (AccountId, AccountId, AccountId, bytes, int)`
- `activation_state(sale) -> (int, quantity)`
- `seed_window(sale) -> (int, int)`
- `max_sale_duration_slots() -> int`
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
- Withdrawal-only mode rejects `init_sale(...)`, `create_token_sale(...)`, `contribute_recorded(...)`, `deposit_seed_inventory(...)`, `deposit_claim_inventory(...)`, `seed_liquidity(...)` and `finalize_sale_activation(...)` with `WithdrawalOnly`. No path then takes new funds into the factory or moves sale funds to the pool. Claims, refunds, inventory withdrawals, sale closing and the lifecycle tick stay available. The seed deadline keeps running, so a sale that cannot be seeded before it refunds its buyers.
- Factory-to-executor and executor-to-pool seeding calls use Iroha's artifact-pinned typed interface `(amount_in: quantity, min_out: quantity) -> quantity`. On this custody-only path, `amount_in` is the base/payment deposit and `min_out` is the quote/sale deposit; `min_out` is not a slippage threshold.
- The executor moves its one fixed base and quote asset out of the factory account, which holds the funds of every sale. A sale accepts contributions and can be planned and seeded only if its payment asset is the executor's base asset and its sale asset is the executor's quote asset. `contribute_recorded(...)`, `configure_seed_liquidity(...)`, `seed_liquidity(...)` and `finalize_sale_activation(...)` otherwise reject with `SeedPairMismatch`. The factory reads the pair once from the pinned executor's `executor_config()` view and keeps it; the executor never changes it. Creating a token proves issuance and inventory custody only. For an asset outside the executor pair the factory rejects every contribution before transferring payment or recording an allocation. The seller can close the unfunded sale and recover both inventories through `withdraw_inventory(...)`.
- `configure_seed_liquidity(...)` records only the per-sale asset amounts. Seeding rejects a planned payment amount above the sale's `Raised` and a planned sale-asset amount above its `SeedInventory`. Position identity and bin selection are not caller-controlled: the pool owns one executor position at its immutable initialization bin.
- A sale that closes at or above its soft cap records its seed deadline: the closing slot plus the factory's seed grace. The grace is `DEFAULT_SEED_GRACE_SLOTS` (3600) until the owner calls `set_seed_grace_slots(slots)` with 1 to 1000000 slots, and a change applies to sales that close afterwards. Seeding is accepted up to and including the deadline slot and rejects with `SeedDeadlinePassed` after it. From the first slot after the deadline an unseeded sale refunds through `refund_allocation(...)` like a failed sale. A sale is never both seeded and refunded: a seeded sale rejects refunds with `SaleSeeded`, and a successful sale rejects them with `SaleSuccessful` until its deadline has passed. `seed_window(sale)` returns the current grace and the sale's deadline.
- `withdraw_inventory(sale)` returns to the sale owner the sale-asset inventory that no claim and no seeding can still need. It is available once the sale has failed, has been seeded, or is successful and past its seed deadline; before that it rejects with `SaleOpen` or `SaleSuccessful`. A failed or expired sale releases all of `ClaimInventory + SeedInventory`. A seeded sale releases `SeedInventory` and the claim inventory above `Sold - ClaimedSupply`, and keeps exactly what its buyers have not claimed yet. It rejects with `NothingWithdrawable` when that amount is zero and stays available in withdrawal-only mode.
- A sale is due from its claim start slot. `close_due_sale(sale)` closes a due sale for any caller and requires no permission. It records the outcome and the seed deadline of that slot exactly as the lifecycle tick does, so buyers reach `refund_allocation(...)` without the sale owner and while the lifecycle is disabled. Before the claim start slot it rejects with `SaleNotDue`. It stays available in withdrawal-only mode.
- The limit of 64 counts open sales. Closing a sale, through `close_sale(...)`, `close_due_sale(...)`, `finalize_sale_activation(...)` or the lifecycle tick, frees its slot.
- `init_sale(...)` and `create_token_sale(...)` reject with `SaleTooLong` a claim start slot more than the maximum sale duration after the current slot. The bound is `DEFAULT_MAX_SALE_DURATION_SLOTS` (100000) until the owner calls `set_max_sale_duration_slots(slots)` with 1 to 1000000 slots, and a change applies to sales created afterwards. Any caller can close a sale from its claim start slot, so an open slot is held past the bound in force at its creation only while nobody closes the sale.
- A transfer whose source and destination are the same account rejects with `SelfTransfer`; the ledger would move nothing while the factory recorded the amount. The factory account can therefore not contribute, deposit, claim or refund, and `init_sale(...)` and `create_token_sale(...)` reject it as treasury.
- `finalize_sale_activation(...)` is the canonical production activation path. It closes the sale if needed, optionally stages claim inventory, invokes the pinned executor, records the returned shares per sale, and releases only the payment proceeds left after seeding.
- Failed nested calls roll back the factory-to-executor transfers, executor-to-pool transfers, and all activation accounting in the same transaction.
- Recorded allocations through `contribute_recorded(...)` are the only purchase path. Allocation ownership is caller-bound, and claim-window checks use `block_height()` internally.
- `soraswap_launchpad_lifecycle_tick` is a bounded time trigger registered on `schedule(start_ms: 20000, period_ms: 120000)`. It closes at most `max_items_per_tick` due sales per tick, which `configure_trigger_lifecycle(...)` limits to 1 to 16 (`InvalidMaxItems`) because a larger batch can exhaust the memory of one call and stop every later tick. Liquidity activation remains an explicit sale-owner path so an automation callback cannot choose custody, position, or bin parameters.

Nested input delegation uses `set_nested_transfer_permission(transfer_permission: Json, enabled: bool)` under `Admin` plus the contract's owner check. The method accepts only the native `CanTransferAsset` permission name and obtains the grantee from the artifact-pinned target's `execution_account() -> AccountId` view. `enabled` grants or revokes the exact source bucket. Native permission validation requires the source to be the executing contract subject; an owner's role does not authorize a foreign source or a definition-wide transfer token. Bootstrap grants only the configured base and quote buckets and verifies the target's effective permissions before unpausing.

Contributions round the purchased allocation down at the registered sale asset’s precision. Vesting calculates the cumulative vested quantity with the same precision in a single multiply-and-divide. The final claim unlocks the full purchased allocation.
