# DLMM Interface

Contracts:
- `contracts/dlmm/dlmm_pool.ko`
- `contracts/dlmm/dlmm_router.ko`

`dlmm_pool.ko` lifecycle and entrypoints:
- `hajimari(base_asset, quote_asset, vault_account, launchpad_executor, fee_pips, bin_step, active_bin, impact_cap_bps, min_reserve_base, min_reserve_quote, max_bins_per_swap, bin_liquidity_cap)`
- `main() -> int`
- `seed_bin(position_id, bin_id, base_amount, quote_amount) -> quantity`
- `seed_launchpad_liquidity(amount_in, min_out) -> quantity`
- `add_position_liquidity(position_id, bin_id, base_amount, quote_amount, min_shares_out) -> quantity`
- `remove_position_liquidity(position_id, shares) -> quantity`
- `collect_position_fees(position_id) -> quantity`
- `swap_exact_in(input_asset, amount_in, min_out) -> quantity`
- `swap_exact_in_base(amount_in, min_out) -> quantity`
- `swap_exact_in_quote(amount_in, min_out) -> quantity`
- `renounce_admin()`
- `configure_range_governor(cadence_slots, max_fee_pips, target_active_bin, max_active_bin_drift, enabled)`
- `native_range_governor_tick()`
- `mirror_state() -> (int, int, int, int, quantity, quantity, quantity, quantity, int, quantity, quantity, int, quantity)`
- `pool_config() -> (AssetDefinitionId, AssetDefinitionId, AccountId, int, int, int)`
- `configured_base_asset() -> AssetDefinitionId`
- `configured_quote_asset() -> AssetDefinitionId`
- `configured_vault_account() -> AccountId`
- `launchpad_binding() -> (AccountId, int)`
- `custody_account() -> AccountId`
- `risk_config() -> (int, quantity, quantity, int, quantity)`
- `mirror_bin(bin_id) -> (quantity, quantity, quantity, decimal, decimal, quantity, quantity)`
- `mirror_bin_index(bin_id) -> (int, int, int, int)`
- `mirror_position(position_id) -> (int, int, quantity, decimal, decimal, quantity, quantity)`
- `quote_exact_in(amount_in, input_is_base, min_out, require_full_fill) -> quantity`
- `quote_position_fees(position_id) -> (quantity, quantity)`
- `range_governor_state() -> (int, int, int, int, int, int, int, int)`
- `admin_state() -> (AccountId, int)`

`dlmm_router.ko` lifecycle and entrypoints:
- `hajimari(base_asset, quote_asset, default_fee_pips, pool_contract, guardian)`
- `main() -> int`
- `set_paused(paused)`
- `assert_router_config(default_fee_pips) -> int`
- `router_config() -> (AssetDefinitionId, AssetDefinitionId, int, AccountId, bytes, int)`
- `router_assets() -> (AssetDefinitionId, AssetDefinitionId)`
- `mirror_state() -> (int, int, int)`
- `swap_history_head() -> int`
- `mirror_swap_history(record_id) -> (AccountId, int, quantity, quantity, quantity, int)`
- `contract_binding() -> int`
- `execution_binding() -> int`
- `quote_direct(amount_in, input_is_base, min_out) -> quantity`
- `quote_bin(reserve_base, reserve_quote, amount_in, fee_pips, bin_id, bin_step, input_is_base, min_reserve_base, min_reserve_quote, bin_liquidity_cap) -> quantity`
- `select_best_quote(direct_out, via_base_out) -> quantity`
- `route_swap(amount_in, input_is_base, min_out) -> quantity`
- `route_exact_in_base(amount_in, min_out) -> quantity`
- `route_exact_in_quote(amount_in, min_out) -> quantity`

Notes:
- Pool assets, custody, launchpad executor, launchpad bin, initial fee, and risk limits are set at `hajimari(...)`. There is no post-init custody or pair rebinding surface.
- The pool reserves one position for its configured launchpad executor. `seed_launchpad_liquidity(...)` is the artifact-pinned typed nested-call surface: `amount_in` is the base deposit and `min_out` is the quote deposit; caller, position, and bin come from immutable pool state.
- `swap_exact_in(...)` is the flexible direct-user surface. The two directional selectors have the exact `(amount_in, min_out) -> quantity` nested ABI and require a complete fill, preventing caller-contract custody from retaining residual input.
- The router derives its custody account from `context::seiyaku_subject()`, stores the exact pool byte address at initialization, and begins paused. Bootstrap verifies the full binding before the owner unpauses it.
- A routed swap first transfers the caller's input to the router subject. The pool debits and credits that subject during the synchronous nested call; after it returns, the router transfers the exact output to the original caller and appends a local fill record. Any rejection rolls back the whole transaction.
- Contract callers use `route_exact_in_base(...)` or `route_exact_in_quote(...)`; `route_swap(...)` remains the unified direct-user entrypoint. All three converge on one implementation and one history journal.
- `renounce_admin()` is irreversible. It disables the range governor and permanently closes every remaining owner-controlled pool setting.
- `mirror_position(...)` exposes stored fee debt and credits. `quote_position_fees(...)` includes fees implied by current bin growth and returns the two amounts payable on collection. A claim below one atom in both assets returns zero and retains its credit.

Pool liquidity and swaps require the instance `AssetOps` permission; owner controls use `Admin`. Lifecycle `hajimari` requires its separate exact runtime hook grant. The pool reads each asset definition’s numeric scale. Swaps debit representable input units and round output down to the receiving asset’s scale. At a reserve boundary, the required input rounds up to the payer’s smallest unit. LP withdrawals and fee collection round each payable token independently. Sub-unit fee credit stays on the position. Internal share supply and fee growth retain up to 28 decimal places.

Nested input delegation uses `set_nested_transfer_permission(transfer_permission: Json, enabled: bool)` under `Admin` plus the contract's owner check. The method accepts only the native `CanTransferAsset` permission name and obtains the grantee from the artifact-pinned target's `execution_account() -> AccountId` view. `enabled` grants or revokes the exact source bucket. Native permission validation requires the source to be the executing contract subject; an owner's role does not authorize a foreign source or a definition-wide transfer token. Bootstrap grants only the configured base and quote buckets and verifies the target's effective permissions before unpausing.

Initialization grants the pool owner exact `CanModifyTriggerMetadata` for `soraswap_range_governor_tick`; bootstrap separately grants the pool subject its own `Admin` callback role.

## Prices and placement

The price is denominated in quote per unit of base. Each bin steps by a factor of `1 + BinStep / 1,000,000`. Exponentiation by squaring floors each multiplication to 28 places. A negative id uses the reciprocal of the positive power, floored to 28 places. Admissible ids satisfy both `abs(id) <= 200000` and a positive power at most 20000. Each price is fixed by its id. At most 64 bins can hold liquidity at once. The last free slot is reserved for the launchpad's fixed bin while that bin holds no liquidity: a deposit into any other new bin then fails with `TooManyBins`, so a full index cannot block a launchpad seed. Burning the final share releases the slot. The last LP retains any sub-unit residue as fee credit. Fee collection still works after retirement or reuse.

Base can be deposited at or above the active bin. Quote can be deposited at or below it. Both assets can be deposited together at the active bin. This applies from the first deposit and to the fixed launchpad bin. A positive transfer must cross the custody boundary. Configure the vault separately from each funding and receiving account.

## Fills and quotes

A base sale walks down the index. A quote sale walks up. The first visit loads the active bin or its nearest indexed neighbor in the trade direction. Every loaded bin consumes a visit. Available inventory is the reserve above its configured minimum, rounded down to the output asset’s scale. A fill can move on only after exhausting that inventory. The impact check uses the price of the original active bin. Insufficient input headroom, including headroom below one transferable unit, stops a fill at that bin. The final active id belongs to the last executed trade.

Net input is floored to 28 decimals, and output is floored to its asset scale. When a candidate exactly reaches or exceeds the available output, the inverse calculation ceilings the debit to the input asset’s scale. Input headroom is measured against the tradable reserve. An LP deposit tests the net reserve after its composition fee. A cap of zero disables the cap.

The pool's `quote_exact_in` previews the requested full or partial fill, including the minimum-output check. The router's `quote_direct` requests a full fill. They use the same plan as execution. The router also checks its pause flag. Each committed route emits `swap_executed` with the exact history record id, input, output, minimum and direction. Torii joins that event to the router history within the caller’s visible data spaces. The single-bin calculator `quote_bin` returns the payable output from the supplied reserves, fee, floors and cap. A depleted, below-floor or input-capped bin returns zero. A read reflects the state at its execution height.

## Liquidity and fees

Each swap credits net input to reserves and the difference between gross and net to the input-side fee pot. Each position earns growth on its existing shares. For a deposit of value `v` into pre-deposit reserves of value `V` with supply `S`, the provisional share mint is `floor28(S * v / V)`. Both values use the exact weights `price * 10^28` for base and `10^28` for quote. The share calculation cancels their common scale before the final floor. The weighted values themselves must fit a Kotodama quantity. The reference model checks up to 128 bits of native units per asset. An initial mint floors the deposit’s quote value to 28 places. The provisional pro-rata claim in each asset rounds down at its native scale. If that claim exceeds the deposit in one asset, the opposite asset's deposit less its claim is the implicit input. The composition fee equals that input times `fee_pips / (1000000 - fee_pips)`, rounded up at the paying asset's scale and capped at the deposited amount. Existing shares receive the fee, and the depositor's final mint uses the net contribution.

A position holds no shares or at least `0.000000000001` (10^-12) shares. A mint or a partial burn that would leave less fails with `InvalidShares`; burning all shares is always allowed by this rule. Without it a bin with a few share ticks could be made so expensive per tick that a later deposit loses value to rounding.

Redemption pays native-scale pro-rata amounts from the reserves and preserves fee credit even on a full burn. A burn that would pay zero in both assets is rejected. When the last holder burns all shares, any sub-atom principal left in the reserves stays separate from the old positions’ fee claims. Collection floors each payable amount to its own scale and debits only its pot. Growth and credit arithmetic floor at scale 28. Fractional credit stays on the position. Unassigned rounding dust stays in the bin. Bootstrap liquidity defaults place a quote-only bin one id below the active bin and a base-only bin one id above it.


## Deployment binding

The release bundle activates one pool and binds its router and launchpad executor to that address. Its manifest installs the literal pre-commit trigger `soraswap_range_governor_tick`. Core registers trigger ids globally within the State, so a second simultaneous activation of this artifact in that State would collide. A different-address cutover must account for LP principal and outstanding fee claims, then release the old trigger id through the governed contract lifecycle before activating the replacement. Concurrent pool instances require distinct native trigger identities and matching caller bindings.
