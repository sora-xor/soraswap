# DLMM Hooks Interface

Contract: `contracts/dlmm_hooks/hook_manager.ko`

Entrypoints:
- `hajimari(base_asset, quote_asset, custody_account, router_contract, guardian)`
- `main() -> int`
- `configure_hook_policy(hook_id, phase, max_fee_pips, enabled)`
- `configure_trigger_twamm(cadence_slots, max_orders_per_tick, enabled)`
- `configure_twamm_limits(min_slice_base, min_slice_quote, max_wait_slots, max_consecutive_skips)`
- `enter_withdrawal_only()`
- `exit_withdrawal_only()`
- `place_limit_order(order_id, hook_id, amount_in, min_out)`
- `record_execution(order_id, amount_in, amount_out)`
- `schedule_twamm(order_id, total_in, slice_in, input_is_base, min_total_out, start_slot, interval_slots)`
- `cancel_twamm(order_id) -> quantity`
- `remove_stale_twamm(order_id) -> quantity`
- `claim_twamm(order_id) -> quantity`
- `native_twamm_tick()`
- `hook_policy(hook_id) -> (int, int, int, int)`
- `quote_hooked_swap(order_id) -> (amount_in, min_out, executed_in, executed_out, enabled)`
- `twamm_order_state(order_id) -> (exists, total_in, remaining_in, executed_in, executed_out, claimed_out, next_slot, interval_slots, status)`
- `twamm_order_skips(order_id) -> (consecutive_skips, suspect)`
- `twamm_limits() -> (min_slice_base, min_slice_quote, max_wait_slots, max_consecutive_skips)`
- `twamm_trigger_state() -> (enabled, cadence_slots, max_orders_per_tick, scan_cursor, live_orders, last_tick_slot, last_tick_routed)`

Notes:
- Hook phases are `1` for dynamic fees, `2` for limit orders, and `3` for TWAMM.
- The hook manager is intentionally separate from `dlmm_pool` so pool math remains stable while hook policies evolve.
- Assets, custody, router, and guardian are immutable after `hajimari(...)`.
- `schedule_twamm(...)` is the canonical TWAMM scheduling entrypoint. It escrows the full input amount into the hook-manager contract subject before trigger execution can route slices.
- `soraswap_twamm_tick` is a bounded pre-commit trigger. Each tick handles at most `max_orders_per_tick` due orders and routes their slices through the bound DLMM router with the hook-manager contract subject as custody/trader.
- TWAMM calculates each slice's minimum as `min_total_out * amount_in / total_in`, rounded down once at 28 fractional digits. The final slice must also cover any remaining shortfall against `min_total_out`. Cancelled and removed orders may still claim already executed output.

## TWAMM orders

Statuses: `1` live, `3` finished, `4` cancelled by its owner, `5` removed as stale. Statuses `3`, `4` and `5` are claimable. Only live orders hold one of the 64 slots: finishing, cancelling or removing an order frees its slot, and a new order takes the lowest free slot.

Limits are set with `configure_twamm_limits` under `Admin` plus the owner check. Every value must be positive and the two slot counts at most 1,000,000, else `InvalidLimit`. `hajimari` sets the defaults:

| Limit | Default | Enforced |
| --- | --- | --- |
| `min_slice_base`, `min_slice_quote` | `1` unit of the order's input asset | when an order is placed and again at each tick |
| `max_wait_slots` | `7200` | when an order is placed |
| `max_consecutive_skips` | `32` | by `remove_stale_twamm` |

Admission (`schedule_twamm`):
- `start_slot` lies between the current slot and `max_wait_slots` after it, else `InvalidStartSlot`. `interval_slots` lies between `1` and `max_wait_slots`, else `InvalidInterval`.
- Every slice the order will route reaches the minimum for its input asset: `slice_in`, and the shorter final slice when `total_in` is not a multiple of `slice_in`. Otherwise `SliceBelowMinimum`.
- `total_in` and `slice_in` are payable in the input asset's smallest unit, which the router requires of every amount. Otherwise `InvalidAmount`.
- The custody account cannot place an order. A transfer of a positive amount from an account to itself is refused with `CustodySelfTransfer`, for escrow, refunds and payouts alike, so no recorded amount goes without its transfer.

Tick (`native_twamm_tick`):
- `configure_trigger_twamm` accepts a `max_orders_per_tick` of 1 to 16 (`InvalidMaxOrders`). The tick after a failed one marks a whole batch of orders in one call, and a larger batch can exhaust the memory of that call and stop TWAMM.
- By calculation, not measured on a network, one routed order costs about 10.5 million gas in nested-call charges out of a block budget of 50 million. A value above 4 can therefore exceed the budget when that many orders are due, and the tick then falls back to the one-order-at-a-time recovery described below.
- A tick is due `cadence_slots` after the last committed tick. `configure_trigger_twamm` and `exit_withdrawal_only` restart that clock at the current slot.
- The scan starts at a cursor that persists across ticks and moves past every order a tick handles, wrapping over the 64 slots. Orders not yet due are passed over without being counted. Over committed ticks every due order is handled within `ceil(live orders / max_orders_per_tick)` ticks.
- The scan stops once it has passed every slot that was occupied when the tick began, and a tick with no live order does not scan. This changes the cost of a tick, not the orders it handles or where the cursor ends.
- A due order whose slice is below the current minimum is skipped without a router call.
- Before its first router quote the tick reads `router_config()` once. If the router is paused or bound to other assets, the tick stops there and commits; no order is counted as skipped for that.
- The tick then asks `quote_direct(amount_in, input_is_base, 0)`, which runs the same swap the route would. If the quoted output is below the slice's minimum, the order is skipped: it stays live, its consecutive-skip count increases by one, and the tick goes on to the next order. Only a slice whose quote meets the minimum is routed, with that minimum. A routed slice resets the order's skip count. The routed output is checked against the same minimum (`InsufficientOutput`), which the router already enforces.
- A skip does not move the order's `next_slot`; the order is due again the next time the cursor reaches it.

Rejections inside the router or pool. Kotodama cannot catch a rejection raised in a nested call, and the quote itself rejects when the pool cannot fill the whole slice (no liquidity on that side, a partial fill, an output that rounds to zero). Such a rejection rolls back the whole tick. The damage is bounded as follows:
- A late tick makes no router call. It starts from the same cursor and counts only orders already due at the missed tick's scheduled height. It marks each routable order in that batch as a suspect, counts a skip and moves the cursor past it. An order that became due later keeps its skip count and waits for the next routing tick.
- A suspect is attempted in a tick of its own. If its quote returns, the mark is cleared. If that tick is rolled back too, the next tick counts one more skip for that order alone and moves on.
- An order that always rejects therefore costs two ticks each time the cursor reaches it and delays no other order beyond that. Its skips accumulate until anyone can remove it.
- A block in which the host does not run the trigger is read the same way and costs one tick that marks instead of routing.

Removal (`remove_stale_twamm`, callable by anyone): once an order's consecutive-skip count exceeds `max_consecutive_skips` (else `OrderNotStale`), the order ends with status `5`, its unrouted input returns to its owner and its slot is free. Raising a minimum above an existing order's slice makes that order skip at every tick and so become removable.

## Limit orders and hook policy

Limit orders do not escrow funds. `place_limit_order` records the request and `record_execution` records fills reported by the hook manager owner. Each fill needs positive input within the remaining order size (`InvalidAmount`) and positive output (`InsufficientOutput`). Cumulative output must reach `min_out * executed_in / amount_in`, rounded up to 28 fractional digits. The calculation credits earlier price improvements and enforces the full minimum at completion. A shortfall returns `InsufficientOutput` and leaves both totals unchanged. `HookPhase` and `HookMaxFeePips` are informational.

## Permissions

Nested input delegation uses `set_nested_transfer_permission(transfer_permission: Json, enabled: bool)` under `Admin` plus the contract's owner check. The method accepts only the native `CanTransferAsset` permission name and obtains the grantee from the artifact-pinned target's `execution_account() -> AccountId` view. `enabled` grants or revokes the exact source bucket. Native permission validation requires the source to be the executing contract subject; an owner's role does not authorize a foreign source or a definition-wide transfer token. Bootstrap grants only the configured base and quote buckets and verifies the target's effective permissions before unpausing.

Initialization grants the hook-manager owner exact `CanModifyTriggerMetadata` for `soraswap_twamm_tick`; bootstrap separately grants the hook subject its own `AssetOps` callback role.
