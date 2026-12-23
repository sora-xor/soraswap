# DLMM Hooks State Layout

Hook state is keyed by `hook_id`; limit orders and trigger-native TWAMM orders are keyed by `order_id`.

Tracked values:
- hook owner, phase, max fee, enabled flag
- limit-order owner, hook id, amount in, minimum output, and cumulative executed input/output
- trigger-native TWAMM config: owner, base/quote assets, contract subject, router contract, cadence, per-tick order cap (1 to 16), enabled flag, scan cursor, and last tick counters
- TWAMM limits: `TwammMinSliceBase`, `TwammMinSliceQuote`, `TwammMaxWaitSlots`, `TwammMaxConsecutiveSkips`
- TWAMM slots `1..64`: `TwammSlotOccupied`, `TwammOrderBySlot`, and each order's `TwammOrderSlot`; `TwammActiveOrderCount` is the number of occupied slots, changes only together with a slot, and bounds the tick's scan
- TWAMM orders: owner, input side, total/remaining/executed input, executed/claimed output, slice size, minimum total output, interval, next slot, status, `TwammOrderSkipStreak`, and `TwammOrderSuspect`

Tick fields:
- `TwammNextSlotCursor` is the first slot the next tick examines. A tick moves it to the slot after the last order it handled.
- `TwammLastTickSlot` is the slot of the last committed tick, or of the last `configure_trigger_twamm` or `exit_withdrawal_only` call. The next tick is due `TwammCadenceSlots` after it. A tick that runs later than that concludes that the tick before it did not commit.
- `TwammLastTickProcessed` is the number of slices the last committed tick routed.

Order fields:
- `LimitOrderExecutedIn` and `LimitOrderExecutedOut` increase together on each accepted report. Input cannot exceed `LimitOrderAmountIn`, and output must cover the executed fraction of `LimitOrderMinOut`.
- `TwammOrderStatus`: `1` live, `3` finished, `4` cancelled by its owner, `5` removed as stale. A slot is occupied only while its order is live.
- `TwammOrderSkipStreak` counts consecutive ticks that handled the order without routing a slice. Recovery counts only orders whose next slot was due by the missed tick. A routed slice sets the streak to `0`.
- `TwammOrderSuspect` is `1` after a tick that attempted the order did not commit, and `0` once a quote for the order returns.

Custody: per asset, the custody account holds the remaining input of the live orders whose input is that asset plus the executed and unclaimed output of the orders whose output is that asset.

An order finishes only when its executed output reaches the stored minimum total output. Cancelled and removed orders keep the aggregate minimum for audit and can claim already executed output.
