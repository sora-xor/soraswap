# Batch AMM Interface

Contract: `contracts/batch_amm/epoch_auction.ko`

Entrypoints:
- `hajimari(base_asset, quote_asset, custody_account, guardian)`
- `main() -> int`
- `enter_paused()`
- `exit_paused()`
- `configure_epoch(epoch_id, start_slot, end_slot, lower_tick, upper_tick, tick_step, max_orders)`
- `submit_order(order_id, side, amount, limit_tick)`
- `cancel_order(order_id)`
- `close_epoch()`
- `native_epoch_auction_close()`
- `settle_order(order_id) -> quantity`
- `epoch_state() -> (int, int, int, int, int, int, int, int, int, quantity, int)`
- `auction_config() -> (int, int, int)`
- `order_state(order_id) -> (int, int, int, quantity, int, int, quantity, quantity, quantity)`

Trigger:
- `soraswap_epoch_auction_close`
- Kind: `on time pre_commit; repeats indefinitely;`
- Callback: `native_epoch_auction_close`
- Metadata defaults include `__enabled=false`; `configure_epoch` enables it and the native close path disables it after the epoch closes or if no active epoch remains. It stays enabled while a close is unfinished, so each later block continues the same close.

Notes:
- Default deployment config uses `xor#universal` as base and `n3x#soraswap.universal` as quote.
- Custody and pause authority are immutable after `hajimari(...)`; the caller cannot rebind the contract after deployment.
- Side `1` is a quote-escrowed bid; side `2` is a base-escrowed ask.
- Closing scans bounded price ticks, stores one uniform clearing tick, and leaves settlement user-driven.
- Closing can take several calls. One `close_epoch` call or trigger run evaluates the next price of the grid, or the next two if the epoch has at most 32 order rows (canceled ones included), and stores its place in the `EpochSweep*` fields. The call after the last price closes the epoch. Field 2 of `epoch_state` stays `1` until then, so a successful `close_epoch` does not by itself mean that the epoch is closed. A grid of 21 prices needs 12 calls with up to 32 rows. More than 32 rows on a 64-price grid need 65 calls, which is the maximum. The trigger runs once per block. An empty epoch closes in the first call.
- Orders cannot be submitted or cancelled from `epoch_end_slot` on, so the result does not depend on how the calls split the grid or on who sends them. `settle_order` works only once the epoch is closed.
- Each tick has a minimum payable lot. Divide the smallest quote unit by the tick price and round up to base precision. Each order's base capacity rounds down to a multiple of this lot, so a positive fill always costs at least one quote unit. For example, at 0.5 with whole-unit assets, an ask for three base can sell two and reclaim one. Orders smaller than one lot keep their full refund.
- Clearing maximizes matched base, then minimizes the absolute difference between bid and ask capacities. Ties use the midpoint of the first and last winning ticks, rounded down to the grid. When the lot size changes and that midpoint loses on volume or imbalance, the first winning tick clears. If no tick can match one lot, both sides receive full refunds.
- Settlement allocates whole lots pro rata in index order. An order reusing a cancelled order's slot takes that slot's position. Each order receives the difference between consecutive cumulative fills rounded down to whole lots. Quote debits and credits use the difference between those cumulative fills priced and rounded down at quote precision. Settling in any order distributes the same totals on both sides. Non-crossing and unfilled balances are refunded through `settle_order`.
- Closed epoch clearing data is retained by epoch id, so unsettled prior-epoch orders settle against their own epoch even after a later epoch is configured.
- `cancel_order` is scoped to the order's epoch and only succeeds while that epoch is active. A cancelled order gives its place back: `EpochOrderCount` (field 8 of `epoch_state`) counts the orders that are still live, and the next `submit_order` reuses the cancelled order's index slot. An epoch therefore never spans more than `max_orders` indexes, which keeps every order inside the 64-step clearing and settlement scans.
- The order index is global and only grows. `configure_epoch` records the next free index as the new epoch's first index and never resets the counter, so a later epoch cannot overwrite the index entries that unsettled orders of earlier epochs settle against.
- The custody account cannot trade. `submit_order` by the custody account fails with `SelfTransfer` (36), because its escrow would move nothing and its fill would be paid from other traders' escrow.
