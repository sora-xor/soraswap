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
- Metadata defaults include `__enabled=false`; `configure_epoch` enables it and the native close path disables it after the epoch closes or if no active epoch remains.

Notes:
- Default deployment config uses `xor#universal` as base and `n3x#soraswap.universal` as quote.
- Custody and pause authority are immutable after `hajimari(...)`; the caller cannot rebind the contract after deployment.
- Side `1` is a quote-escrowed bid; side `2` is a base-escrowed ask.
- Closing scans bounded price ticks, stores one uniform clearing tick, and leaves settlement user-driven.
- At the clearing tick, settlement allocates base units pro rata in submission order. Each order receives the difference between consecutive cumulative fills rounded down at base precision. Quote debits and credits use the same difference at quote precision. Settling in any order distributes the same totals on both sides. Non-crossing and unfilled balances are refunded through `settle_order`.
- Closed epoch clearing data is retained by epoch id, so unsettled prior-epoch orders settle against their own epoch even after a later epoch is configured.
- `cancel_order` is scoped to the order's epoch and only succeeds while that epoch is active.
