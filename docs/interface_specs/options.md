# Options Interface

Contract: `contracts/options/factory.ko`

Entrypoints:

- `hajimari(settlement_asset, factory_account, guardian, oracle_authority, stale_slots)`
- `enter_withdrawal_only()`
- `exit_withdrawal_only()`
- `configure_oracle_authority(oracle_authority)`
- `configure_oracle_stale_slots(stale_slots)`
- `sync_automation(executor, job_id, cadence_slots, backlog_cap, safe_mode)`
- `heartbeat(current_backlog, safe_mode)`
- `configure_trigger_lifecycle(cadence_slots, max_items_per_tick, enabled)`
- `withdraw_surplus(recipient, amount)`
- `sync_series(series_id, option_kind, max_notional, premium_bps, collateral_multiplier_bps, expiry_slot, strike_bps)`
- `configure_utilisation_guard(series_id, bump_activate_bps, bump_deactivate_bps, pause_threshold_bps, bump_percent_bps)`
- `fund_series_collateral(series_id, amount)`
- `withdraw_series_collateral(series_id, amount)`
- `close_series(series_id)`
- `buy_shout(series_id, notional) -> int`
- `buy_outperformance(series_id, notional) -> int`
- `settle_outperformance_series(series_id, final_mark, final_quote_mark, base_return_bps, quote_return_bps, oracle_slot, attestation_hash)`
- `settle_shout_series(series_id, final_mark_bps, oracle_slot, attestation_hash)`
- `publish_shout_mark(position_id, mark_price_bps, oracle_slot, attestation_hash)`
- `exercise_shout_position(position_id) -> quantity`
- `exercise_outperformance_position(position_id) -> quantity`
- `settle_expired_position(position_id) -> quantity`
- `native_lifecycle_tick()`
- `main() -> int`
- `factory_config() -> (AssetDefinitionId, AccountId, AccountId, int, int, int, int, int, int)`
- `oracle_stale_slots() -> int`
- `treasury_state() -> (quantity, quantity, quantity, quantity, quantity)`
- `series_state(series_id)`
- `series_guard(series_id) -> (int, int, int, int, int)`
- `series_collateral(series_id) -> (int, int, AccountId, quantity, int)`
- `live_series_count() -> int`
- `series_terms(series_id) -> (int, int)`
- `series_settlement(series_id)`
- `series_returns(series_id) -> (int, int)`
- `position_state(position_id)`
- `automation_state() -> (int, int, int, int, int, int, int)`
- `trigger_lifecycle_state() -> (int, int, int, int, int, int, int)`

Notes:

- The factory is the canonical first-release position, accounting, custody, and payout surface. It has no manager, vault, product, or `risk_vault` contract-address bindings.
- The first release computes and settles both product kinds in this factory. The former manager, vault, and product relay entrypoints are removed.
- A series' collateral comes from its writer, never from a buyer. `fund_series_collateral` moves `amount` from the caller into `factory_account` and adds it to the series' free balance. The first account to fund a round is recorded as its writer; any other account is refused with `WriterMismatch` (45) while the writer has a free balance or an open position behind it. A writer whose free balance is zero and who has no open position gives up the seat. Funding needs an open series: status 1 and a block height below the expiry slot.
- `buy_shout` and `buy_outperformance` derive premium and collateral from the configured series. The buyer pays the premium only. The collateral is taken from the series' free balance and reserved for the position; a purchase whose collateral exceeds the free balance fails with `InsufficientCollateral` (46). The premium is added to the writer's free balance. The factory takes no protocol fee. Purchases fail with `InsufficientReserve` (39) if the live account balance does not back the reserved collateral plus the writers' free balances.
- `withdraw_series_collateral` pays the writer up to the series' free balance: collateral no open position reserves, premiums, and collateral that settlements released. It is refused with `WriterMismatch` (45) for any other account and with `InsufficientCollateral` (46) above the free balance. Reserved collateral cannot be withdrawn.
- Funding and buying need risk-on mode. Exercise, expiry settlement, writer withdrawal and `close_series` work in withdrawal-only and safe mode.
- A transfer between one account and itself is refused with `InvalidAuthoritySeparation` (42): the custody account can neither write nor buy, and it cannot be the surplus recipient.
- The configured `oracle_authority` submits typed series returns and shout marks and must be distinct from the owner, guardian, and custody accounts. The account transaction signature binds the entrypoint and typed arguments; no contract attempts to decode relayed JSON bytes.
- The typed oracle account publishes a fresh shout mark before exercise. Only the recorded position owner can exercise, and exercise consumes the latest fresh stored mark; users never provide oracle data in their exercise transaction. `publish_shout_mark` and `exercise_shout_position` are refused with `SeriesExpired` (29) from the series' expiry slot on, even while the last mark is still fresh: after expiry the series' final mark settles every open shout position through `settle_expired_position`.
- Every series has one final result, published by the oracle authority once the expiry slot is reached: `settle_outperformance_series` for kind 2 and `settle_shout_series` for kind 1. Each is refused with `PositionKindMismatch` (37) on a series of the other kind, and a settled series takes no second result.
- `settle_expired_position` settles any open position against its series' final result, for any caller holding `AssetOps`; it needs no publication for the position. It fails with `SeriesNotExpired` (30) until the series has its result. The payout goes to the recorded position owner. An outperformance position is owed the outperformance formula. A shout position is owed `notional * (max(locked level, final mark) - strike) / 10_000`, or nothing when that is not positive; the locked level is the highest mark published for the position and is zero for a position that never had one, so such a position is owed the final mark over the strike. `exercise_outperformance_position` is the same settlement restricted to the position owner.
- For shout exercise and expiry, take the positive part of the higher of the recorded floor and selected mark minus the strike. If that rate reaches the collateral multiplier, pay the stored lock directly. Otherwise round `notional × intrinsic_bps / 10,000` down once at the settlement scale. This avoids overflow from an uncapped quote above the funded lock. The payment, unused collateral and updated balances must still fit. See the [shout settlement proof](../../formal/README.md#shout-settlement) and [accounting bounds](../../formal/README.md#options-accounting-at-settlement-precision).
- For outperformance, take the positive part of the base return minus the quote return, both in basis points. At 10,000 bps or more, pay the recorded lock. Below that threshold, round `notional × spread_bps × collateral_multiplier_bps / 100,000,000` down once at the settlement scale. The [settlement proof](../../formal/README.md#outperformance-settlement) assumes the original multiplier and asset scale stay fixed while the position is open.
- Outperformance and shout payout formulas are computed inside the factory. A payout is capped at that position's collateral and transferred to the recorded owner. The rest of the position's collateral is added to the writer's free balance. Settlement does not read the custody balance, so the caller needs no ledger permission on the custody account.
- `withdraw_surplus` pays the owner only what the custody account holds above the reserved collateral plus the writers' free balances. Collateral and premiums are never surplus. Every flow through the entry points keeps that excess at zero; it is positive only for assets sent to the custody account directly. The ledger applies a transfer only after the whole transaction has run, so the custody balance still includes whatever the factory has already paid in the same transaction. The factory therefore refuses `withdraw_surplus` with `InsufficientReserve` in a slot in which it has already paid out of custody, for example an exercise payout, a writer withdrawal or an earlier surplus withdrawal. Repeat the call in a later slot.
- `series_guard` returns the activation, deactivation and pause thresholds, the premium increase (all in basis points), and whether the increase is active (`1` or `0`). The increase turns on at or above activation and turns off at or below deactivation. Between thresholds it keeps its previous state. Equal thresholds turn it on at equality. An activation threshold of zero disables the increase. A guard change reevaluates the current utilisation immediately.
- A purchase pays the premium in effect before that purchase. The factory rounds the base premium down to settlement precision, then applies the active percentage increase to that rounded amount and rounds the increase down separately. For example, with the default thresholds, reaching 80% utilisation activates the increase for the next purchase. After exercise reduces utilisation to 70%, that increase still applies until utilisation falls to 60% or less. A purchase that would exceed the pause threshold is refused.
- `series_terms` returns the expiry slot and strike of the current round.
- `sync_series` on an existing series starts a new round. It fails with `SeriesCapacity` (31) while any position of the previous round is still open, because an open position keeps the series' open notional above zero. It pays the previous round's writer the whole free balance and clears the writer, so collateral posted under one set of terms is never exposed to another. It clears the previous round's settlement: the ready flag, both final marks, both final returns, the shout final mark, the attestation hash and the last settlement slot. Settlement of a position of the new round fails with `SeriesNotExpired` (30) until the oracle settles that round. The series' oracle slot is kept as a replay floor, so the new round's result must carry a later oracle slot than the previous round's.
- At most 64 series are live. A series is live from `sync_series` until it is closed (status 0). A series is closed, and its slot freed, once it has expired with no open position and no writer balance: by the settlement or writer withdrawal that empties it, or by `close_series`. `close_series` is open to any caller holding `AssetOps`; it needs the expiry slot to be reached (`SeriesNotExpired`, 30) and no open position (`SeriesCapacity`, 31), pays the writer whatever free balance is left, and fails with `SeriesInactive` (28) on a closed series. `sync_series` on a new or closed series id takes a slot and fails with `SeriesLimit` (33) when 64 are live. Closed series keep their record: `series_state` still reports them, and `series_collateral` reports status 0.
- `native_lifecycle_tick` walks the live series list, not the series id space, so it reaches every live series whatever its id. Each tick visits up to `max_items_per_tick` live series once, continuing from the previous tick's position, and marks an open series whose expiry slot has passed as expired (status 2). With `max_items_per_tick` 64 one tick visits every live series. The tick only reports expiry: settlement, `close_series` and writer withdrawal accept an expired series whether or not a tick has seen it. The cursor in `trigger_lifecycle_state` is the next position in the live list.
- `series_collateral` returns the series status (0 closed, 1 open, 2 expired, 3 settled), whether the round has a writer, the writer (the custody account when there is none), the writer's free balance and the shout final mark. `treasury_state` keeps its shape; its third value is the surplus as defined above.

Premiums, collateral and exercise payouts round down at the registered settlement asset’s precision. A premium below one settlement unit cannot open a position.
