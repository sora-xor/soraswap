# Perps Interface

Contract: `contracts/perps/perps_engine.ko`

## Construction

- `hajimari(collateral_asset: AssetDefinitionId, custody_account: AccountId, oracle_account: AccountId)`
- `main() -> int` (view)

Construction records the deployer as owner, starts the engine in withdrawal-only mode, and requires the owner, custody account, and oracle account to be three distinct accounts.

## Lifecycle and control entrypoints

- `sync_automation(executor, funding_job_id, liquidation_job_id, cadence_slots, backlog_cap, safe_mode)`
- `configure_trigger_lifecycle(cadence_slots, max_items_per_tick, enabled)`
- `native_lifecycle_tick()`
- `enter_withdrawal_only()`
- `exit_withdrawal_only()`
- `configure_oracle_account(oracle_account)`
- `configure_market_change_delay(delay_slots)`
- `fund_collateral_pool(amount) -> int`
- `withdraw_collateral_surplus(recipient, amount) -> int`
- `claim_funding_owed(position_id) -> int`

`configure_oracle_account` and surplus withdrawals are owner-only and require withdrawal-only mode. Oracle rotation must preserve account separation. Funding transfers collateral from the caller to the configured custody account. A surplus withdrawal cannot consume margin reserved for open or queued positions, any market's funding balance, or the funding receipts still owed to positions: an amount above the general surplus less `PerpsFundingOwedTotal` is rejected with `CollateralPoolSettle`. `claim_funding_owed` is described under Funding.

### Liveness without the owner

No path that keeps positions safe waits on the owner. The oracle account publishes prices, the lifecycle trigger runs `native_lifecycle_tick` (no owner check), and the executor bound by `sync_automation` runs `run_liquidation_pass`. Neither reads a heartbeat, and a heartbeat does not expire. `heartbeat` stays owner-only: its backlog and safe-mode values are owner settings that gate new risk. Safe mode also stops the lifecycle tick, so while the owner keeps it on, liquidations run only through `run_liquidation_pass`, by the owner or the bound executor.

### Emergency modes

Withdrawal-only mode (`enter_withdrawal_only`, also the state after construction) and automation safe mode (`sync_automation`, `heartbeat`) block new risk only. `run_liquidation_pass` runs in both modes, so every exit stays open in both.

| Entrypoint | Withdrawal-only or safe mode |
| --- | --- |
| `open_position` | refused (`WithdrawalOnly`, `AutomationSafeMode`) |
| `modify_position`, size increase | refused |
| `modify_position`, margin withdrawal (`margin_delta < 0`) | refused |
| `remove_margin` | refused |
| `modify_position`, size reduction or margin top-up | available |
| `add_margin` | available |
| `close_position` | available |
| `run_liquidation_pass` | available |
| `claim_funding_owed` | available |
| `native_lifecycle_tick` | runs in withdrawal-only mode, skips in safe mode |

The per-market guards (`active`, guard flags, backlog and stress limits, utilisation clamp, open-interest cap) apply to `open_position` and to a size increase only. They never block a reduction, a top-up or a close. Pausing a market (`active = 0`) also stops its funding, but `native_lifecycle_tick` and `run_liquidation_pass` still scan its positions, so a paused market can be liquidated.

## Market and oracle entrypoints

- `register_market(asset, max_leverage_bps, maintenance_margin_bps, liquidation_fee_bps, open_interest_cap, funding_bps, funding_interval_slots, oracle_stale_slots, backlog_limit, utilisation_clamp_bps, liquidation_stress_limit) -> int`
- `update_market(market_id, max_leverage_bps, maintenance_margin_bps, liquidation_fee_bps, open_interest_cap, funding_bps, funding_interval_slots, oracle_stale_slots, backlog_limit, utilisation_clamp_bps, liquidation_stress_limit, guard_flags, active)`
- `publish_market_oracle(market_id, mark_price_bps, index_price_bps, confidence_bps, oracle_slot, status_flags, attestation_hash) -> int`
- `heartbeat(market_id, current_backlog, safe_mode)`

Oracle publication uses typed arguments and is accepted only from the configured oracle account with the `Oracle` permission. Publications require positive mark and index prices, confidence in `0..2_500` bps, `status_flags = 0`, a positive attestation identifier, a strictly increasing slot, and a slot fresh relative to `block_height()` and the market threshold. The account-authenticated transaction is the attestation boundary; there is no secondary JSON payload or contract-local signature decoder.

Market registration and updates share the same risk-parameter validation:

- `max_leverage_bps > 10_000` (`InvalidLeverageCap`).
- `maintenance_margin_bps > 0` and `maintenance_margin_bps * max_leverage_bps < 100_000_000` (`InvalidMaintenanceMargin`). The maintenance margin is strictly below `100_000_000 / max_leverage_bps` bps, the initial margin fraction of a position opened at the leverage cap: below `2_000` bps at a cap of `50_000` (5x).
- `0 <= liquidation_fee_bps <= maintenance_margin_bps` (`InvalidLiquidationFee`). The fee is a fraction of the liquidated position's margin.
- `0 <= funding_bps <= 10_000` (`InvalidFundingRate`). One funding interval charges at most the whole premium of the mark over the index price. A shorter time charges its share of the interval.
- The open-interest cap is positive; funding interval, stale, backlog, stress, and guard values are non-negative; the utilisation clamp is in `0..10_000`; and `active` is binary.

### Market terms and the change delay

`update_market` replaces all settings of a market in one call.

- The settings that only gate new risk apply at once: open-interest cap, oracle stale slots, backlog limit, utilisation clamp, liquidation stress limit, guard flags and `active`.
- The terms an open position depends on are the leverage cap, the maintenance margin, the liquidation fee, the funding rate and the funding interval. A request tightens them if it lowers the leverage cap, raises the maintenance margin, the liquidation fee or the funding rate, or shortens the funding interval.
- A request that tightens any term is held back as a whole. The five requested terms are stored as pending and take effect at `block_height() + PerpsMarketChangeDelaySlots`, counted from the request. Until then the old terms stay in force for every position and every liquidation.
- Pending terms are put into force by the first call at or after the activation slot that reads the terms: `open_position`, `modify_position`, `remove_margin`, `close_position`, `run_liquidation_pass`, `sync_funding`, `update_market`, or `native_lifecycle_tick` when it reaches the market. That call already runs under the new terms. Views show the stored terms, so `market_state` shows the old terms until such a call succeeds; `market_pending_state` shows what is scheduled and for which slot.
- A request that tightens nothing applies at once and drops a pending change. A request that restates the pending terms keeps their activation slot. Any other tightening request replaces the pending terms and starts a new delay.

`configure_market_change_delay` is owner-only. The delay is `7_200` slots after construction and cannot be set below `3_600` slots (`InvalidChangeDelay`). A new delay applies to requests made after it is set. Slots are block heights.

## Trading and liquidation entrypoints

- `open_position(market_id, size, margin, requested_leverage_bps) -> int`
- `modify_position(position_id, size_delta, margin_delta, requested_leverage_bps) -> int`
- `add_margin(position_id, amount) -> int`
- `remove_margin(position_id, amount) -> int`
- `sync_funding(market_id) -> int`
- `run_liquidation_pass(market_id, max_positions) -> int`
- `close_position(position_id) -> int`

`open_position` also rejects with `OpenInterestCap` if the market already has 1,000,000,000 active positions or the stored count is negative. This bound keeps each position in its own market's index range. Closing or liquidating a position frees a slot.

Risk-bearing operations consume the latest typed oracle state and reject missing, stale, or degraded data. Requested leverage `0` selects the market maximum; negative values and values above the market maximum are rejected.

### Margin and PnL

All amounts are integers in the collateral asset's units. Prices are in bps, so `10_000` is a price of 1.

- Notional: `|size| * mark_price_bps / 10_000`, rounded up.
- Initial margin: `notional * 10_000 / leverage_bps`, rounded up.
- Maintenance margin: `notional * maintenance_margin_bps / 10_000`, rounded up.
- PnL: `size * (mark_price_bps - entry_price_bps) / 10_000`, rounded toward minus infinity. A fractional profit is dropped and a fractional loss is charged as a whole unit.
- Equity: margin plus PnL plus the funding not yet settled.

Both requirements are evaluated at the mark price of the call that checks them: `open_position`, `modify_position` and `remove_margin` for initial margin, and `modify_position`, `remove_margin`, `close_position` on a queued position and both liquidation paths for maintenance margin. `open_position` rejects with `InsufficientInitialMargin`, `modify_position` and `remove_margin` with `InitialMargin`, and a position left under maintenance with `MaintenanceMargin`.

Withdrawing margin requires the initial margin on the position by either path. `remove_margin` checks the remaining margin at the market's leverage cap and `modify_position` with a negative `margin_delta` checks it at the requested leverage. Both require equity at or above maintenance. After funding settlement, the paid portion of a receipt is already in margin. Only the outstanding portion is added to equity. An outstanding receipt cannot satisfy the initial margin requirement.

### Funding

Each market has a cumulative funding index. It is advanced to the current slot by `native_lifecycle_tick` when it processes the market with a fresh oracle publication, and by `open_position`, `modify_position`, `remove_margin`, `close_position` and `run_liquidation_pass` before they settle funding or change a size. A position therefore earns and pays only for the slots it was open:

- The rate for one whole interval is `funding_bps * (mark_price_bps - index_price_bps) / 10_000`, truncated toward zero, at the prices of the call that advances the index. `sync_funding` returns the same rate for the latest publication; it charges nothing and does not move the index.
- An advance adds `rate * min(slots since the last advance, funding_interval_slots) / funding_interval_slots`. An interval of `0` counts as one slot. The index holds whole bps; the part below one bps is carried in `PerpsMarketFundingRemainder` to the next advance, in units of `1 / funding_interval_slots` bps, so splitting the slots over several advances changes nothing. A change of terms resets that part to `0`, which drops less than one bp. Several advances in one slot add nothing after the first. Slots are counted from the market's registration.
- One advance covers at most one interval. If no call reaches the market for longer than that, the slots beyond one interval accrue nothing. A tick processes one market, so with several markets each market is reached once per round of ticks.
- Nothing accrues while the lifecycle is disabled, while automation safe mode is on, or while the market is inactive. A call made meanwhile still moves the slot of the last advance, so those slots are not charged later. If no call reaches the market until funding resumes, the next advance can include up to one interval of them.
- No call accrues on a stale oracle publication: the tick skips the market and the other calls reject.
- Signed pending funding is `floor(size * (settled_index - market_index) / 10_000) + PerpsPositionFundingOwed`. A positive result increases equity. A negative one reduces it. If the index rises, a long pays and a short receives before outstanding receipts are added. Flooring rounds fractional payments up and fractional receipts down.

Funding is settled against the margin at the start of `modify_position`, `remove_margin`, `close_position` and a liquidation, and in `add_margin` after the top-up is added:

- A payment leaves the margin for the market's funding balance.
- A receipt, with any receipt still owed, comes out of the market's funding balance first and then out of the general surplus. The part the two cannot cover stays owed to the position (`PerpsPositionFundingOwed`): it counts in the equity and is paid by the next settlement the two can cover. Receipts are settled lazily, so a receiver that settles before the payers of its market find an empty balance; the payers' payments pay it later.
- A payment larger than the margin is left pending. It counts in the equity, so the liquidation checks see it, and it comes out of the payout of a close or a liquidation. What the pool then keeps of the margin goes to the funding balance, up to the payment. `modify_position` and `remove_margin` reject with `InsufficientMargin` until `add_margin` covers it.

At a close or a liquidation the payout includes the receipt still owed, within the payout cap. The part of the receipt the payout does not cover stays owed to the closed position. `claim_funding_owed(position_id)` pays it to the position owner, out of the market's funding balance and then the general surplus, as far as they cover it, and returns the amount paid. Anyone may push a claim, in any mode. It rejects a position that is not closed or liquidated (`PositionNotClosed`), one owed nothing (`NoFundingOwed`) and a claim nothing can pay yet (`FundingOwedUnfunded`).

A market's funding balance (`PerpsMarketFundingBalance`) is the funding its positions paid in that has not been paid out as receipts. It stays in the pool for the positions of that market that are owed funding, and nothing else draws on it. When the market's open interest reaches zero, by a close or a liquidation, no position of that market is open: the balance is kept up to the receipts still owed to its closed positions (`PerpsMarketFundingOwed`) and the rest returns to the general surplus. Another market's balance is not touched. `PerpsFundingBalanceTotal` is the sum over all markets. The general surplus is the pool balance less the reserved margin less that sum. Profits, keeper rewards and residuals beyond a position's margin, the funding receipts a funding balance cannot cover, and `withdraw_collateral_surplus` are paid from the general surplus. `funding_balance_state` returns the sum of the funding balances and the general surplus. `PerpsFundingOwedTotal` is the sum of the receipts still owed; the owner may withdraw the general surplus less that sum, which `funding_owed_state` returns.

The liquidation scans do not settle funding for positions they leave open; they compare equity, which includes the pending funding, with the maintenance margin. `PerpsPositionFundingAccrued` is the funding settled so far, receipts positive.

### `modify_position`

`modify_position` changes the size and the margin of an open position at the current mark price and returns the resulting margin. Funding is settled first. The size keeps its sign and stays non-zero: a `size_delta` that closes or flips the position is rejected with `UseClosePosition`.

- Size reduction. The PnL of the closed part is realised at the mark price. A profit is paid to the caller out of the general surplus, capped by it exactly as `close_position` caps it; the uncovered part is not paid later. A loss is taken out of the position's margin and stays in the pool as surplus, as a loss on `close_position` does. A loss larger than the margin is rejected with `InsufficientMargin`; add margin first or close. The entry price of the remaining size is unchanged. `PerpsPositionRealizedPnl` accumulates the settled amount.
- Size increase. The entry price becomes the size-weighted average of the old entry price and the mark price, rounded up for a long and down for a short, so rounding can reduce existing PnL but cannot increase it at the same mark.
- Margin. `margin_delta` applies after the PnL of a reduction is realised. The resulting margin must be positive (`InvalidResultingMargin`).

A size increase and a margin withdrawal require the initial margin on the resulting size at the requested leverage. A reduction that withdraws nothing does not. Every change must leave equity at or above the maintenance margin of the resulting size.

Position IDs are contract-assigned integers. `run_liquidation_pass` is the canonical keeper liquidation path. The first unhealthy pass queues a position, a later healthy pass recovers it, and a later unhealthy pass liquidates it once the queued slot is older than the current slot. After funding settlement, the payout budget is the position's margin plus general surplus. A keeper receives the configured fee on the remaining margin, capped at that margin, even if equity is negative. The position owner receives the smaller of positive equity after the keeper fee and the remaining budget. Only unpaid funding can remain claimable, up to the unpaid part of the requested residual. The native lifecycle path uses the same budget with zero keeper reward.

Both scans select up to four distinct active position IDs in circular order before processing any liquidation. Each selected position is evaluated once, even if an earlier liquidation changes its slot. A partial scan resumes at the first unscanned position. A full scan resets the cursor to zero.

## Views

- `engine_config() -> (AssetDefinitionId, AccountId, AccountId, int, int, int, int, int, int)`
- `collateral_pool_state() -> (AccountId, int, int, int)`
- `market_state(market_id) -> (int, int, int, int, int, int, int, int, int, int, int, int, int)`
- `market_pending_state(market_id) -> (int, int, int, int, int, int, int)`
- `market_funding_state(market_id) -> (int, int, int, int)`
- `funding_balance_state() -> (int, int)`
- `market_oracle_state(market_id) -> (int, int, int, int, int)`
- `position_state(position_id) -> (int, int, int, int, int, int, int, int, int, int, int)`
- `position_funding_state(position_id) -> (int, int, int)`
- `position_funding_owed(position_id) -> int`
- `funding_owed_state(market_id) -> (int, int, int)`
- `position_liquidation_state(position_id) -> (int, int, int)`
- `liquidation_state(market_id) -> (int, int, int, int, int, int, int)`
- `risk_state(market_id) -> (int, int, int, int, int, int, int, int)`
- `automation_state() -> (int, int, int, int, int, int, int)`
- `trigger_lifecycle_state() -> (int, int, int, int, int, int, int)`

Exact tuple ordering is documented in `docs/state_layouts/perps.md`.

## Collateral and dataspace model

The engine owns its collateral accounting and transfers the configured asset directly through the custody account in universal dataspace `0`. `PerpsCollateralPoolBalance` tracks collateral controlled by that account for this engine, while `PerpsReservedMargin` tracks the portion owed to live positions. Every mutation preserves `pool balance >= reserved margin`. The custody account cannot call a collateral-collection path or receive a positive settlement, preventing a skipped self-transfer from changing internal accounting without moving assets.

Closing and liquidation payouts are capped to the position's margin plus the current general surplus, and the profit a size reduction realises is capped to the general surplus. This permits funded profit payouts without consuming another position's reserved margin or the funding owed to other positions. Any uncovered profit is intentionally not minted or borrowed. An uncovered funding receipt is not dropped: it stays owed, as described under Funding. Margin settlement and reserve release occur atomically in the same transaction.

Every change of `PerpsCollateralPoolBalance` is one ledger transfer of the same amount into or out of the custody account. After any sequence of opens, modifications, margin changes, funding settlements, closes and liquidations, the collateral this engine holds in custody therefore equals `PerpsCollateralPoolBalance`, and `PerpsReservedMargin` is the sum of the margins of all open and queued positions. The rest of the pool balance is the surplus. It holds the funding balances, whose sum never exceeds it, and the general surplus. Funding moves collateral between a position's margin and the surplus only; it never moves the pool balance.

The public surface consists only of the typed initialization, administration, funding, trading, lifecycle, and view entrypoints listed above.

## Native lifecycle

`soraswap_perps_lifecycle_tick` is registered on `schedule(start_ms: 80000, period_ms: 120000)` and is disabled at construction. When enabled, the contract also enforces its configured slot cadence, processes one market per tick and at most four of its positions, consumes only a fresh cached oracle publication, puts due market terms into force, advances the market's funding index, runs the liquidation scan, and never invents a price. An inactive market is scanned too, without funding.

Initialization grants the perps owner exact `CanModifyTriggerMetadata` for `soraswap_perps_lifecycle_tick`; bootstrap separately grants the perps subject its own `AssetOps` callback role.
