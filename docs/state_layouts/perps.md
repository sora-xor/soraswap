# Perps State Layout

## Singleton state

- `PerpsInitialized`
- `PerpsOwner`
- `PerpsCollateralAsset`
- `PerpsCustodyAccount`
- `PerpsCollateralPoolBalance`
- `PerpsReservedMargin`
- `PerpsWithdrawalOnly`
- `PerpsOracleAccount`
- `PerpsAutomationExecutor`
- `PerpsFundingJobId`
- `PerpsLiquidationJobId`
- `PerpsAutomationCadence`
- `PerpsAutomationBacklogCap`
- `PerpsAutomationBacklog`
- `PerpsAutomationSafeMode`
- `PerpsLifecycleCadenceSlots`
- `PerpsLifecycleMaxItems`
- `PerpsLifecycleEnabled`
- `PerpsLifecycleNextSlot`
- `PerpsLifecycleMarketCursor`
- `PerpsLifecycleLastSlot`
- `PerpsLifecycleLastProcessed`
- `PerpsNextMarketId`
- `PerpsNextPositionId`
- `PerpsMarketChangeDelaySlots`
- `PerpsFundingBalanceTotal`
- `PerpsFundingOwedTotal`

`PerpsCollateralPoolBalance` is the engine's accounted collateral in `PerpsCustodyAccount`; `PerpsReservedMargin` is the portion reserved for live positions. The invariant is `PerpsCollateralPoolBalance >= PerpsReservedMargin`. All ledger transfers use universal dataspace `0`.

## Per-market maps

- `PerpsMarketAsset`
- `PerpsMarketActive`
- `PerpsMarketOpenInterest`
- `PerpsMarketOpenInterestCap`
- `PerpsMarketMaxLeverageBps`
- `PerpsMarketMaintenanceMarginBps`
- `PerpsMarketLiquidationFeeBps`
- `PerpsMarketFundingBps`
- `PerpsMarketFundingIntervalSlots`
- `PerpsMarketOracleStaleSlots`
- `PerpsMarketBacklogLimit`
- `PerpsMarketUtilisationClampBps`
- `PerpsMarketLiquidationStressLimit`
- `PerpsMarketLastMarkPrice`
- `PerpsMarketLastIndexPrice`
- `PerpsMarketLastConfidenceBps`
- `PerpsMarketLastOracleSlot`
- `PerpsMarketLastOracleAttestationHash`
- `PerpsMarketGuardFlags`
- `PerpsMarketQueuedLiquidations`
- `PerpsMarketActivePositionCount`
- `PerpsMarketScanCursor`
- `PerpsMarketLastPassScanned`
- `PerpsMarketLastPassQueued`
- `PerpsMarketLastPassRecovered`
- `PerpsMarketLastPassLiquidated`
- `PerpsMarketLastNativeFundingDelta`
- `PerpsMarketLastNativePassSlot`
- `PerpsMarketFundingIndex`
- `PerpsMarketFundingRemainder`
- `PerpsMarketFundingSlot`
- `PerpsMarketFundingBalance`
- `PerpsMarketFundingOwed`
- `PerpsMarketPendingActivationSlot`
- `PerpsMarketPendingMaxLeverageBps`
- `PerpsMarketPendingMaintenanceMarginBps`
- `PerpsMarketPendingLiquidationFeeBps`
- `PerpsMarketPendingFundingBps`
- `PerpsMarketPendingFundingIntervalSlots`

`PerpsMarketFundingBalance` is the funding the market's positions paid in that has not been paid out as receipts; when the market's open interest reaches `0` it is cut to `PerpsMarketFundingOwed`, the receipts still owed to the market's positions, if it is larger, and `PerpsFundingBalanceTotal` is the sum of it over all markets. `PerpsMarketFundingIndex` is the market's cumulative funding rate in whole bps, `PerpsMarketFundingRemainder` the signed part of it below one bps, in units of `1 / funding_interval_slots` bps (reset to `0` when the terms change), and `PerpsMarketFundingSlot` the slot up to which funding was last accrued, also when that accrual added nothing because funding was stopped; `PerpsMarketLastNativeFundingDelta` is the rate the last tick computed. `PerpsMarketPendingActivationSlot` is `0` when no change of terms is pending; otherwise the five pending maps hold the terms that replace the leverage cap, maintenance margin, liquidation fee, funding rate and funding interval at that slot.

The configured oracle account publishes the typed mark, index, confidence, slot, and attestation fields. `PerpsMarketLastOracleSlot` enforces monotonic publication per market. Consumers additionally compare the cached slot with `block_height()` and `PerpsMarketOracleStaleSlots`.

## Per-position maps

- `PerpsPositionOwner`
- `PerpsPositionMarketId`
- `PerpsPositionSize`
- `PerpsPositionMargin`
- `PerpsPositionEntryPrice`
- `PerpsPositionMarkPrice`
- `PerpsPositionIndexPrice`
- `PerpsPositionFundingAccrued`
- `PerpsPositionFundingOwed`
- `PerpsPositionFundingIndex`
- `PerpsPositionRealizedPnl`
- `PerpsPositionStatus`
- `PerpsPositionActiveSlot`
- `PerpsPositionQueuedSlot`
- `PerpsPositionLastKeeperReward`
- `PerpsPositionLastOwnerResidual`
- `PerpsActivePositionBySlot`

Position status values are `0 = missing`, `1 = open`, `2 = closed`, `3 = queued for liquidation`, and `4 = liquidated`. `PerpsActivePositionBySlot` is a dense, market-qualified scan table maintained with swap removal; `PerpsPositionActiveSlot` is its reverse index.

The scan key is `market_id * 1_000_000_000 + slot`. Slots start at zero and must be below 1,000,000,000. Appending checks the current count before using it as a slot, so consecutive markets have disjoint ranges even when the open-interest cap exceeds that stride.

Each pass copies up to four IDs from the scan table into a temporary list before processing them. `PerpsMarketScanCursor` follows the next unscanned position if swap removal moves it. Removing the last slot while the cursor points to that slot wraps the cursor to zero. An empty market and a completed full scan also have cursor zero. `PerpsMarketLastPassScanned` counts positions evaluated.

`PerpsPositionEntryPrice` is the size-weighted average price of the current size. `open_position` sets it to the mark price, a size increase through `modify_position` re-averages it with the mark price (rounded up for a long, down for a short), and a size reduction leaves it unchanged. `PerpsPositionMargin` falls by the loss a size reduction realises. `PerpsPositionRealizedPnl` accumulates the profit paid or the loss charged by each size reduction and the final close or liquidation result.

`PerpsPositionFundingIndex` is the value of `PerpsMarketFundingIndex` at the position's last funding settlement; `open_position` sets it to the current index. `PerpsPositionFundingAccrued` is the funding settled against the margin so far, receipts positive and payments negative. `PerpsPositionMargin` rises by a settled receipt and falls by a settled payment. A payment larger than the margin is not settled: it stays in the difference between the two indexes, counts in the equity, and reduces the final payout instead, where it shows in `PerpsPositionRealizedPnl`. `PerpsPositionFundingOwed` is a receipt neither the funding balance nor the general surplus could pay yet; it counts in the pending funding and the equity, a later settlement pays it, and on a closed or liquidated position it is what the payout left unpaid, paid by `claim_funding_owed`. `PerpsFundingOwedTotal` is its sum over all positions.

## View tuple ordering

`main()` returns `PerpsInitialized`.

`engine_config()` returns:

1. collateral asset
2. custody account
3. oracle account
4. withdrawal-only flag
5. next market ID
6. next position ID
7. funding job ID
8. liquidation job ID
9. automation backlog cap

`collateral_pool_state()` returns:

1. custody account
2. pool balance
3. reserved margin
4. unreserved surplus, which includes the funding balances

`funding_balance_state()` returns the sum of the funding balances and the general surplus (the unreserved surplus less that sum).

`funding_owed_state(market_id)` returns the receipts still owed to all positions, those owed to the market's positions, and the general surplus less the first, which is the most `withdraw_collateral_surplus` pays.

`position_funding_owed(position_id)` returns the receipt still owed to the position.

`market_state(market_id)` returns:

1. registered flag
2. active flag
3. open interest
4. open-interest cap
5. maximum leverage bps
6. maintenance-margin bps
7. liquidation-fee bps
8. funding bps
9. funding interval slots
10. oracle stale slots
11. queued liquidations
12. guard flags
13. backlog limit

`market_pending_state(market_id)` returns:

1. change delay slots
2. activation slot of the pending terms, `0` when none are pending
3. pending maximum leverage bps
4. pending maintenance-margin bps
5. pending liquidation-fee bps
6. pending funding bps
7. pending funding interval slots

`market_state` returns the stored terms. Pending terms whose activation slot has passed replace them in the first call that reads the terms.

`market_funding_state(market_id)` returns funding index, the slot up to which funding was last accrued, the rate for one interval computed by the last tick, and the market's funding balance. No view returns `PerpsMarketFundingRemainder`.

`market_oracle_state(market_id)` returns:

1. mark price bps
2. index price bps
3. confidence bps
4. oracle slot
5. attestation identifier

`position_state(position_id)` returns:

1. registered flag
2. status
3. market ID
4. size
5. margin
6. funding accrued
7. realized PnL
8. entry price bps
9. last mark price bps
10. last index price bps
11. queued slot

`position_funding_state(position_id)` returns the funding index at the last settlement, the funding settled so far, and the funding pending since then, including the receipt still owed (positive when the position is owed).

`position_liquidation_state(position_id)` returns queued slot, last keeper reward, and last owner residual.

`liquidation_state(market_id)` returns active-position count, scan cursor, queued count, and the most recent scanned, queued, recovered, and liquidated counters.

`risk_state(market_id)` returns open interest, open-interest cap, queued count, utilisation bps, guard flags, automation backlog, automation safe-mode flag, and withdrawal-only flag.

`automation_state()` returns executor-bound flag, funding job ID, liquidation job ID, cadence, backlog cap, backlog, and safe-mode flag.

`trigger_lifecycle_state()` returns enabled flag, cadence slots, maximum items, next slot, market cursor, last slot, and last processed count.

## Operational invariants

- The deployer, custody account, and oracle account are distinct.
- The custody account cannot self-credit a collection or receive a positive settlement through a no-op self-transfer.
- The engine begins in withdrawal-only mode.
- Oracle authority can rotate only while withdrawal-only.
- Withdrawal-only mode and automation safe mode refuse new risk only: opening, increasing size and withdrawing margin. Closing, adding margin and reducing size are never refused by a mode or by a market guard.
- Every open or queued position's margin contributes to `PerpsReservedMargin`, which equals the sum of those margins.
- Every change of `PerpsCollateralPoolBalance` is one ledger transfer of the same amount into or out of the custody account, so the collateral this engine moved into custody and has not paid out equals `PerpsCollateralPoolBalance`.
- Closing, size reduction, margin removal, and liquidation cannot reduce the pool below the remaining reserved margin.
- A size change never carries PnL across: a reduction realises the PnL of the closed part, and an increase re-averages `PerpsPositionEntryPrice`.
- Margin requirements are fractions of `|size| * mark price / 10_000` and are rounded up; PnL and funding are rounded toward minus infinity for the trader.
- A market's maintenance margin is strictly below the initial margin fraction of its leverage cap, its liquidation fee is at most its maintenance margin, and its funding rate is at most the whole premium per interval.
- A change that lowers the leverage cap, raises the maintenance margin, liquidation fee or funding rate, or shortens the funding interval takes effect no earlier than `PerpsMarketChangeDelaySlots` after the request, and that delay is never below `3_600` slots.
- Withdrawing margin by `remove_margin` or `modify_position` leaves at least the initial margin of the position at the mark.
- After settlement, `remove_margin` and `modify_position` include `PerpsPositionFundingOwed` once in maintenance equity. This amount stays outside the recorded margin until paid.
- Funding moves collateral between a position's margin and the pool surplus only. A payment goes to the market's funding balance; a receipt never exceeds that balance plus the general surplus. The funding index of a market grows with the slots that have passed, by at most the rate of one interval per accrual, and only once per slot. It does not move while the lifecycle is disabled, in safe mode or in an inactive market.
- `PerpsFundingBalanceTotal` is the sum of `PerpsMarketFundingBalance` over all markets and never exceeds `pool balance - reserved margin`.
- `PerpsMarketFundingBalance` of a market never exceeds its `PerpsMarketFundingOwed` while its open interest is `0`.
- `PerpsFundingOwedTotal` is the sum of `PerpsPositionFundingOwed` over all positions and of `PerpsMarketFundingOwed` over all markets.
- Owner surplus withdrawal is limited to `pool balance - reserved margin - PerpsFundingBalanceTotal - PerpsFundingOwedTotal` and is available only while withdrawal-only.
- Cached oracle data is accepted only from the configured account, is strictly monotonic by market, and must remain fresh at use time.
