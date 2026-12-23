# Options State Layout

Factory singleton state:
- `OptFactoryInitialized`
- `OptFactoryOwner`
- `OptFactoryGuardian`
- `OptFactoryAccount`
- `OptFactorySettlementAsset`
- `OptFactoryWithdrawalOnly`
- `OptFactoryOracleAuthority`
- `OptFactoryOracleStaleSlots`
- `OptFactoryReservedCollateral`
- `OptFactoryWriterFreeCollateral`
- `OptFactoryPremiumAccrued`
- `OptFactorySettledPayouts`
- `OptFactoryLastPaidSlot`
- `OptFactoryAutomationExecutor`
- `OptFactoryAutomationJobId`
- `OptFactoryAutomationCadence`
- `OptFactoryAutomationBacklogCap`
- `OptFactoryAutomationBacklog`
- `OptFactoryAutomationSafeMode`
- `OptFactorySeriesCount`
- `OptFactoryLiveSeriesAt`
- `OptFactoryLiveSeriesPosition`
- `OptFactoryNextPositionId`
- `OptFactoryLifecycleCadenceSlots`
- `OptFactoryLifecycleMaxItems`
- `OptFactoryLifecycleEnabled`
- `OptFactoryLifecycleNextSlot`
- `OptFactoryLifecycleCursor`
- `OptFactoryLifecycleLastSlot`
- `OptFactoryLifecycleLastProcessed`

Factory series and guard maps:
- `OptFactorySeriesKind`
- `OptFactorySeriesStatus`
- `OptFactorySeriesMaxNotional`
- `OptFactorySeriesPremiumBps`
- `OptFactorySeriesStrikeBps`
- `OptFactorySeriesCollateralMultiplierBps`
- `OptFactorySeriesExpirySlot`
- `OptFactorySeriesOpenNotional`
- `OptFactorySeriesUtilisationBps`
- `OptFactorySeriesBumpActivateBps`
- `OptFactorySeriesBumpDeactivateBps`
- `OptFactorySeriesBumpActive` stores whether the next premium includes the series increase. It starts at `0` each round. Purchases, exercises, settlements and guard changes reevaluate it. Between the activation and deactivation thresholds it retains its previous value. `series_guard` exposes it as the fifth field.
- `OptFactorySeriesPauseThresholdBps`
- `OptFactorySeriesBumpPercentBps`
- `OptFactorySeriesLastSettlementSlot`
- `OptFactorySeriesOracleSlot`
- `OptFactorySeriesAttestationHash`
- `OptFactorySeriesFinalMark`
- `OptFactorySeriesFinalQuoteMark`
- `OptFactorySeriesFinalBaseReturnBps`
- `OptFactorySeriesFinalQuoteReturnBps`
- `OptFactorySeriesFinalMarkBps`
- `OptFactorySeriesSettlementReady`
- `OptFactorySeriesWriter`
- `OptFactorySeriesFreeCollateral`

Factory position maps:
- `OptFactoryPositionOwner`
- `OptFactoryPositionSeriesId`
- `OptFactoryPositionKind`
- `OptFactoryPositionNotional`
- `OptFactoryPositionPremiumPaid`
- `OptFactoryPositionCollateralLocked`
- `OptFactoryPositionStatus`
- `OptFactoryPositionRecordedPayout`
- `OptFactoryPositionSettlementReady`
- `OptFactoryPositionShoutFloorBps`
- `OptFactoryPositionLastOracleMarkBps`
- `OptFactoryPositionLastOracleSlot`
- `OptFactoryPositionLastAttestationHash`

The sole options contract uses the `OptFactory` prefix for all singleton, series, guard, and position state in the shared Kotodama dataspace.

The factory is the canonical first-release position and collateral ledger. `OptFactoryReservedCollateral` is the sum of collateral on active positions. `OptFactorySeriesFreeCollateral` is each series' writer balance: funded collateral that no position reserves, premiums, and collateral that settlements released. `OptFactoryWriterFreeCollateral` is the sum of those balances over all series. The live `OptFactoryAccount` settlement-asset balance equals `OptFactoryReservedCollateral + OptFactoryWriterFreeCollateral`; the factory takes no fee, and only assets sent to the custody account directly can exceed that sum. A purchase moves the position's collateral from the series' free balance to the reserve and adds the premium to the free balance. Closing a position caps payout at its locked collateral, zeroes that position's lock, removes the full lock from the aggregate reserve, and adds the lock less the payout to the series' free balance. `OptFactoryPremiumAccrued` and `OptFactorySettledPayouts` are cumulative audit counters. `OptFactoryLastPaidSlot` is the slot of the last payment out of the custody account, `-1` before the first. `withdraw_surplus` refuses to run in that slot, because until the transaction ends the live balance still includes what was paid in it.

`OptFactorySeriesWriter` holds the writer of a series' current round. It is set by the first funding and removed when the series has no open notional and no free balance, when the series is synced again, and when it is closed. A series with open notional or a free balance always has a writer.

`OptFactorySeriesStatus` is 0 for a closed series, 1 for an open one, 2 once the lifecycle tick has seen the expiry, and 3 once the oracle has published the final result. `OptFactorySeriesCount` is the number of series whose status is not 0 and never exceeds 64. A series moves to 0 when it has expired with no open notional and no free balance; `sync_series` moves it back to 1 and counts it again.

`OptFactoryLiveSeriesAt` lists the live series at positions 1..`OptFactorySeriesCount`, and `OptFactoryLiveSeriesPosition` maps each live series to its position. A series is appended when it takes a live slot; when it is closed the last live series moves into its position. `OptFactoryLifecycleCursor` is the next position the lifecycle tick visits.

`OptFactorySeriesFinalMarkBps` is the final mark of a shout series, written with the final result. `OptFactoryPositionShoutFloorBps` is a shout position's locked level: the highest mark published for it before the series' expiry, and zero if none was.

Factory oracle mutations are authorized by a configured account ID that is distinct from the owner, guardian, and custody accounts. Typed calls update outperformance settlement state per series and shout marks per position, including the oracle slot and attestation hash, preserving monotonic replay protection without signed-JSON decoding or C2C relays.

A series id can be synced again once its open notional is zero. Each `sync_series` call pays the previous writer's free balance out, removes the writer, and resets the round's settlement fields (`OptFactorySeriesSettlementReady`, `OptFactorySeriesFinalMark`, `OptFactorySeriesFinalQuoteMark`, `OptFactorySeriesFinalBaseReturnBps`, `OptFactorySeriesFinalQuoteReturnBps`, `OptFactorySeriesFinalMarkBps`, `OptFactorySeriesAttestationHash`, `OptFactorySeriesLastSettlementSlot`) to their unsettled values. `OptFactorySeriesOracleSlot` is not reset; it only grows across rounds. The utilisation guard maps keep the values set for the series.

The factory exposes typed view snapshots through `factory_config()`, `oracle_stale_slots()`, `treasury_state()`, `series_state()`, `series_collateral()`, `live_series_count()`, `series_terms()`, `series_settlement()`, `series_returns()`, `position_state()`, `automation_state()`, and `trigger_lifecycle_state()`.

Factory automation state is split intentionally: `sync_automation(...)` binds executor/job cadence and cap settings, while `heartbeat(...)` updates the local backlog/safe-mode fields. It does not forward telemetry to another contract.
