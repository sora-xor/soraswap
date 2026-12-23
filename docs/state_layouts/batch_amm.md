# Batch AMM State Layout

Epoch auction singleton state:
- `AuctionInitialized`
- `AuctionOwner`
- `AuctionContractId`
- `AuctionContractBound`
- `AuctionBaseAsset`
- `AuctionQuoteAsset`
- `EpochId`
- `EpochStartSlot`
- `EpochEndSlot`
- `EpochLowerTick`
- `EpochUpperTick`
- `EpochTickStep`
- `EpochMaxOrders`
- `EpochStatus`
- `EpochOrderCount` counts the active epoch's live orders. `submit_order` increments it and `cancel_order` decrements it.
- `EpochClearingTick`
- `EpochClearingBase` is the matched base amount in whole payable lots. It and `EpochClearingTick` are zero if no lot crosses.
- `EpochBidBaseAtClearing` and `EpochAskBaseAtClearing` sum the respective orders' base capacities after each rounds down to whole lots at the clearing tick. Settlement derives the same lot size from that epoch's tick and the two asset scales.
- `EpochLastCloseSlot`
- `EpochSweepTick` is the next price that an unfinished close evaluates. `configure_epoch` sets it to the lower tick. Above `EpochUpperTick` every price is evaluated and the next call closes the epoch. It is zero only before the first epoch.
- `EpochSweepFirstBest`, `EpochSweepLastBest`, `EpochSweepBase`, `EpochSweepImbalance`, `EpochSweepBid` and `EpochSweepAsk` hold the best result among the prices evaluated so far: its first and last tick, matched base, imbalance and the bid and ask capacities. `configure_epoch` resets them to zero, and they stay zero while no price has matched volume, except the last tick.
- `EpochStatusById`
- `EpochClearingTickById`
- `EpochClearingBaseById`
- `EpochBidBaseAtClearingById`
- `EpochAskBaseAtClearingById`
- `EpochFirstOrderIndexById` records the first global order index in each epoch. Clearing and settlement scan at most 64 orders from that index.
- `NextOrderIndex` is the next unused global order index. It starts at 1 and only grows; `configure_epoch` does not reset it.
- `EpochFreeSlotCount` and `EpochFreeSlot` hold the index slots that cancelled orders of the active epoch gave back, as a stack. `submit_order` takes a slot from the stack before it takes a new index, and `configure_epoch` empties the stack. The active epoch's index range is its live orders plus this stack, so it never exceeds `EpochMaxOrders`.

Order maps:
- `OrderByIndex` maps an index slot to the order that holds it. A reused slot names the newer order.
- `OrderSlot` maps an order to its index slot.
- `OrderOwner`
- `OrderEpoch`
- `OrderSide`
- `OrderAmount`
- `OrderLimitTick`
- `OrderStatus`
- `OrderBaseOut`
- `OrderQuoteOut`
- `OrderBaseRefund`
- `OrderQuoteRefund`

Status values:
- Epoch `0=unset`, `1=active`, `2=closed`. An epoch whose close is unfinished is still active.
- Order `1=active`, `2=cancelled`, `3=settled`

Closed epoch snapshots are keyed by epoch id so user-driven settlement and cancellation decisions use the epoch recorded on each order, not only the current singleton epoch.
