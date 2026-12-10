# RWA Market State Layout

RWA market state is keyed by `market_id`; redemption requests are keyed by `redemption_id`.

Tracked values:
- controller, share asset, NAV asset, NAV per share, total shares, status
- `MarketSettlementWindowSlots`: slots the controller has to settle a redemption; absent until the controller sets it, and read as 7200 while absent
- redemption owner, market, share asset, shares, status
- `RedemptionNavPerShare`: the market's NAV per share when the redemption was requested
- `RedemptionPayout`: the payout fixed at the request from that NAV; settlement pays exactly this amount
- `RedemptionDeadlineSlot`: the last slot at which the redemption can be settled, the request's slot plus the settlement window in force at the request

The shares of every open redemption are held by the contract's own account. Settlement moves them to the controller and cancellation returns them to the holder, so the contract's account always holds at least the sum of `RedemptionShares` over the open redemptions of a share asset.
