# RWA Market Interface

Contract: `contracts/rwa/market.ko`

Entrypoints:
- `main() -> int`
- `execution_account() -> AccountId`
- `issue_lot(market_id, share_asset, nav_asset, initial_nav_per_share, total_shares)`
- `report_nav(market_id, nav_per_share, total_shares, status)`
- `set_settlement_window(market_id, window_slots)`
- `request_redemption(market_id, redemption_id, shares, min_payout)`
- `settle_redemption(redemption_id) -> quantity`
- `cancel_redemption(redemption_id)`
- `rwa_market_state(market_id) -> (int, decimal, quantity, int)`
- `settlement_window_slots(market_id) -> int`
- `redemption_terms(redemption_id) -> (decimal, quantity, int)`
- `redemption_state(redemption_id) -> (int, quantity, quantity, int)`

Notes:
- Status values are controller-defined; `1` is the active launch default.
- Native Iroha RWA lot ISIs remain the source of provenance and compliance control.
- A redemption's payout is fixed when it is requested: shares times the NAV per share in force at the request, rounded down at the registered NAV asset's precision. The NAV and the payout are recorded with the request, and a later `report_nav` changes neither. A request whose payout would be below one unit of the NAV asset fails with `RedemptionBelowMinimumUnit` (14).
- `min_payout` is the smallest payout the holder accepts, in the NAV asset. A lower payout fails with `PayoutBelowMinimum` (17) and moves nothing. The controller's `report_nav` can be ordered before the request in the same block, so a holder who passes `0` accepts any payout at the NAV then in force.
- `request_redemption` moves the shares into the contract's own account (`execution_account()`), where they stay until the redemption is settled or cancelled. The controller cannot move them.
- Open requests reserve part of the market's outstanding shares. A request above the unreserved balance or a `report_nav` total below the shares already reserved fails with `InsufficientOutstandingShares` (13). The total in `rwa_market_state` includes reserved shares until settlement.
- `settle_redemption` is callable only by the market's controller, up to and including the redemption's deadline slot. It pays the fixed payout from the controller to the holder and passes the shares from the contract's account to the controller. After the deadline it fails with `SettlementDeadlinePassed` (15).
- The deadline is the request's slot plus the market's settlement window. The window is 7200 slots until the controller calls `set_settlement_window`, which accepts 1 to 1000000 and fails with `InvalidSettlementWindow` (16) outside that range. A change applies to redemptions requested afterwards; an open redemption keeps its deadline.
- `cancel_redemption` is callable only by the holder who requested the redemption, at any time before it is settled, also after the deadline. It returns the shares from the contract's account to the holder.

`redemption_terms` returns the NAV per share recorded at the request, the fixed payout and the deadline slot. `redemption_state` returns registration status, shares, the fixed payout and the status (`1` open, `2` settled, `3` cancelled); the payout is set from the request on, not only after settlement.
