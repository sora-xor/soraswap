# Portfolio Margin State Layout

Market state is keyed by `market_id`; account margin state is keyed by caller-provided `account_key`.

Tracked values:
- market owner, collateral asset, collateral vault, risk weight, liquidation threshold
- `MarketLiquidationPenaltyBps`: the market's liquidation penalty; absent until the market owner sets it, and read as 500 while absent
- account owner, market, collateral, exposure, computed health, liquidation count
- `AccountExposureApproval`: the most exposure the account owner allows the market owner to lock; absent, and read as zero, until the account owner approves
- `AccountHealthBps` stores the final ratio rounded down to 28 fractional digits. The calculation preserves fractional exposure and fractional risk weights through the division. At zero exposure the stored value is 10000.

Account keys are caller-bound on first collateral deposit. `AccountExposure` never exceeds `AccountExposureApproval`: only the market owner raises the exposure, within the approval, and the account owner cannot lower the approval below the exposure. A liquidation clears the exposure, subtracts the amount taken from `AccountCollateral` and leaves the approval unchanged.

`AccountCollateral` is only credited after the matching transfer into the collateral vault; a depositor equal to the vault account is refused with `SelfTransfer`.
