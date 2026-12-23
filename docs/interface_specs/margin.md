# Portfolio Margin Interface

Contract: `contracts/margin/portfolio_margin.ko`

Entrypoints:
- `main() -> int`
- `register_market(market_id, collateral_asset, collateral_vault, risk_weight_bps, liquidation_threshold_bps)`
- `set_liquidation_penalty(market_id, penalty_bps)`
- `deposit_collateral(market_id, account_key, amount)`
- `withdraw_collateral(account_key, amount)`
- `approve_exposure(market_id, account_key, max_exposure)`
- `lock_exposure(market_id, account_key, exposure_delta)`
- `release_exposure(market_id, account_key, exposure_delta)`
- `liquidate_account(account_key) -> quantity`
- `market_state(market_id) -> (int, decimal, decimal)`
- `liquidation_penalty_bps(market_id) -> decimal`
- `exposure_approval(account_key) -> quantity`
- `account_health(account_key) -> (int, quantity, quantity, decimal, int)`

Notes:
- For positive exposure, health in basis points is `collateral * 100000000 / (exposure * risk_weight_bps)`. Only the final ratio is rounded down to 28 fractional digits. Zero exposure returns the fully healthy sentinel of 10000.
- Margin account keys are bound to the first depositor and to the market of that deposit.
- Exposure needs the account owner's consent. `approve_exposure` is callable only by the account owner, names the account's market, and sets the most exposure that market's owner may lock. It can be raised at any time and lowered to the exposure currently locked; a lower value fails with `ApprovalBelowLockedExposure` (17). An account that never approved has an approval of zero.
- `lock_exposure` and `release_exposure` are callable only by the registered owner of the account's market. `lock_exposure` fails with `ExposureNotApproved` (16) when the resulting exposure would exceed the approval. `release_exposure` moves no assets.
- `liquidate_account` is callable by any `AssetOps` holder while the account's health is below the market's threshold. It takes the locked exposure plus the market's penalty, rounded down at the collateral asset's precision and capped at the account's collateral, pays that amount from the collateral vault to the market owner, clears the exposure and returns the amount taken. The rest stays the account's collateral and the owner can withdraw it. When the amount is zero no transfer is made, so the exposure of an account without collateral still clears.
- The penalty is a share of the locked exposure in basis points. It is 500 until the market owner calls `set_liquidation_penalty`, which accepts 0 to 2000 and fails with `InvalidLiquidationPenalty` (18) outside that range. The value in force at the liquidation applies.
- Registration caps the risk weight and the threshold at 10000, so an account that can be liquidated always holds less collateral than its locked exposure, and the cap at the collateral decides the amount taken.
- The collateral vault account cannot hold a margin account: `deposit_collateral` by the vault account fails with `SelfTransfer` (19), because a transfer from the vault to itself moves nothing.
- This is the first-release shared-margin adapter for perps/options/cover/RWA integration.

`account_health` returns registration status, collateral, exposure, health in basis points and liquidation count. After a liquidation that took all the collateral the account stays registered, with a readback of `[1, 0, 0, 10000, 1]`.
