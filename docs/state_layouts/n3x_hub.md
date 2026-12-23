# n3x Hub State Layout

Scalar state:
- `HubInitialized`
- `HubOwner`
- `UsdtAsset`
- `UsdcAsset`
- `KusdAsset`
- `N3xAsset`
- `VaultAccount`
- `BasketUsdt`
- `BasketUsdc`
- `BasketKusd`
- `TotalN3x`
- `MintFeeBps`
- `RedeemFeeBps`
- `MintFeesAccrued`
- `RedeemFeesAccrued`
- `FeeReserveUsdt`
- `FeeReserveUsdc`
- `FeeReserveKusd`
- `TargetUsdtBps`
- `TargetUsdcBps`
- `TargetKusdBps`
- `TargetToleranceBps`

View tuple fields returned by `mirror_state()`:
- `soraswap_n3x_hub_initialized`
- `soraswap_n3x_basket_usdt`
- `soraswap_n3x_basket_usdc`
- `soraswap_n3x_basket_kusd`
- `soraswap_n3x_total_n3x`
- `soraswap_n3x_mint_fee_bps`
- `soraswap_n3x_redeem_fee_bps`
- `soraswap_n3x_mint_fees_accrued`
- `soraswap_n3x_redeem_fees_accrued`
- `soraswap_n3x_target_usdt_bps`
- `soraswap_n3x_target_usdc_bps`
- `soraswap_n3x_target_kusd_bps`

View tuple fields returned by `hub_config()`:
- `soraswap_n3x_usdt_asset`
- `soraswap_n3x_usdc_asset`
- `soraswap_n3x_kusd_asset`
- `soraswap_n3x_asset`
- `soraswap_n3x_vault_account`
- `soraswap_n3x_config_mint_fee_bps`
- `soraswap_n3x_config_redeem_fee_bps`
- `soraswap_n3x_config_target_usdt_bps`
- `soraswap_n3x_config_target_usdc_bps`
- `soraswap_n3x_config_target_kusd_bps`

View tuple fields returned by `fee_reserve_state()`:
- `soraswap_n3x_fee_reserve_usdt`
- `soraswap_n3x_fee_reserve_usdc`
- `soraswap_n3x_fee_reserve_kusd`
- `soraswap_n3x_mint_fees_accrued`
- `soraswap_n3x_redeem_fees_accrued`

Notes:
- The layout is intentionally singleton and deterministic for the first Kotodama port.
- `quote_redemption_assets` reads the three basket balances, supply, asset precisions and redemption fee. It has no stored quote or reservation and leaves every balance unchanged.
- Basket balances are redeemable backing only. Mint fees are credited into per-asset fee reserves instead of basket backing; redeem burns the gross basket share, pays the user net output, and moves the redeem fees into reserves.
- Any net deposit below the smallest n3x denomination after mint rounding stays in basket backing. A partial redemption leaves the fractional remainder of each basket share in that asset’s backing. Burning the full supply releases the remaining backing after per-asset fees.
- `MintFeesAccrued` tracks aggregate mint-side fees in basket units, and `RedeemFeesAccrued` tracks the sum of per-asset redeem-side fees. `claim_fees(recipient)` is owner-only and transfers only `FeeReserve*` balances, then zeroes those reserves without changing basket backing. The recipient cannot be `VaultAccount`: the reserves are only zeroed when the tokens leave the vault.
- `TargetUsdtBps`, `TargetUsdcBps` and `TargetKusdBps` are set by `hajimari(...)` and never change. They bound deposits: a deposit that would leave the largest deviation of a basket weight from its target both above `TargetToleranceBps` and above its value before the deposit is refused with `DepositOffTarget`. The weights are taken from `BasketUsdt`, `BasketUsdc` and `BasketKusd` only; the fee reserves are not part of the basket. The hub does not rebalance the basket itself.
- `BasketUsdt + BasketUsdc + BasketKusd` never exceeds the contract constant `MAX_BASKET_TOTAL` (10^46 whole units): a deposit that would take it past the cap is refused with `BasketCapExceeded`, so the exact target comparison stays inside the 512-bit `int` range. Redemptions only lower the sum.
- `TargetToleranceBps` is in basis points, from 0 to 10,000. `hajimari(...)` sets it to 0 and only the owner changes it through `set_target_tolerance_bps`. It is returned by `target_tolerance_bps()`; the tuples of `mirror_state()` and `hub_config()` are unchanged. An instance initialized before this field existed has no value for it; it has to be deployed and initialized anew.
- Bootstrap targets the deployed `n3x_hub` contract subject as `VaultAccount` unless an explicit custody account is selected before initialization. `VaultAccount` is immutable afterward.
- `BasketUsdt`, `BasketUsdc`, `BasketKusd`, `TotalN3x` and the fee reserves only change together with a real transfer into or out of `VaultAccount`. The vault account itself is refused as depositor, redeemer and fee recipient (`SelfTransfer`).
- `TotalN3x` counts the n3x the hub minted and has not redeemed. The ledger's total supply of `N3xAsset` may be lower after a direct burn. If it is higher, some n3x was issued outside the hub and every deposit is refused with `UnbackedSupply`.
- Burning the last n3x empties the basket. `MintFeesAccrued` and `RedeemFeesAccrued` remain cumulative even at zero supply, and unclaimed fee reserves remain available to the owner.
- The public smoke targets, `make smoke-testnet-readonly` and `SORASWAP_ALLOW_TESTNET_MUTATIONS=1 make smoke-testnet`, read those fields through `/v1/contracts/view` and record both raw view tuples and decoded integer values in the smoke reports.
