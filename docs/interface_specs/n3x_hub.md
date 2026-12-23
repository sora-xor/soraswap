# n3x Hub Interface

Contract: `contracts/n3x/n3x_hub.ko`

Public entrypoints:
- `main() -> quantity`
- `hajimari(usdt_asset, usdc_asset, kusd_asset, n3x_asset, vault_account, target_usdt_bps, target_usdc_bps, target_kusd_bps, mint_fee_bps, redeem_fee_bps)`
- `quote_mint(usdt_in, usdc_in, kusd_in) -> quantity`
- `quote_redeem(n3x_amount) -> quantity`
- `quote_redemption_assets(n3x_amount) -> (quantity, quantity, quantity)`
- `assert_initialized() -> quantity`
- `target_tolerance_bps() -> int`
- `hub_config() -> (AssetDefinitionId, AssetDefinitionId, AssetDefinitionId, AssetDefinitionId, AccountId, int, int, int, int, int)`
- `mirror_state() -> (int, quantity, quantity, quantity, quantity, int, int, quantity, quantity, int, int, int)`
- `fee_reserve_state() -> (quantity, quantity, quantity, quantity, quantity)`
- `deposit_and_mint(usdt_in, usdc_in, kusd_in) -> quantity`
- `burn_and_redeem(n3x_amount) -> quantity`
- `set_target_tolerance_bps(tolerance_bps)`
- `claim_fees(recipient) -> quantity`

Notes:
- `quote_redemption_assets` returns the net USDT, USDC and KUSD amounts in that order. Each uses the same asset precision and fee calculation as `burn_and_redeem`. Their sum equals `quote_redeem` at the same state. Neither quote reserves backing or sets a minimum output.
- Assets, custody, fees and target weights are immutable after `hajimari(...)`. The target tolerance is the one setting the owner can change afterwards.
- User flows derive the caller from `authority()` and use canonical stored assets plus the stored vault only.
- Asset-moving entrypoints declare the instance-scoped `AssetOps` permission and require `authorize(AssetOps)`. Their business rules still bind operations to the calling user; the contract subject separately needs the exact ledger-effect permissions.
- Bootstrap targets the deployed `n3x_hub` contract subject as `VaultAccount` unless an explicit environment-specific custody account is selected before the first deployment.
- The hub is the only issuer it accepts for n3x, because it redeems n3x from any holder. `hajimari(...)` requires a total n3x supply of zero, and `deposit_and_mint` requires the ledger's total supply before the deposit to be at most `TotalN3x`; otherwise both fail with `UnbackedSupply` (7). The supply may be lower than `TotalN3x`, because a holder can burn n3x directly. Redemptions, quotes and fee claims do not check it, so holders can still leave. The `n3x` definition must not be minted by its owner before or after the hub is initialized.
- `VaultAccount` is custody only. `deposit_and_mint` and `burn_and_redeem` called by the vault account, and `claim_fees` with the vault account as `recipient`, fail with `SelfTransfer` (3). A transfer between the vault and itself would move nothing while n3x was minted, basket backing was released or the fee reserves were zeroed.

Deposits and the target weights:
- A deposit is accepted only if it does not move the basket further from its targets. The weight of a coin is its basket balance divided by the sum of the three basket balances, after the deposit fee. The deviation of the basket is the largest distance of a weight from its target, in basis points. `deposit_and_mint` and `quote_mint` fail with `DepositOffTarget` (4) unless the deviation after the deposit is at most the tolerance, or at most the deviation before the deposit.
- The first deposit into an empty basket has no earlier deviation to compare with, so it must be within the tolerance of the targets.
- The tolerance is `TargetToleranceBps`, in basis points. `hajimari(...)` sets it to 0. Only the hub owner changes it, with `set_target_tolerance_bps(tolerance_bps)`, which requires the `AssetOps` call role and accepts 0 to 10,000; other values fail with `InvalidTargetTolerance` (5) and other callers with `HubOwnerMismatch`. At 10,000 every deposit is accepted again.
- With a tolerance of 0 the first deposit must be exactly in the target proportions after fees, and later deposits must keep or narrow the deviation. A deposit in the target proportions never widens it. A deposit in the basket's own proportions keeps it. Because each deposit fee is rounded down in its asset's precision, amounts whose fees are not exact are a fraction of a basis point off; set a tolerance for them or choose amounts with exact fees (at the bootstrap targets and the 1% fee, multiples of 333,400 / 333,300 / 333,300 smallest units).
- The comparison is exact. Balances are converted to whole numbers of 10^-28, the finest step a quantity can hold, and the two comparisons are cross-multiplied: `gap_after <= tolerance * total_after`, and `gap_after * total_before <= gap_before * total_after`, where `gap` is the largest `|10000 * balance - target_bps * total|` of the three coins. Nothing is divided, so nothing is rounded.
- The basket holds at most `MAX_BASKET_TOTAL`, 10^46 whole units of the three coins together. `deposit_and_mint` and `quote_mint` fail with `BasketCapExceeded` (6) when any input is above the cap or when the basket after the deposit, net of fees, would be above it; this check comes before the target rule. At the cap a basket is 10^74 steps of 10^-28, and the largest product of the comparison is 10^152, inside the 512-bit `int` range. Without the cap a basket of about 10^47 or more made the comparison for the next deposit fail with a numeric fault instead of the rule's answer. Redemptions shrink the basket and make room again.
- Lowering the tolerance while the basket is outside the new tolerance does not move any balance. From then on the basket takes only deposits that keep or narrow its deviation. The same would hold for a change of target weights, which no entrypoint offers.
- `quote_redeem` and `burn_and_redeem` both return the sum of the three net payouts. The smoke checks this exact quote before burning. For example, with whole-unit assets, balances of 301/300/300, supply of 901 and a 1% redemption fee, burning 891 releases 297/296/296 gross. Each fee rounds down to 2, so the quote is 883.

Quotes and signed calls use the precision registered for each asset. Each deposit must fit its underlying asset. The hub rounds each deposit fee down in that asset, then rounds the sum of net deposits down to whole units of the smallest n3x denomination. For redemption it calculates each gross basket share in a single multiply-and-divide, rounds down to the underlying asset’s precision, and deducts the fee rounded down at the same precision. The hub subject needs exact input-transfer and burn permissions for each user's source bucket, and exact `CanMintAssetToAccount` for the user's n3x destination. The declared `AssetOps` call role grants none of these ledger effects.
