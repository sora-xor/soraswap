# n3x Hub Interface

Contract: `contracts/n3x/n3x_hub.ko`

Public entrypoints:
- `main() -> quantity`
- `hajimari(usdt_asset, usdc_asset, kusd_asset, n3x_asset, vault_account, target_usdt_bps, target_usdc_bps, target_kusd_bps, mint_fee_bps, redeem_fee_bps)`
- `quote_mint(usdt_in, usdc_in, kusd_in) -> quantity`
- `quote_redeem(n3x_amount) -> quantity`
- `assert_initialized() -> quantity`
- `hub_config() -> (AssetDefinitionId, AssetDefinitionId, AssetDefinitionId, AssetDefinitionId, AccountId, int, int, int, int, int)`
- `mirror_state() -> (int, quantity, quantity, quantity, quantity, int, int, quantity, quantity, int, int, int)`
- `fee_reserve_state() -> (quantity, quantity, quantity, quantity, quantity)`
- `deposit_and_mint(usdt_in, usdc_in, kusd_in) -> quantity`
- `burn_and_redeem(n3x_amount) -> quantity`
- `claim_fees(recipient) -> quantity`

Notes:
- Runtime configuration and custody are immutable after `hajimari(...)`.
- User flows derive the caller from `authority()` and use canonical stored assets plus the stored vault only.
- Asset-moving entrypoints declare the instance-scoped `AssetOps` permission and require `authorize(AssetOps)`. Their business rules still bind operations to the calling user; the contract subject separately needs the exact ledger-effect permissions.
- Bootstrap targets the deployed `n3x_hub` contract subject as `VaultAccount` unless an explicit environment-specific custody account is selected before the first deployment.

Quotes and signed calls use the precision registered for each asset. Each deposit must fit its underlying asset. The hub rounds each deposit fee down in that asset, then rounds the sum of net deposits down to whole units of the smallest n3x denomination. For redemption it calculates each gross basket share in a single multiply-and-divide, rounds down to the underlying asset’s precision, and deducts the fee rounded down at the same precision. The hub subject needs exact input-transfer and burn permissions for each user's source bucket, and exact `CanMintAssetToAccount` for the user's n3x destination. The declared `AssetOps` call role grants none of these ledger effects.
