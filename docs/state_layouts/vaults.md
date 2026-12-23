# Vaults State Layout

Vault state is keyed by `vault_id`; redemption requests are keyed by `request_id`.

Tracked values:
- vault owner, underlying asset, share asset, custody account, strategy code, async flag
- `VaultRedeemDelaySlots`: the redeem delay of an asynchronous vault; absent until the vault owner sets it, and read as 1 while absent
- `VaultTotalShares`: share tokens minted by deposits and not yet redeemed. A deposit is refused while the ledger's total supply of the share asset is higher
- `VaultTotalAssets`: assets backing the outstanding share tokens
- `VaultPendingAssets`: assets set aside for redemptions that were requested and not yet claimed
- `VaultByShareAsset`: the vault each share asset belongs to; a share asset is bound to one vault
- `UnderlyingAssetVaultCount`: the number of vaults holding each asset as their underlying asset; a share asset must have none, and must not be the vault's own underlying asset
- request owner, vault, shares, claim slot, request status
- request index maps used by bounded trigger scans
- trigger lifecycle cadence, enabled flag, next slot, cursor, last slot, and last processed count

There is no per-depositor position state: the ledger balance of the share token is the holder's claim. A deposit adds the same amount to `VaultTotalAssets` and `VaultTotalShares`. A redemption request burns the caller's tokens and moves that amount from both totals to `VaultPendingAssets`; the claim pays it out and subtracts it from `VaultPendingAssets`. The assets a vault holds in custody therefore equal `VaultTotalAssets + VaultPendingAssets`: what is owed to outstanding share tokens plus pending claims.

Every amount moved to `VaultPendingAssets` must be exactly transferable in the underlying asset. The contract writes the claim slot when it accepts the request and checks readiness against `block_height()`.
