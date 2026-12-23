# Vaults Interface

Contract: `contracts/vaults/manager.ko`

Entrypoints:
- `hajimari()`
- `main() -> int`
- `configure_trigger_lifecycle(cadence_slots, max_items_per_tick, enabled)`
- `register_vault(vault_id, underlying_asset, share_asset, custody_account, strategy_code, async_redeem)`
- `set_redeem_delay(vault_id, delay_slots)`
- `deposit(vault_id, amount)`
- `request_redeem(vault_id, request_id, shares)`
- `claim_redeem(request_id)`
- `native_lifecycle_tick()`
- `vault_state(vault_id) -> (int, int, int, quantity, quantity)`
- `vault_binding(vault_id) -> (AssetDefinitionId, AssetDefinitionId, AccountId)`
- `vault_pending_assets(vault_id) -> quantity`
- `redeem_delay_slots(vault_id) -> int`
- `request_claim_slot(request_id) -> int`
- `request_state(request_id) -> (int, quantity, int)`
- `trigger_lifecycle_state() -> (int, int, int, int, int, int, int)`

Notes:
- The bootstrap launch vault holds the `n3x` basket token as its underlying asset and mints its own share token `vn3x#soraswap.universal`. Bootstrap grants the vault mint and burn authority over `vn3x` only, never over `n3x`, and stops if `vault_binding` reports any other binding for the launch vault.
- Every vault fixes its own custody account at registration.
- The share token is the only claim on a vault. `deposit` mints share tokens to the depositor one for one with the assets paid in, and `request_redeem` burns the caller's share tokens one for one, so every token is the same fraction of the vault. Whoever holds the tokens can redeem them; there is no position record.
- A share asset names one vault: `register_vault` fails with `ShareAssetAlreadyBound` (22) for a share asset another vault already uses. Otherwise tokens minted by one vault could be redeemed from another.
- A vault never mints an asset a vault holds as backing: `register_vault` fails with `ShareAssetIsUnderlying` (26) when the share asset is the vault's own underlying asset or the underlying asset of any registered vault. Minting such an asset would create it from nothing and dilute everyone who redeems against it. A vault may hold another vault's share token as its underlying asset, because it still mints only its own share token.
- `deposit` requires the share token's total supply before the deposit to be at most the vault's outstanding shares, and otherwise fails with `UnbackedShareSupply` (28): share tokens the vault did not mint would be redeemed from its depositors' assets. The supply may be lower, because a holder can burn share tokens directly. `request_redeem` and `claim_redeem` do not check it.
- `vault_binding` returns the underlying asset, the share asset and the custody account of a registered vault, and fails with `VaultMissing` (4) for an unknown vault.
- `request_redeem` sets the redeemed assets aside for the caller and records the claim slot: the request's slot plus the vault's redeem delay. The caller does not choose it. A request for more shares than the vault has outstanding fails with `InsufficientShares` (15) before anything is burned.
- If the share token has finer precision than the underlying asset, the holder must request a quantity payable in the underlying asset. `request_redeem` rejects a finer amount with `InvalidAssetPrecision` (27) before it burns shares or records the request.
- The redeem delay of a synchronous vault is zero, so its claim can follow in the request's slot. The delay of an asynchronous vault is 1 slot until the vault owner calls `set_redeem_delay`, which accepts 1 to 1000000, fails with `InvalidRedeemDelay` (24) outside that range or for a synchronous vault, and fails with `VaultOwnerMismatch` (23) for any other caller. A change applies to redemptions requested afterwards; an open request keeps its claim slot.
- `claim_redeem` is callable only by the account that made the request, from the claim slot on, and pays the assets set aside for it from the custody account.
- The custody account cannot deposit: `deposit` fails with `SelfTransfer` (25), because a transfer from the custody account to itself moves nothing.
- `soraswap_vault_lifecycle_tick` is a bounded time trigger registered on a `schedule(start_ms: 100000, period_ms: 120000)` native schedule. It still enforces the configured slot cadence inside the contract and marks async redemption requests ready once their claim slot has elapsed; the owner still calls `claim_redeem`.

`vault_state` returns registration status, strategy code, async flag, the assets backing outstanding share tokens and the share tokens outstanding. Assets set aside for requested redemptions are reported by `vault_pending_assets` and are not part of `vault_state`.
