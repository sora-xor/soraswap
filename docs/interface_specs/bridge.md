# SCCP Bridge Interface

Contract: `contracts/bridge/sccp_bridge.ko`

Public entrypoints:
- `main() -> int`
- `hajimari(listing_fee_asset, treasury, listing_fee_amount, proof_authority, guardian)`
- `set_proof_authority(proof_authority)`
- `set_registry_enabled(enabled)`
- `register_bridge_asset(asset_key, asset, home_domain, decimals)`
- `bind_asset_vault(asset_key, vault_account)`
- `activate_route(route, asset_key, remote_domain)`
- `activate_route_governed(message_id, route, asset_key, remote_domain)`
- `pause_route(route)`
- `resume_route(route)`
- `emergency_pause_asset(asset_key)`
- `lift_asset_pause(asset_key)`
- `lock_to_remote(route, transfer, recipient, amount) -> int`
- `finalize_inbound(route, message_id, recipient, amount)`
- `listing_config() -> (AssetDefinitionId, AccountId, quantity, int)`
- `bridge_authorities() -> (AccountId, AccountId, AccountId)`
- `mirror_asset(asset_key) -> (int, int, int, quantity)`
- `asset_config(asset_key) -> (AssetDefinitionId, AccountId, int, int)`
- `asset_vault_bound(asset_key) -> int`
- `asset_vault_account(asset_key) -> AccountId`
- `asset_custody(asset_key) -> (int, quantity)`
- `mirror_route(route) -> (int, int, int, int)`
- `route_config(route) -> (Name, int, AssetDefinitionId, AccountId)`
- `route_provenance(route) -> (int, Name)`
- `mirror_outbound(transfer) -> (int, quantity, int, int)`
- `outbound_config(transfer) -> (Name, AccountId, Name, quantity)`
- `inbound_consumed(message_id) -> int`

Notes:
- Route ownership is bound to `authority()` when the route is activated.
- `hajimari(...)` binds `BridgeOwner = authority()`, the release proof authority, and the guardian. Bootstrap defaults `proof_authority` to the deployment authority unless `SORASWAP_BRIDGE_PROOF_AUTHORITY` is set.
- `register_bridge_asset(...)` binds the registrant to `authority()`. Vault binding is the separate `bind_asset_vault(...)` mutation; route activation accepts only the route, registered asset key, and remote domain.
- `set_proof_authority(...)` is owner-only. `activate_route_governed(...)` and `finalize_inbound(...)` require the proof authority so proof-managed settlement cannot be driven by arbitrary callers.
- Once a route is proof-governed, repeated governed activation is idempotent only for the same `message_id`; a different governance message cannot rewrite route provenance while preserving the same asset/domain fields.
- Listing, outbound locking, and inbound settlement now use canonical stored assets/accounts and caller-bound sender identity only.
- The vault account of a Sora-home asset cannot lock into its own vault. `lock_to_remote` by that account fails with `SelfTransfer` (28), because nothing would move and the outbound transfer would still be recorded for the remote chain.
- Two movements between an account and itself stay allowed because they record no credit. A registrant equal to the treasury owes the listing fee to itself, so `register_bridge_asset` moves nothing. `finalize_inbound` with the vault account as `recipient` consumes the message and leaves the tokens in the vault account.
- The guardian's pause is on the asset. `emergency_pause_asset(asset_key)` is called by the guardian or the owner with the `Admin` call role and pauses the ledger asset registered under `asset_key`. While it holds, `lock_to_remote` and `finalize_inbound` fail with `AssetPaused` (29) on every route that moves that ledger asset: routes that existed, routes opened later with `activate_route` or `activate_route_governed`, and routes of any other asset key registered for the same ledger asset, before or after the pause.
- Only the owner lifts it, with `lift_asset_pause(asset_key)`; the guardian, a route owner and the proof authority get `BridgeOwnerMismatch`. `pause_route` and `resume_route` change only the route's own flag, and a repeated `activate_route_governed` re-enables only that flag. None of them touches the asset pause. A route moves assets only when its own flag is on and its asset is not paused.
- The bridge keeps a locked total per asset key for Sora-home assets. `lock_to_remote` adds the locked amount. `finalize_inbound` subtracts the released amount and fails with `ReleaseExceedsLocked` (30) when the amount is larger than the locked total, whatever else the vault account holds. A release addressed to the vault account is subtracted too: those tokens then belong to the vault account as recipient. Remote-home assets are burned and minted and have no locked total.
- `asset_custody(asset_key)` returns the guardian pause flag of the key's ledger asset and the key's locked total.
- Asset-moving entrypoints require the declared instance-scoped `AssetOps` permission. The contract subject separately needs the exact ledger-effect permissions; application roles do not authorize ledger effects.
- The signed bridge release gate is blocked. Native SCCP releases XOR from its own escrow. The SoraSwap bridge needs a governed route binding that proves the same message was consumed exactly once without paying from both vaults.
- `SORASWAP_ALLOW_TESTNET_MUTATIONS=1 make test-contract-console-testnet` reports this blocker. The native CLI authenticates inbound burns with `iroha sccp claim`. Its registry revision and released status identify the native settlement.
