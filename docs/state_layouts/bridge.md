# SCCP Bridge State Layout

Scalar state:
- `BridgeInitialized`
- `BridgeOwner`
- `BridgeGuardian`
- `BridgeProofAuthority`
- `RegistryEnabled`
- `ListingFeeAsset`
- `TreasuryAccount`
- `ListingFeeAmount`

Map state:
- `RegisteredAsset[asset_key] -> AssetDefinitionId`
- `AssetHomeDomain[asset_key] -> int`
- `AssetDecimals[asset_key] -> int`
- `AssetListingPaid[asset_key] -> int`
- `AssetVaultAccount[asset_key] -> AccountId`
- `AssetLockedTotal[asset_key] -> quantity`
- `GuardianPausedAsset[asset_definition] -> int`
- `RouteOwner[route] -> AccountId`
- `RouteAssetKey[route] -> Name`
- `RouteRemoteDomain[route] -> int`
- `RouteLocalAsset[route] -> AssetDefinitionId`
- `RouteVaultAccount[route] -> AccountId`
- `RouteEnabled[route] -> int`
- `RouteGoverned[route] -> int`
- `RouteGovernanceMessage[route] -> Name`
- `NextOutboundNonce[route] -> int`
- `OutboundRoute[transfer] -> Name`
- `OutboundSender[transfer] -> AccountId`
- `OutboundRecipient[transfer] -> Name`
- `OutboundAmount[transfer] -> int`
- `OutboundNonce[transfer] -> int`
- `OutboundStatus[transfer] -> int`
- `ConsumedInbound[message_id] -> int`

View tuple fields returned by `listing_config()`:
- `soraswap_bridge_listing_fee_asset`
- `soraswap_bridge_treasury_account`
- `soraswap_bridge_listing_fee_amount`
- `soraswap_bridge_registry_enabled`

View tuple fields returned by `bridge_authorities()`:
- `soraswap_bridge_owner`
- `soraswap_bridge_proof_authority`
- `soraswap_bridge_guardian`

View tuple fields returned by `mirror_asset(asset_key)`:
- `soraswap_bridge_asset_registered`
- `soraswap_bridge_asset_home_domain`
- `soraswap_bridge_asset_decimals`
- `soraswap_bridge_asset_listing_paid`

View tuple fields returned by `asset_custody(asset_key)`:
- `soraswap_bridge_asset_guardian_paused`
- `soraswap_bridge_asset_locked_total`

View tuple fields returned by `mirror_route(route)`:
- `soraswap_bridge_route_registered`
- `soraswap_bridge_route_remote_domain`
- `soraswap_bridge_route_enabled`
- `soraswap_bridge_route_next_outbound_nonce`

View tuple fields returned by `mirror_outbound(transfer)`:
- `soraswap_bridge_outbound_registered`
- `soraswap_bridge_outbound_amount`
- `soraswap_bridge_outbound_nonce`
- `soraswap_bridge_outbound_status`

Notes:
- Asset keys and route ids are logical names in the Kotodama surface. The byte-level SCCP asset id, route id, sender, and recipient codecs are defined in `../iroha`.
- `ListingFeeAmount` records the one-time Nexus registry listing fee paid in `xor#universal`.
- `ConsumedInbound` is the replay/nullifier map for inbound messages.
- For a Sora-home asset every `Outbound*` record was created together with a transfer of `OutboundAmount` from the sender into the route's vault; a sender equal to that vault is refused with `SelfTransfer`.
- `AssetLockedTotal[asset_key]` is the amount of a Sora-home asset locked through the routes of that asset key and not yet released. Every `lock_to_remote` adds to it together with the transfer into the vault, and every `finalize_inbound` subtracts from it; a release larger than it is refused with `ReleaseExceedsLocked`. It is kept per asset key, not per vault account, so two keys bound to the same asset and vault account cannot release each other's locks, and funds that reached the vault account in any other way are never released.
- `GuardianPausedAsset` is keyed by the ledger asset definition, not by asset key or route. `emergency_pause_asset` (guardian or owner) writes 1 and `lift_asset_pause` (owner only) writes 0. `RouteEnabled[route]` is the separate per-route flag written by `pause_route`, `resume_route` and route activation.
- `BridgeProofAuthority` gates proof-managed route activation and inbound settlement. Bootstrap defaults it to the deployment authority unless `SORASWAP_BRIDGE_PROOF_AUTHORITY` is set.
