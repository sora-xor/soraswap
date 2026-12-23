# SPDX-License-Identifier: Apache-2.0
"""Postconditions for the public bridge registry and settlement calls."""
from __future__ import annotations

from pathlib import Path

CONTRACT = "bridge.sccp_bridge"
BRIDGE = Path("contracts/bridge/sccp_bridge.ko")
AUTH = "context::authority()"
ROTATE = "set_proof_authority"
ENABLE = "set_registry_enabled"
REGISTER = "register_bridge_asset"
BIND = "bind_asset_vault"
OPEN = "activate_route"
GOVERN = "activate_route_governed"
PAUSE = "pause_route"
RESUME = "resume_route"
FREEZE = "emergency_pause_asset"
LIFT = "lift_asset_pause"
SEND = "lock_to_remote"
RECEIVE = "finalize_inbound"
METHODS = (ROTATE, ENABLE, REGISTER, BIND, OPEN, GOVERN, PAUSE, RESUME, FREEZE, LIFT, SEND, RECEIVE)

DEFAULT = {
    "RegisteredAsset": "ListingFeeAsset", "AssetRegistrant": "TreasuryAccount",
    "AssetVaultAccount": "TreasuryAccount", "RouteAssetKey": None,
    "RouteLocalAsset": "ListingFeeAsset", "RouteVaultAccount": "TreasuryAccount",
    "RouteOwner": "BridgeOwner", "RouteGovernanceMessage": None, "NextOutboundNonce": "1",
    "OutboundRoute": None, "OutboundRecipient": None, "OutboundSender": "TreasuryAccount",
}


def get(field: str, k: str) -> str:
    return f"{field}.get({k}).unwrap_or({DEFAULT.get(field, '0') or k})"


def same(value: str) -> str:
    return f"{value} == old({value})"


def all_of(*terms: str) -> str:
    return " && ".join(terms)


def each(claim: str) -> str:
    return f"forall(Name idx: {claim})"


def permanent(anchor: str, fields: str) -> str:
    present = f"{anchor}.contains(idx)"
    body = all_of(present, *(same(get(field, 'idx')) for field in fields.split()))
    return each(f"implies(old({present}), {body})")


COMMON = {
    "constants": all_of(*(same(x) for x in ("BridgeOwner", "BridgeGuardian",
                                            "ListingFeeAsset", "TreasuryAccount", "ListingFeeAmount"))),
    "listed": permanent("RegisteredAsset", "RegisteredAsset AssetHomeDomain AssetRegistrant"),
    "bound": permanent("AssetVaultAccount", "AssetVaultAccount"),
    "routes": permanent("RouteAssetKey", "RouteAssetKey RouteLocalAsset RouteVaultAccount "
                       "RouteRemoteDomain RouteOwner RouteGoverned RouteGovernanceMessage"),
    "sent": permanent("OutboundRoute", "OutboundRoute OutboundSender OutboundRecipient "
                      "OutboundAmount OutboundNonce OutboundStatus"),
    "used": each("implies(old(ConsumedInbound.get(idx).unwrap_or(0)) == 1, "
                 "ConsumedInbound.get(idx).unwrap_or(0) == 1)"),
}

SUPPLY = ("forall(AssetDefinitionId coin: ledger::asset::total_supply(asset_definition: coin)"
          " == old(ledger::asset::total_supply(asset_definition: coin)))")
BALANCES = ("forall(AccountId who, AssetDefinitionId coin:"
            " ledger::asset::balance(account: who, asset_definition: coin)"
            " == old(ledger::asset::balance(account: who, asset_definition: coin)))")


INITIAL = {
    "owner": "BridgeOwner == context::authority() && BridgeGuardian == guardian",
    "authority": "BridgeProofAuthority == proof_authority && RegistryEnabled == 1",
    "fee": "ListingFeeAmount == listing_fee_amount && ListingFeeAsset == listing_fee_asset && TreasuryAccount == treasury",
    "assets": each("!RegisteredAsset.contains(idx) && !AssetVaultAccount.contains(idx)"),
    "routes": each("!RouteAssetKey.contains(idx) && RouteEnabled.get(idx).unwrap_or(0) == 0"),
    "reserve": each("AssetLockedTotal.get(idx).unwrap_or(0) == 0 && NextOutboundNonce.get(idx).unwrap_or(1) == 1"),
    "history": each("!OutboundRoute.contains(idx) && ConsumedInbound.get(idx).unwrap_or(0) == 0"),
    "flags": "forall(AssetDefinitionId coin: GuardianPausedAsset.get(coin).unwrap_or(0) == 0)",
    "balances": BALANCES, "supplies": SUPPLY,
}


def additions(name: str) -> dict[str, str]:
    claims = COMMON.copy()
    key = get("RouteAssetKey", "route")
    local = get("RouteLocalAsset", "route")
    vault = get("RouteVaultAccount", "route")
    home = get("AssetHomeDomain", key)
    fee_coin = get("RegisteredAsset", "asset_key")
    is_owner = f"{AUTH} == BridgeOwner"
    operator = f"{is_owner} || {AUTH} == {get('AssetRegistrant', 'asset_key')}"
    guardian = f"{is_owner} || {AUTH} == BridgeGuardian"
    activating = name in (OPEN, GOVERN)

    def elsewhere(value: str, except_key: str | None) -> str:
        eq = same(value)
        return each(f"implies(idx != {except_key}, {eq})" if except_key else eq)

    claims["authority"] = (f"{is_owner} && BridgeProofAuthority == proof_authority"
                           if name == ROTATE else same("BridgeProofAuthority"))
    claims["registry"] = (f"({guardian}) && RegistryEnabled == enabled && (enabled == 0 || "
                          f"(enabled == 1 && {is_owner}))" if name == ENABLE else same("RegistryEnabled"))
    claims["entries"] = elsewhere("RegisteredAsset.contains(idx)", "asset_key" if name == REGISTER else None)
    claims["vaults"] = elsewhere("AssetVaultAccount.contains(idx)", "asset_key" if name == BIND else None)
    claims["keys"] = elsewhere("RouteAssetKey.contains(idx)", "route" if activating else None)
    claims["flags"] = elsewhere(get("RouteEnabled", "idx"),
                                "route" if activating or name in (PAUSE, RESUME) else None)
    paused = get("GuardianPausedAsset", "coin")
    mask = f"implies(coin != {fee_coin}, {same(paused)})" if name in (FREEZE, LIFT) else same(paused)
    claims["pauses"] = f"forall(AssetDefinitionId coin: {mask})"
    claims["nonces"] = elsewhere(get("NextOutboundNonce", "idx"), "route" if name == SEND else None)
    claims["transfers"] = elsewhere("OutboundRoute.contains(idx)", "transfer" if name == SEND else None)
    claims["messages"] = elsewhere(get("ConsumedInbound", "idx"), "message_id" if name == RECEIVE else None)
    claims["reserves"] = elsewhere(get("AssetLockedTotal", "idx"), key if name in (SEND, RECEIVE) else None)

    if name not in (REGISTER, SEND, RECEIVE):
        claims.update(balances=BALANCES, supplies=SUPPLY)
    if name == REGISTER:
        claims.update(admitted="RegistryEnabled == 1 && home_domain >= 0 && decimals >= 0 && decimals <= 28",
                      created="RegisteredAsset.contains(asset_key) && AssetRegistrant.contains(asset_key)",
                      domain=f"{get('AssetHomeDomain', 'asset_key')} == home_domain")
    if name == BIND:
        claims.update(operator=operator, binding="AssetVaultAccount.contains(asset_key) && "
                      f"{get('AssetVaultAccount', 'asset_key')} == vault_account")
    if activating:
        claims.update(
            present="RegisteredAsset.contains(asset_key) && AssetVaultAccount.contains(asset_key)",
            created=f"RouteAssetKey.contains(route) && {key} == asset_key",
            asset=f"{local} == {fee_coin} && {vault} == {get('AssetVaultAccount', 'asset_key')}",
            domain=f"remote_domain > 0 && {get('RouteRemoteDomain', 'route')} == remote_domain",
            active=f"{get('RouteEnabled', 'route')} == 1",
            operator=operator if name == OPEN else f"{AUTH} == BridgeProofAuthority",
            policy=f"{get('RouteGoverned', 'route')} == {int(name == GOVERN)} && "
                   f"{get('RouteGovernanceMessage', 'route')} == {'route' if name == OPEN else 'message_id'}",
        )
        owner = f"{get('RouteOwner', 'route')} == {AUTH}"
        claims["creator"] = (f"!old(RouteAssetKey.contains(route)) && {owner}" if name == OPEN else
                             f"implies(!old(RouteAssetKey.contains(route)), {owner})")
    if name in (PAUSE, RESUME):
        claims.update(active=f"{get('RouteEnabled', 'route')} == {int(name == RESUME)}",
                      operator=f"{is_owner} || (RouteAssetKey.contains(route) && "
                      f"{AUTH} == {get('RouteOwner', 'route')} && {get('RouteGoverned', 'route')} == 0)")
    if name in (FREEZE, LIFT):
        claims.update(operator=guardian if name == FREEZE else is_owner,
                      entry="RegisteredAsset.contains(asset_key)",
                      flag=f"{get('GuardianPausedAsset', fee_coin)} == {int(name == FREEZE)}")
    if name in (SEND, RECEIVE):
        claims.update(active=f"old(RouteAssetKey.contains(route)) && old({get('RouteEnabled', 'route')}) == 1",
                      safe=f"old({get('GuardianPausedAsset', local)}) == 0 && amount > 0")
    if name == SEND:
        claims.update(
            different=f"implies({home} == 0, {AUTH} != {vault})",
            nonce=f"result == old({get('NextOutboundNonce', 'route')})",
            saved=f"OutboundRoute.contains(transfer) && {get('OutboundRoute', 'transfer')} == route",
            issuer=f"{get('OutboundSender', 'transfer')} == {AUTH} && "
                   f"{get('OutboundRecipient', 'transfer')} == recipient",
            posted=f"{get('OutboundNonce', 'transfer')} == result && {get('OutboundStatus', 'transfer')} == 1",
        )
    if name == RECEIVE:
        claims["cap"] = f"implies({home} == 0, amount <= old({get('AssetLockedTotal', key)}))"
    return claims


def annotated(original: str) -> str:
    at = original.index("{", original.index("    hajimari("))
    initial = "".join(f"\n        ensures({term})" for term in INITIAL.values())
    source = original[:at].rstrip() + initial + "\n    " + original[at:]
    for name in METHODS:
        start = source.index(f"    kotoage fn {name}(")
        at = source.index("{", start)
        extra = "".join(f"        ensures({term})\n" for term in additions(name).values())
        source = source[:at].rstrip() + "\n" + extra + "    " + source[at:]
    return source

