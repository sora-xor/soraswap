"""Project SccpBridge's three asset roots into BridgeCustody and Settlement.

Assume correct immutable bindings, current controls and asset/route lookups,
authenticated authorities, representable amounts and nonces, and a faithful
projection of names. Native escrow and remote proofs are outside this check.
"""
from __future__ import annotations

import re
from string import Template

from contract_projection import reviewed_tokens
from check_asset_access import declarations
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = ROOT / "contracts/bridge/sccp_bridge.ko"
MODEL = ROOT / "formal/SoraSwap/BridgeCustody.lean"
SETTLEMENT = ROOT / "formal/SoraSwap/Settlement.lean"


def project(source: str) -> tuple[str, str]:
    words = reviewed_tokens(source)
    table = declarations(words)
    if words[:3] != ["seiyaku", "SccpBridge", "{"]:
        raise ValueError("unexpected bridge contract")
    ops = {"==": "=", "!=": "≠", ">": ">", ">=": "≥", "<": "<", "<=": "≤", "+": "+", "-": "-"}
    values = {}
    checked = set()

    def body(signature, code):
        name = signature.partition("(")[0]
        kind = ("kotoage", "assetOps") if "authorize" in signature else ("private", "initializer")
        if table.get(name, ())[:2] != kind:
            raise ValueError(f"unexpected authority for {name}")
        checked.add(name)
        # reviewed_tokens pins the annotated settlement and listing paths.
        # Match every remaining token, including the transfer helper proofs.
        pattern = tokens(("fn " + signature + "{" + code + "}").replace("E::", "SccpBridgeError::"))
        start = next(i for i, w in enumerate(words) if w == "fn" and words[i+1] == name)
        for expected, actual in zip(pattern, words[start:start+len(pattern)], strict=True):
            if expected.startswith("SLOT_"):
                key, value = expected[5:], ops.get(actual)
                if value is None or values.setdefault(key, value) != value:
                    raise ValueError(f"review {key} in {name}")
            elif expected != actual:
                raise ValueError(f"expected {expected} in {name}, found {actual}")

    body("zero_quantity() -> quantity", "let quantity zero = 0; return zero;")
    body("sora_domain() -> int", "return 0;")
    body("assert_proof_authority()", """
        require(BridgeProofAuthority == context::authority(), E::BridgeProofAuthorityMismatch,);""")
    body("assert_asset_exists(Name asset_key)", """
        require(RegisteredAsset.contains(asset_key), E::AssetMissing);
        require(AssetRegistrant.contains(asset_key), E::AssetMissing);""")
    body("asset_home_domain_value(Name asset_key) -> int", """
        assert_asset_exists(asset_key); return AssetHomeDomain.get(asset_key).unwrap_or(0);""")
    body("asset_locked_value(Name asset_key) -> quantity",
         "return AssetLockedTotal.get(asset_key).unwrap_or(zero_quantity());")
    body("asset_guardian_paused(AssetDefinitionId asset) -> int", "return GuardianPausedAsset.get(asset).unwrap_or(0);")
    body("assert_route_exists(Name route)", """
        require(RouteAssetKey.contains(route), E::RouteMissing); require(RouteOwner.contains(route), E::RouteMissing);""")
    for field, kind, state, default in (
        ("asset_key", "Name", "RouteAssetKey", "route"),
        ("local_asset", "AssetDefinitionId", "RouteLocalAsset", "ListingFeeAsset"),
        ("vault", "AccountId", "RouteVaultAccount", "TreasuryAccount"),
    ):
        body(f"route_{field}_value(Name route) -> {kind}",
             f"assert_route_exists(route); return {state}.get(route).unwrap_or({default});")
    body("assert_route_asset_not_paused(Name route)", """
        require(asset_guardian_paused(route_local_asset_value(route)) == 0, E::AssetPaused,);""")

    balance = "ledger::asset::balance(account: who, asset_definition: coin)"
    supply = "ledger::asset::total_supply(asset_definition: coin)"
    body("move_asset_if_needed(AccountId source, AccountId destination, AssetDefinitionId asset, quantity amount,)", f"""
        if amount SLOT_fee zero_quantity() {{
            require(source != destination, E::SelfTransfer); prove(source != destination && amount > 0);
            ledger::asset::transfer(source: source, destination: destination, asset_definition: asset, amount: amount,);
            prove(forall(AccountId who, AssetDefinitionId coin: {balance} == old({balance})
                - (who == source && coin == asset ? amount : 0) + (who == destination && coin == asset ? amount : 0)));
            prove(forall(AssetDefinitionId coin: {supply} == old({supply})));
        }}""")
    body("charge_listing_fee(AccountId registrant)", """
        if registrant SLOT_distinct TreasuryAccount {
            move_asset_if_needed(source: registrant, destination: TreasuryAccount,
                asset: ListingFeeAsset, amount: ListingFeeAmount,);
        }""")
    body("register_bridge_asset(Name asset_key, AssetDefinitionId asset, int home_domain, int decimals,) authorize(AssetOps)", """
        require(RegistryEnabled == 1, E::RegistryDisabled);
        require(!RegisteredAsset.contains(asset_key), E::AssetExists);
        require(home_domain SLOT_domain 0, E::InvalidHomeDomain);
        require(decimals SLOT_low 0 && decimals SLOT_high 28, E::InvalidDecimals);
        let registrant = context::authority(); charge_listing_fee(registrant);
        RegisteredAsset[asset_key] = asset; AssetRegistrant[asset_key] = registrant;
        AssetHomeDomain[asset_key] = home_domain; AssetDecimals[asset_key] = decimals;
        AssetListingPaid[asset_key] = ListingFeeAmount;""")

    # The guarded branch moves the home asset. The other branch burns
    # or mints a remote asset and leaves the lock map untouched.
    def branch(name, account, action, home):
        body(f"{name}(Name route, AccountId {account}, quantity amount)", f"""
            let asset_key = route_asset_key_value(route);
            let local_asset = route_local_asset_value(route); let vault = route_vault_value(route);
            if asset_home_domain_value(asset_key) SLOT_home sora_domain() {{ {home} }} else {{
                ledger::asset::{action}(account: {account}, asset_definition: local_asset, amount: amount);
            }}""")

    branch("spend_outbound", "sender", "burn", """
        move_asset_if_needed(source: sender, destination: vault, asset: local_asset, amount: amount,);
        AssetLockedTotal[asset_key] = asset_locked_value(asset_key) SLOT_lock amount;""")
    branch("settle_inbound", "recipient", "mint", """
        let locked = asset_locked_value(asset_key); require(amount SLOT_cap locked, E::ReleaseExceedsLocked);
        AssetLockedTotal[asset_key] = locked SLOT_release amount;
        if recipient != vault {
            move_asset_if_needed(source: vault, destination: recipient, asset: local_asset, amount: amount,);
        }""")
    route = """assert_route_exists(route);
        require(RouteEnabled.get(route).unwrap_or(0) == 1, E::RouteDisabled); assert_route_asset_not_paused(route);"""
    positive = "require(amount SLOT_positive zero_quantity(), E::InvalidAmount);"
    body("lock_to_remote(Name route, Name transfer, Name recipient, quantity amount,) authorize(AssetOps) -> int", f"""
        {route} require(!OutboundRoute.contains(transfer), E::TransferExists); {positive}
        let next_nonce = NextOutboundNonce.get(route).unwrap_or(1); let sender = context::authority();
        spend_outbound(route: route, sender: sender, amount: amount);
        OutboundRoute[transfer] = route; OutboundSender[transfer] = sender; OutboundRecipient[transfer] = recipient;
        OutboundAmount[transfer] = amount; OutboundNonce[transfer] = next_nonce; OutboundStatus[transfer] = 1;
        NextOutboundNonce[route] = next_nonce SLOT_nonce 1; return next_nonce;""")
    body("finalize_inbound(Name route, Name message_id, AccountId recipient, quantity amount,) authorize(AssetOps)", f"""
        assert_proof_authority(); {route} {positive}
        require(ConsumedInbound.get(message_id).unwrap_or(0) == 0, E::MessageConsumed,);
        settle_inbound(route: route, recipient: recipient, amount: amount); ConsumedInbound[message_id] = 1;""")

    # Outside these paths, initialization of a route's nonce is the only
    # mutation allowed on the settlement records.
    body("""store_route(AccountId owner, Name route, Name asset_key, int remote_domain,
                        int governed, Name governance_message,)""", """
        RouteOwner[route] = owner; RouteAssetKey[route] = asset_key; RouteRemoteDomain[route] = remote_domain;
        RouteLocalAsset[route] = registered_asset_value(asset_key); RouteVaultAccount[route] = asset_vault_value(asset_key);
        RouteEnabled[route] = 1; RouteGoverned[route] = governed; RouteGovernanceMessage[route] = governance_message;
        if !NextOutboundNonce.contains(route) { NextOutboundNonce[route] = 1; }""")
    writers = {"move_asset_if_needed", "charge_listing_fee", "register_bridge_asset",
               "spend_outbound", "settle_inbound", "lock_to_remote", "finalize_inbound"}
    for name, (_, _, other) in table.items():
        if name in checked:
            continue
        if writers.intersection(other):
            raise ValueError(f"unreviewed asset call in {name}")
        for i, token in enumerate(other):
            if token.startswith("Outbound") or token in ("NextOutboundNonce", "AssetLockedTotal", "ConsumedInbound"):
                if other[i+1:i+3] not in ([".", "get"], [".", "contains"]):
                    raise ValueError(f"unreviewed {token} access in {name}")
            if other[i:i+4] == ["ledger", "::", "asset", "::"]:
                raise ValueError(f"unreviewed ledger operation in {name}")
    # The Lean guard places zero on the left.
    values["positive"] = {">": "<", "≥": "≤", "<": ">", "≤": "≥"}.get(values["positive"], values["positive"])
    return LISTING.substitute(values), OPERATIONS.substitute(values)


LISTING = Template("""namespace Projection

def register (auth : Ledger.Admit n) (s : Book n) (enabled : Bool)
    (treasury caller : Fin n) (coin : Ledger.Asset) (fee : Nat)
    (key : Key) (asset : Ledger.Asset) (home decimals : Int) : Option (Book n) := do
  guard (enabled ∧ (s.entries key).isNone ∧ home $domain 0 ∧ decimals $low 0 ∧ decimals $high 28)
  let out ← if caller $distinct treasury ∧ fee $fee 0 then
      Ledger.step auth s.ledger ⟨coin, .transfer caller treasury fee⟩
    else some s.ledger
  return ⟨out, fun i => if i = key then some ⟨asset, caller, home, decimals, fee⟩ else s.entries i⟩

end Projection""")

OPERATIONS = Template("""def initial (ledger : Ledger.State n) : State n :=
  ⟨ledger, fun _ => 0, fun _ => 1, fun _ => none, fun _ => false⟩

def permitted (c : Registry n) (p : Controls n) (s : State n) (e : Call n) : Bool :=
  let k := c.key e.route
  p.registered e.route && p.enabled e.route && !p.paused (c.asset k) &&
  decide (0 $positive e.amount) &&
  match e.direction with
  | .send sender _ =>
    (s.outbound e.id).isNone && (c.homeDomain k != 0 || sender != c.vault k)
  | .receive caller _ =>
    caller == p.proofAuthority && !s.consumed e.id &&
    (c.homeDomain k != 0 || decide (e.amount $cap s.locked k))

def operation (c : Registry n) (e : Call n) : Option (Ledger.Op n) :=
  let k := c.key e.route
  let asset := c.asset k
  let vault := c.vault k
  match e.direction with
  | .send sender _ =>
    if c.homeDomain k $home 0 then some ⟨asset, .transfer sender vault e.amount⟩
    else some ⟨asset, .burn sender e.amount⟩
  | .receive _ recipient =>
    if c.homeDomain k $home 0 then
      if recipient = vault then none else some ⟨asset, .transfer vault recipient e.amount⟩
    else some ⟨asset, .mint recipient e.amount⟩

def effect (auth : Ledger.Admit n) (l : Ledger.State n) : Option (Ledger.Op n) → Option (Ledger.State n)
  | none => some l
  | some op => Ledger.step auth l op

def record (c : Registry n) (s : State n) (e : Call n) (l : Ledger.State n) : State n :=
  let k := c.key e.route
  let locked := fun key =>
    if key = k ∧ c.homeDomain k $home 0 then
      if e.outgoing then s.locked key $lock e.amount else s.locked key $release e.amount
    else s.locked key
  match e.direction with
  | .send sender recipient =>
    let entry : Outbound n := ⟨e.route, sender, recipient, e.amount, s.nextNonce e.route⟩
    { s with
      ledger := l
      locked
      nextNonce := fun r => if r = e.route then s.nextNonce r $nonce 1 else s.nextNonce r
      outbound := fun id => if id = e.id then some entry else s.outbound id }
  | .receive _ _ =>
    { s with ledger := l, locked, consumed := fun id => if id = e.id then true else s.consumed id }

def settle (c : Registry n) (p : Controls n) (auth : Ledger.Admit n)
    (s : State n) (e : Call n) : Option (State n) :=
  if permitted c p s e then
    (effect auth s.ledger (operation c e)).map (record c s e)
  else none""")


def check(source: str, model: str, settlement: str | None = None):
    def code(lean):
        lean = re.sub(r"/-.*?-/|--[^\n]*", "", lean, flags=re.S)
        if any(marker in lean for marker in ('"', '/-', '-/')):
            raise ValueError("unexpected literal or comment in bridge model")
        return re.sub(r"\n\n+", "\n\n", lean)

    listing, operations = project(source)
    first = code(model)
    second = code(SETTLEMENT.read_text() if settlement is None else settlement)
    if first.count("namespace Projection") != 1 or "\n" + listing + "\n" not in first:
        raise ValueError("review listing against BridgeCustody.Projection")
    outgoing = """def Call.outgoing (e : Call n) : Bool :=
  match e.direction with
  | .send .. => true
  | .receive .. => false"""
    if (second.count("def settle ") != 1 or "\n" + operations + "\n\nvariable " not in second
            or "\n" + outgoing + "\n\nstructure Outbound" not in second):
        raise ValueError("review outgoing and incoming operations against Settlement.lean")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Bridge listing and local settlement match the Lean projections")
