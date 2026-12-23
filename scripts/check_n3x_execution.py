#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the reviewed N3xHub program and its executable Lean projection.

The comparison covers the complete Ko token stream, including the proof
statements between ledger operations. The translation to the equations is
reviewed manually. The hub assumes faithful scales, 10^-28 units, representable
arithmetic, authenticated callers and atomic host ledger execution.
"""
from __future__ import annotations

from hashlib import sha256
import re

import check_n3x as target
from verify_contract_proofs import permission_tokens as tokens

CONTRACT = target.HUB
MODEL = target.MODEL.with_name("N3xExecution.lean")
LEGS = ("Usdt", "Usdc", "Kusd")
TARGET_SHA256 = "1a747ca8181e451b26f79b5c323e18f4cc80dbfc35326c02cc411f9ba8d1e8e8"


def legs(pattern: str) -> str:
    """Expand a statement for the three legs in their wire order."""
    return "\n".join(pattern.replace("Usdt", coin).replace("usdt", coin.lower()) for coin in LEGS)


def transfers(source: str, destination: str, suffix: str) -> str:
    return legs(f"""if usdt_{suffix} > 0 {{
        ledger::asset::transfer(source: {source}, destination: {destination},
            asset_definition: UsdtAsset, amount: usdt_{suffix},);
    }}""")


def balance_checks() -> str:
    checks = []
    for coin in LEGS:
        for account, sign in (("VaultAccount", "+"), ("user", "-")):
            balance = f"ledger::asset::balance(account: {account}, asset_definition: {coin}Asset)"
            delta = f"{sign} {coin.lower()}_in" + "".join(
                f" {sign} ({other}Asset == {coin}Asset ? {other.lower()}_in : 0)"
                for other in LEGS if other != coin)
            checks.append(f"prove({balance} == old({balance}) {delta});")
    return "\n".join(checks)


def payout_check(recipient: str, suffix: str) -> str:
    balance = "ledger::asset::balance(account: who, asset_definition: coin)"
    delta = legs(f"""- (who == VaultAccount && coin == UsdtAsset ? usdt_{suffix} : 0)
                     + (who == {recipient} && coin == UsdtAsset ? usdt_{suffix} : 0)""")
    equation = f"{balance} == old({balance}) {delta}"
    if suffix == "out":
        equation = f"implies(coin != N3xAsset, {equation})"
    return f"prove(forall(AccountId who, AssetDefinitionId coin: {equation}));"


def basket_postconditions(deposit: bool) -> str:
    """Check the final ledger, summing coincident collateral legs in wire order."""
    user = "context::authority()"
    balance = "ledger::asset::balance(account: who, asset_definition: coin)"
    supply = "ledger::asset::total_supply(asset_definition: coin)"
    if not deposit:
        moved = "(old(BasketUsdt + FeeReserveUsdt) - (BasketUsdt + FeeReserveUsdt))"
        payments = legs(f"""- (who == VaultAccount && coin == UsdtAsset ? {moved} : 0)
            + (who == {user} && coin == UsdtAsset ? {moved} : 0)""")
        net = f"{balance} == old({balance}) {payments}"
        return f"""ensures(forall(AccountId who, AssetDefinitionId coin: {net} ||
            (who == {user} && coin == N3xAsset && {net} - n3x_amount)))
            ensures(forall(AssetDefinitionId coin: {supply} == old({supply})
                - (coin == N3xAsset ? n3x_amount : 0)))"""

    clauses = []
    for coin in LEGS:
        asset = coin + "Asset"
        holding = f"ledger::asset::balance(account: who, asset_definition: {asset})"
        changes = []
        for other in LEGS:
            match = "" if other == coin else f" && {asset} == {other}Asset"
            moved = other.lower() + "_in"
            changes.append(f"""- (who == {user}{match} ? {moved} : 0)
                + (who == VaultAccount{match} ? {moved} : 0)""")
        clauses.append(f"""ensures(forall(AccountId who: implies({asset} != N3xAsset,
            {holding} == old({holding}) {' '.join(changes)})))""")
    def token(account: str, sign: str) -> str:
        holding = f"ledger::asset::balance(account: {account}, asset_definition: N3xAsset)"
        return f"{holding} == old({holding}) " + legs(f"{sign} (N3xAsset == UsdtAsset ? usdt_in : 0)")

    holding = "ledger::asset::balance(account: who, asset_definition: N3xAsset)"
    unrelated = " && ".join(f"coin != {coin}Asset" for coin in (*LEGS, "N3x"))
    clauses.append(f"""ensures({token(user, "-")} || {token(user, "-")} + result)
        ensures({token("VaultAccount", "+")})
        ensures(forall(AccountId who: implies(who != {user} && who != VaultAccount,
            {holding} == old({holding}))))
        ensures(forall(AccountId who, AssetDefinitionId coin:
            implies({unrelated}, {balance} == old({balance}))))
        ensures(forall(AssetDefinitionId coin: {supply} == old({supply})
            + (coin == N3xAsset ? result : 0)))""")
    return "\n".join(clauses)


def fee_postcondition() -> str:
    balance = "ledger::asset::balance(account: who, asset_definition: coin)"
    payments = legs("""- (who == VaultAccount && coin == UsdtAsset ? old(FeeReserveUsdt) : 0)
        + (who == recipient && coin == UsdtAsset ? old(FeeReserveUsdt) : 0)""")
    return f"ensures(forall(AccountId who, AssetDefinitionId coin: {balance} == old({balance}) {payments}))"


def check_source(source: str, basket: str) -> None:
    words = tokens(source)
    pos = 0

    def expect(stage: str, snippet: str) -> None:
        nonlocal pos
        for expected in tokens(snippet.replace("E::", "N3xHubError::")):
            actual = words[pos] if pos < len(words) else "<end>"
            if actual != expected:
                context = " ".join(words[max(0, pos-6):pos])
                raise ValueError(f"N3xHub {stage} after {context!r}: expected {expected}, found {actual}")
            pos += 1

    expect("declaration", """seiyaku N3xHub {
        permission AssetOps;
        error enum N3xHubError {
            AssetDefinitionMissing = 1, InvalidAssetPrecision = 2, SelfTransfer = 3,
            DepositOffTarget = 4, InvalidTargetTolerance = 5, BasketCapExceeded = 6, UnbackedSupply = 7,
            EmptyHub = 1141175724, HubInitialized = 2935749696, HubNotInitialized = 621750500,
            HubOwnerMismatch = 1277682305, InsufficientSupply = 161969588, InvalidFee = 2782992421,
            InvalidKusdTarget = 3388377488, InvalidN3xAmount = 293191821, InvalidTargetSum = 3148869386,
            InvalidUsdcTarget = 1027685671, InvalidUsdtTarget = 765996556, NegativeKusdIn = 2227533790,
            NegativeUsdcIn = 377637138, NegativeUsdtIn = 1700176276, NoFees = 1414078325,
            ZeroMint = 2904226724, ZeroRedemption = 151701980,
        }""")
    storage = {}
    for kind, names in (
        ("int", "HubInitialized"), ("AccountId", "HubOwner"),
        ("AssetDefinitionId", "UsdtAsset UsdcAsset KusdAsset N3xAsset"),
        ("AccountId", "VaultAccount"),
        ("quantity", "BasketUsdt BasketUsdc BasketKusd TotalN3x"),
        ("int", "MintFeeBps RedeemFeeBps"),
        ("quantity", "MintFeesAccrued RedeemFeesAccrued FeeReserveUsdt FeeReserveUsdc FeeReserveKusd"),
        ("int", "TargetUsdtBps TargetUsdcBps TargetKusdBps TargetToleranceBps"),
    ):
        for name in names.split():
            storage[name] = kind
            expect("storage", f"state {kind} {name};")
    expect("basket cap", f"const quantity MAX_BASKET_TOTAL = {10**46:_};")
    expect("configuration guards", """
        fn validate_fee_bps(int fee_bps) {
            require(fee_bps >= 0, E::InvalidFee); require(fee_bps < 10_000, E::InvalidFee);
        }
        fn validate_targets(int usdt_bps, int usdc_bps, int kusd_bps) {
        """ + legs("require(usdt_bps >= 0, E::InvalidUsdtTarget);") + """
            require(usdt_bps + usdc_bps + kusd_bps == 10_000, E::InvalidTargetSum);
        }
        fn validate_target_tolerance(int tolerance_bps) {
            require(tolerance_bps >= 0 && tolerance_bps <= 10_000, E::InvalidTargetTolerance);
        }""")
    expect("scale and fee helpers", """
        fn asset_scale(AssetDefinitionId _ asset) -> int {
            let definition = ledger::query::asset_definition(asset).expect(E::AssetDefinitionMissing);
            return definition.numeric_scale.unwrap_or(28);
        }
        fn assert_supply_issued_by_hub(AssetDefinitionId _ n3x_asset, quantity _ issued) {
            let definition = ledger::query::asset_definition(n3x_asset).expect(E::AssetDefinitionMissing);
            require(definition.total_quantity <= issued, E::UnbackedSupply);
        }
        fn floor_at_scale(quantity _ amount, int _ scale) -> quantity {
            return amount.div_round(divisor: 1.0, scale: scale, mode: Rounding::floor);
        }
        fn fee_amount(quantity _ amount, int _ fee_bps, int _ scale) -> quantity {
            return amount.mul_div_round(multiplier: decimal::from_int(value: fee_bps),
                divisor: 10_000, scale: scale, mode: Rounding::floor,);
        }
        fn deposit_fee(quantity _ amount, AssetDefinitionId _ asset) -> quantity {
            let scale = asset_scale(asset);
            require(floor_at_scale(amount, scale) == amount, E::InvalidAssetPrecision);
            return fee_amount(amount, MintFeeBps, scale);
        }""")
    expect("authority", """
        fn assert_initialized_impl() { require(HubInitialized == 1, E::HubNotInitialized); }
        fn assert_owner() { require(HubOwner == context::authority(), E::HubOwnerMismatch); }
        fn assert_not_vault(AccountId account) { require(account != VaultAccount, E::SelfTransfer); }""")

    # The existing extractor translates the four target helpers into
    # N3x.Extracted. Pin their contiguous extent too, so an extra declaration
    # between helpers, or equivalent text elsewhere, cannot bypass review.
    stop = words.index("init_owner", pos) - 1
    if sha256(" ".join(words[pos:stop]).encode()).hexdigest() != TARGET_SHA256:
        raise ValueError("review N3xHub weight_units or deposit_on_target helpers")
    target.check(source, basket)
    pos = stop
    expect("init_owner", "fn init_owner() -> AccountId { return context::authority(); }")
    inputs = "quantity usdt_in, quantity usdc_in, quantity kusd_in"
    net = legs("let net_usdt = usdt_in - usdt_fee;")
    expect("mint_terms", f"""
        fn mint_terms({inputs.replace("quantity ", "quantity _ ")}) -> (quantity, quantity, quantity, quantity) {{
            assert_initialized_impl();
            {legs("require(usdt_in >= 0, E::NegativeUsdtIn);")}
            {legs("let usdt_fee = deposit_fee(usdt_in, UsdtAsset);")}
            {net}
            require(usdt_in <= MAX_BASKET_TOTAL && usdc_in <= MAX_BASKET_TOTAL && kusd_in <= MAX_BASKET_TOTAL,
                E::BasketCapExceeded,);
            require(BasketUsdt + BasketUsdc + BasketKusd + net_usdt + net_usdc + net_kusd <= MAX_BASKET_TOTAL,
                E::BasketCapExceeded,);
            require(deposit_on_target(net_usdt, net_usdc, net_kusd), E::DepositOffTarget);
            let net = net_usdt + net_usdc + net_kusd;
            return (floor_at_scale(net, asset_scale(N3xAsset)), usdt_fee, usdc_fee, kusd_fee);
        }}""")
    expect("redemption_leg", """
        fn redemption_leg(quantity _ basket, quantity _ burned, quantity _ supply, int _ scale,
                int _ fee_bps) -> (quantity, quantity) {
            let gross = basket.mul_div_round(multiplier: decimal::from_quantity(value: burned),
                divisor: decimal::from_quantity(value: supply), scale: scale, mode: Rounding::floor,);
            let fee = fee_amount(gross, fee_bps, scale);
            return (gross - fee, fee);
        }""")
    expect("redemption_terms", """
        fn redemption_terms(quantity _ n3x_amount) -> (quantity, quantity, quantity, quantity, quantity, quantity) {
            assert_initialized_impl();
            let total = TotalN3x;
            require(total > 0, E::EmptyHub);
            require(n3x_amount > 0, E::InvalidN3xAmount);
            require(n3x_amount <= total, E::InsufficientSupply);
            require(floor_at_scale(n3x_amount, asset_scale(N3xAsset)) == n3x_amount, E::InvalidAssetPrecision);
        """ + legs("let usdt = redemption_leg(BasketUsdt, n3x_amount, total, asset_scale(UsdtAsset), RedeemFeeBps);")
        + """return (usdt.0, usdc.0, kusd.0, usdt.1, usdc.1, kusd.1);
        }""")
    expect("main", """view fn main() authorize(anyone) -> quantity {
        if HubInitialized == 1 { return TotalN3x; } return 0; }""")
    expect("hajimari", """
        hajimari(AssetDefinitionId usdt_asset, AssetDefinitionId usdc_asset, AssetDefinitionId kusd_asset,
            AssetDefinitionId n3x_asset, AccountId vault_account, int target_usdt_bps, int target_usdc_bps,
            int target_kusd_bps, int mint_fee_bps, int redeem_fee_bps,) {
            validate_targets(usdt_bps: target_usdt_bps, usdc_bps: target_usdc_bps, kusd_bps: target_kusd_bps,);
            validate_fee_bps(mint_fee_bps); validate_fee_bps(redeem_fee_bps);
            assert_supply_issued_by_hub(n3x_asset, 0);
            HubOwner = init_owner();
            UsdtAsset = usdt_asset; UsdcAsset = usdc_asset; KusdAsset = kusd_asset;
            N3xAsset = n3x_asset; VaultAccount = vault_account;
            BasketUsdt = 0; BasketUsdc = 0; BasketKusd = 0; TotalN3x = 0;
            MintFeeBps = mint_fee_bps; RedeemFeeBps = redeem_fee_bps;
            MintFeesAccrued = 0; RedeemFeesAccrued = 0;
            FeeReserveUsdt = 0; FeeReserveUsdc = 0; FeeReserveKusd = 0;
            TargetUsdtBps = target_usdt_bps; TargetUsdcBps = target_usdc_bps; TargetKusdBps = target_kusd_bps;
            TargetToleranceBps = 0; HubInitialized = 1;
        }""")
    quote = "let terms = mint_terms(usdt_in, usdc_in, kusd_in);"
    expect("quote_mint", f"view fn quote_mint({inputs},) authorize(anyone) -> quantity {{ {quote} return terms.0; }}")
    for name, kind, result in (
        ("quote_redeem", "quantity", "terms.0 + terms.1 + terms.2"),
        ("quote_redemption_assets", "(quantity, quantity, quantity)", "(terms.0, terms.1, terms.2)"),
    ):
        expect(name, f"""view fn {name}(quantity n3x_amount) authorize(anyone) -> {kind} {{
            let terms = redemption_terms(n3x_amount); return {result}; }}""")
    for name, fields in (
        ("assert_initialized", "TotalN3x"),
        ("target_tolerance_bps", "TargetToleranceBps"),
        ("hub_config", "UsdtAsset UsdcAsset KusdAsset N3xAsset VaultAccount MintFeeBps RedeemFeeBps "
                       "TargetUsdtBps TargetUsdcBps TargetKusdBps"),
        ("mirror_state", "HubInitialized BasketUsdt BasketUsdc BasketKusd TotalN3x MintFeeBps RedeemFeeBps "
                         "MintFeesAccrued RedeemFeesAccrued TargetUsdtBps TargetUsdcBps TargetKusdBps"),
        ("fee_reserve_state", "FeeReserveUsdt FeeReserveUsdc FeeReserveKusd MintFeesAccrued RedeemFeesAccrued"),
    ):
        keys = fields.split()
        types = [storage[key] for key in keys]
        kind = types[0] if len(keys) == 1 else "(" + ",".join(types) + ")"
        values = keys[0] if len(keys) == 1 else "(" + ",".join(keys) + ")"
        expect(name, f"view fn {name}() authorize(anyone) -> {kind} {{ assert_initialized_impl(); return {values}; }}")

    supply = "ledger::asset::total_supply(asset_definition: N3xAsset)"
    all_supply = "ledger::asset::total_supply(asset_definition: coin)"
    user = "let user = context::authority(); assert_not_vault(user);"
    fees = "let usdt_fee = terms.1; let usdc_fee = terms.2; let kusd_fee = terms.3;"
    accrue = legs("FeeReserveUsdt = FeeReserveUsdt + usdt_fee;")
    config = """ensures(VaultAccount == old(VaultAccount) && HubOwner == old(HubOwner) &&
        UsdtAsset == old(UsdtAsset) && UsdcAsset == old(UsdcAsset) &&
        KusdAsset == old(KusdAsset) && N3xAsset == old(N3xAsset))"""
    def counters(kind: str, other: str) -> str:
        return f"""ensures({other}FeesAccrued == old({other}FeesAccrued) &&
            {kind}FeesAccrued + old(FeeReserveUsdt + FeeReserveUsdc + FeeReserveKusd) ==
                old({kind}FeesAccrued) + FeeReserveUsdt + FeeReserveUsdc + FeeReserveKusd)"""

    growth = """ensures(FeeReserveUsdt >= old(FeeReserveUsdt) &&
        FeeReserveUsdc >= old(FeeReserveUsdc) && FeeReserveKusd >= old(FeeReserveKusd))"""
    expect("deposit_and_mint", f"""
        kotoage fn deposit_and_mint({inputs},) authorize(AssetOps) -> quantity
            {counters("Mint", "Redeem")} {config}
            ensures({supply} == old({supply}) + result)
            ensures(TotalN3x == old(TotalN3x) + result) ensures(context::authority() != VaultAccount)
            ensures(usdt_in >= 0 && usdc_in >= 0 && kusd_in >= 0) {growth} ensures(result > 0)
            {legs("ensures(BasketUsdt + FeeReserveUsdt == old(BasketUsdt + FeeReserveUsdt) + usdt_in)")}
            {basket_postconditions(True)}
        {{
            {user} assert_supply_issued_by_hub(N3xAsset, TotalN3x);
            {quote} let minted = terms.0; {fees}
            let fee = usdt_fee + usdc_fee + kusd_fee; {net}
            require(minted > 0, E::ZeroMint);
            {transfers("user", "VaultAccount", "in")}
            {balance_checks()}
            ledger::asset::mint(account: user, asset_definition: N3xAsset, amount: minted);
            prove(forall(AssetDefinitionId coin: {all_supply} == old({all_supply}) + (coin == N3xAsset ? minted : 0)));
            {legs("BasketUsdt = BasketUsdt + net_usdt;")} {accrue}
            TotalN3x = TotalN3x + minted; MintFeesAccrued = MintFeesAccrued + fee;
            return minted;
        }}""")
    total = "BasketUsdt + BasketUsdc + BasketKusd + FeeReserveUsdt + FeeReserveUsdc + FeeReserveKusd"
    holding = "ledger::asset::balance(account: user, asset_definition: N3xAsset)"
    expect("burn_and_redeem", f"""
        kotoage fn burn_and_redeem(quantity n3x_amount) authorize(AssetOps) -> quantity
            {counters("Redeem", "Mint")} {config}
            ensures(BasketUsdt + FeeReserveUsdt <= old(BasketUsdt + FeeReserveUsdt) &&
                BasketUsdc + FeeReserveUsdc <= old(BasketUsdc + FeeReserveUsdc) &&
                BasketKusd + FeeReserveKusd <= old(BasketKusd + FeeReserveKusd))
            ensures({supply} == old({supply}) - n3x_amount)
            ensures(TotalN3x == old(TotalN3x) - n3x_amount) ensures(context::authority() != VaultAccount)
            {growth} ensures(n3x_amount > 0) ensures(result > 0)
            ensures({total} == old({total}) - result)
            {basket_postconditions(False)}
        {{
            {user} let terms = redemption_terms(n3x_amount);
            let usdt_out = terms.0; let usdc_out = terms.1; let kusd_out = terms.2;
            let usdt_fee = terms.3; let usdc_fee = terms.4; let kusd_fee = terms.5;
            let redeemed = usdt_out + usdc_out + kusd_out;
            require(redeemed > 0, E::ZeroRedemption);
            ledger::asset::burn(account: user, asset_definition: N3xAsset, amount: n3x_amount);
            prove({holding} == old({holding}) - n3x_amount || {holding} == old({holding}));
            prove(forall(AssetDefinitionId coin: {all_supply} == old({all_supply}) - (coin == N3xAsset ? n3x_amount : 0)));
            {transfers("VaultAccount", "user", "out")}
            {payout_check("user", "out")}
            {legs("BasketUsdt = BasketUsdt - (usdt_out + usdt_fee);")} {accrue}
            RedeemFeesAccrued = RedeemFeesAccrued + usdt_fee + usdc_fee + kusd_fee;
            TotalN3x = TotalN3x - n3x_amount;
            return redeemed;
        }}""")
    expect("set_target_tolerance_bps", """
        kotoage fn set_target_tolerance_bps(int tolerance_bps) authorize(AssetOps) {
            assert_initialized_impl(); assert_owner(); validate_target_tolerance(tolerance_bps);
            TargetToleranceBps = tolerance_bps;
        }""")
    expect("claim_fees", f"""
        kotoage fn claim_fees(AccountId recipient) authorize(AssetOps) -> quantity
            ensures(MintFeesAccrued == old(MintFeesAccrued) && RedeemFeesAccrued == old(RedeemFeesAccrued))
            {config}
            ensures(BasketUsdt == old(BasketUsdt) && BasketUsdc == old(BasketUsdc) &&
                BasketKusd == old(BasketKusd) && TotalN3x == old(TotalN3x))
            ensures(forall(AssetDefinitionId coin: {all_supply} == old({all_supply})))
            ensures(context::authority() == HubOwner)
            ensures(recipient != VaultAccount)
            ensures(old(FeeReserveUsdt) >= 0 && old(FeeReserveUsdc) >= 0 && old(FeeReserveKusd) >= 0)
            ensures(result > 0)
            ensures(result == old(FeeReserveUsdt + FeeReserveUsdc + FeeReserveKusd))
            ensures(FeeReserveUsdt == 0 && FeeReserveUsdc == 0 && FeeReserveKusd == 0)
            {fee_postcondition()}
        {{
            assert_initialized_impl(); assert_owner(); assert_not_vault(recipient);
            {legs("let usdt_amount = FeeReserveUsdt;")}
            let total_claimed = usdt_amount + usdc_amount + kusd_amount;
            require(total_claimed > 0, E::NoFees);
            {legs("FeeReserveUsdt = 0;")}
            {transfers("VaultAccount", "recipient", "amount")}
            {payout_check("recipient", "amount")}
            return total_claimed;
        }} }}""")
    if pos != len(words):
        raise ValueError("unexpected code after N3xHub")


# Pin the reviewed Lean equations separately from the proofs. Keep indentation
# and declaration order, including private ledger updates and opening directives.
SUPPORT = ("Pricing", "N3x", "N3xLedger", "Ledger")
REVIEWED = {
    "N3xExecution": "29a3e7921ad75a06c9b24ed2ba946a7481faa467e39b9e9e88a1894536cce64d",
    "Pricing": "0dc91be894550f99e0b1a364e0351a73c2db88541fd2ca035f6d9e71964ae35c",
    "N3x": "85599653b052d6b57bd40b2970a1a777ceb270133a83ee716aeb41fc78531378",
    "N3xLedger": "53375d0b8b07d4cb189d2e409a85cac3f3d98b3ec53b558214e491e3b8c49acc",
    "Ledger": "d8371fb5f8ac8e48129cb4a0b1195f277df687001098c9218d60cffed3a32fc1",
}


def lean_code(source: str) -> str:
    def remove(match):
        if "/-" in match[0][2:]:
            raise ValueError("review nested comments in N3X projection")
        return " "

    code = re.sub(r"/-.*?-/|--[^\n]*", remove, source, flags=re.S)
    if any(marker in code for marker in ('"', "/-", "-/")):
        raise ValueError("review literals or comments in N3X projection")
    return "\n".join(line.rstrip() for line in code.splitlines() if line.strip())


def equations(model: str, support: dict[str, str]) -> dict[str, str]:
    code = lean_code(model)
    if code.count("namespace Projection") != 1 or code.count("end Projection") != 1:
        raise ValueError("expected one N3xExecution projection")
    prefix, end, _ = code.partition("\nend Projection\n")
    if not end:
        raise ValueError("missing end of N3xExecution projection")
    sections = {"N3xExecution": prefix}
    if support.keys() != set(SUPPORT):
        raise ValueError("missing or unexpected N3xExecution dependencies")
    for name, source in support.items():
        # These files have top-level declarations and indented continuations.
        # Pricing is shared with unrelated markets. Only down is used here.
        lines = lean_code(source)
        if name == "Pricing":
            lines = lines.partition("\ntheorem floor_spec ")[0]
        sections[name] = "\n".join(block for block in re.split(r"\n(?=\S)", lines)
                                   if not block.startswith(("theorem ", "private theorem ")))
    return sections


def dependencies() -> dict[str, str]:
    return {name: MODEL.with_name(name + ".lean").read_text() for name in SUPPORT}


def check(source: str, model: str, support: dict[str, str] | None = None) -> None:
    shared = dependencies() if support is None else support
    for name, section in equations(model, shared).items():
        if sha256(section.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review {name}.lean equations used by N3xExecution")
    check_source(source, shared["N3x"])


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Checked N3xHub configuration, guards, quotes, accounting and ordered operations against N3xExecution")
