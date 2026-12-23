"""Bind the reviewed DLMM router to the four transfers in Flows.route.

check_swap_arithmetic checks the two inner pool transfers and full-fill
selectors. check_asset_refunds checks the hook's quote, call and fill.
This covers the connecting router bodies and the order of the outer legs.
Deployment identity and native authority propagation remain assumptions.
"""
from __future__ import annotations

import re

from check_asset_access import declarations
from verify_contract_proofs import ROOT, permission_tokens as tokens

ROUTER = ROOT / "contracts/dlmm/dlmm_router.ko"
MODEL = ROOT / "formal/SoraSwap/Flows.lean"


def branch(src: str, dst: str, method: str) -> str:
    return f"""
        ledger::asset::transfer(source: trader, destination: RouterContractAccount,
            asset_definition: {src}, amount: amount_in,);
        prove(ledger::asset::balance(account: trader, asset_definition: {src}) ==
            old(ledger::asset::balance(account: trader, asset_definition: {src}))
            - (trader != RouterContractAccount ? amount_in : 0));
        prove(ledger::asset::balance(account: RouterContractAccount, asset_definition: {src}) ==
            old(ledger::asset::balance(account: RouterContractAccount, asset_definition: {src}))
            + (trader != RouterContractAccount ? amount_in : 0));
        let amount_out = DlmmPool::at(address: PoolContract).swap_exact_in_{method}(
            amount_in: amount_in, min_out: min_out,);
        ledger::asset::transfer(source: RouterContractAccount, destination: trader,
            asset_definition: {dst}, amount: amount_out,);
        record_swap_history(trader: trader, input_is_base: input_is_base,
            amount_in: amount_in, amount_out: amount_out, min_out: min_out,);
        return amount_out;
    """


def check(source: str, model: str) -> None:
    words = tokens(source)
    header = tokens('seiyaku DlmmRouter { import seiyaku '
                    '"../../artifacts/compiled/dlmm/dlmm_pool.to" as DlmmPool;')
    if words[:len(header)] != header:
        raise ValueError("expected DlmmRouter with its DLMM pool import")
    table = declarations(words)

    # The quantity arguments share a type. Keep their ABI order explicit.
    for name, args in (
        ("validate_route_input", "quantity _ amount, int _ direction"),
        ("quote_direct", "quantity amount_in, int input_is_base, quantity min_out"),
        ("route_swap_impl", "quantity amount_in, int input_is_base, quantity min_out"),
        ("route_swap", "quantity amount_in, int input_is_base, quantity min_out,"),
        ("route_exact_in_base", "quantity amount_in, quantity min_out,"),
        ("route_exact_in_quote", "quantity amount_in, quantity min_out,"),
    ):
        signature = tokens(f"fn {name}({args})")
        if sum(words[i:i + len(signature)] == signature
               for i, word in enumerate(words) if word == "fn") != 1:
            raise ValueError(f"review DLMM router arguments of {name}")

    def body(name: str, expected: str, kind="private", role="initializer"):
        if table.get(name) != (kind, role, tokens(expected)):
            raise ValueError(f"review DLMM router function {name}")

    # The stored binding and accounts must originate in the constructor.
    for field in ("BaseAsset", "QuoteAsset", "PoolContract", "RouterContractAccount"):
        if sum(a == field and b == "=" for a, b in zip(words, words[1:])) != 1:
            raise ValueError(f"review router assignment to {field}")
    body("hajimari", """
        require(base_asset != quote_asset, DlmmRouterError::IdenticalAssets);
        assert_valid_fee(default_fee_pips);
        RouterInitialized = 1; RouterOwner = context::authority(); RouterGuardian = guardian;
        RouterPaused = 1; BaseAsset = base_asset; QuoteAsset = quote_asset;
        DefaultFeePips = default_fee_pips; RouterContractAccount = context::seiyaku_subject();
        PoolContract = pool_contract; SwapHistoryHead = 0;
    """, "hajimari")
    body("router_config", """return (BaseAsset, QuoteAsset, DefaultFeePips,
        RouterContractAccount, PoolContract, RouterPaused);""", "view", "anyone")
    body("zero_quantity", "let quantity zero = 0; return zero;")
    body("asset_scale", """
        let definition = ledger::query::asset_definition(asset).expect(DlmmRouterError::AssetDefinitionMissing);
        return definition.numeric_scale.unwrap_or(28);
    """)
    body("assert_not_paused", "require(RouterPaused == 0, DlmmRouterError::RouterPaused);")
    body("validate_route_input", """
        assert_not_paused();
        require(amount > zero_quantity(), DlmmRouterError::InvalidAmount);
        require(direction == 0 || direction == 1, DlmmRouterError::InvalidDirection);
        let scale = asset_scale(direction == 1 ? BaseAsset : QuoteAsset);
        require(amount.div_round(divisor: 1.0, scale: scale, mode: Rounding::floor) == amount,
            DlmmRouterError::InvalidAmount);
    """)
    body("quote_direct", """
        validate_route_input(amount_in, input_is_base);
        return DlmmPool::at(address: PoolContract).quote_exact_in(
            amount_in: amount_in, input_is_base: input_is_base, min_out: min_out, require_full_fill: true);
    """, "view", "anyone")
    body("record_swap_history", """
        let record_id = SwapHistoryHead + 1;
        SwapHistoryHead = record_id;
        SwapHistoryTrader[record_id] = trader;
        SwapHistoryInputIsBase[record_id] = input_is_base;
        SwapHistoryAmountIn[record_id] = amount_in;
        SwapHistoryAmountOut[record_id] = amount_out;
        SwapHistoryMinOut[record_id] = min_out;
        SwapHistorySlot[record_id] = context::block_height();
        emit swap_executed { record_id, amount_in, amount_out, min_out, input_is_base };
    """)
    body("route_swap_impl", """
        validate_route_input(amount_in, input_is_base);
        let trader = context::authority();
        if input_is_base == 1 {
    """ + branch("BaseAsset", "QuoteAsset", "base") + "}" + branch("QuoteAsset", "BaseAsset", "quote"))
    body("route_swap", """return route_swap_impl(amount_in: amount_in,
        input_is_base: input_is_base, min_out: min_out,);""", "kotoage", "assetOps")
    for name, direction in (("base", 1), ("quote", 0)):
        body("route_exact_in_" + name, f"""return route_swap_impl(
            amount_in: amount_in, input_is_base: {direction}, min_out: min_out);""", "kotoage", "assetOps")

    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    route = """def route (input output : Asset) (user router vault : Fin n) (q paid : Nat) : List (Op n) :=
  [⟨input, .transfer user router q⟩, ⟨input, .transfer router vault q⟩,
   ⟨output, .transfer vault router paid⟩, ⟨output, .transfer router user paid⟩]"""
    if lean.count("def route ") != 1 or route + "\n\n" not in lean:
        raise ValueError("review the four principal movements in Flows.route")


if __name__ == "__main__":
    check(ROUTER.read_text(), MODEL.read_text())
    print("DLMM router quote, full-fill selectors and ordered transfer legs match Flows.route")
