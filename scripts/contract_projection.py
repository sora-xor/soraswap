"""Bind proof annotations separately from the executable shapes in the Lean models."""
from __future__ import annotations

import hashlib
import json

from verify_contract_proofs import permission_tokens


# Each entry covers the complete proof syntax in the indicated functions, including
# its position among the executable tokens. The contract proof gate also checks
# the compiler's claim text, obligation counts and certificates for these sources.
REVIEWED = {
    "RwaMarket": (
        "request_redemption settle_redemption cancel_redemption",
        "cf69414b5fba3554eee38313885030a81f3419b3fb598fecce6636a7e58b8973",
    ),
    "VaultManager": (
        "deposit request_redeem claim_redeem",
        "3c252e2f0ae1df99c203ee647a86a61677588cf3446e7b3687aec20ea58cc7fc",
    ),
    "DlmmPool": (
        "move_asset_if_needed ensure_bin_indexed credit_bin_fee add_position_liquidity seed_bin "
        "seed_launchpad_liquidity add_position_liquidity_impl collect_position_fees swap_plan "
        "swap_direction swap_exact_in swap_exact_in_base swap_exact_in_quote "
        "remove_position_liquidity",
        "bd7d7d4169735b2035ed6c3779a648168bb9f923d397d7bb668faed3eb67564d",
    ),
    "PerpsEngine": (
        "funded_slots abs_int max_int min_int "
        "normalized_scan_cursor wrapped_market_slot move_asset_if_needed "
        "collect_collateral reserve_margin release_margin_reserve settle_collateral trader_gain "
        "settle_position_funding assert_market_accepts_risk append_active_position "
        "remove_active_position liquidate_position liquidate_position_native "
        "process_liquidation_candidate process_liquidation_candidate_native native_lifecycle_tick "
        "fund_collateral_pool withdraw_collateral_surplus claim_funding_owed open_position "
        "add_margin remove_margin run_liquidation_pass close_position modify_position "
        "position_notional required_initial_margin required_maintenance_margin unrealized_pnl "
        "settle_and_value apply_margin_change finish_liquidation",
        "4c01d5cf445216efb6a087129bb3a5d5bea8b31eefa2684aa0a692aeed18d3df",
    ),
    "SccpBridge": (
        "spend_outbound settle_inbound register_bridge_asset lock_to_remote finalize_inbound",
        "4eb33e2d7e5e10f675b615704733f5d8d20fbcca3671dbee58863df196819626",
    ),
    "PortfolioMargin": (
        "move_market_collateral deposit_collateral withdraw_collateral liquidate_account",
        "866622ec4d5b3959cfa8f96dbcc6de381c060cc37ae85715994fdb291ddf2df3",
    ),
    "OperatorRegistry": (
        "move_asset bond withdraw_bond accrue_fees claim_fees",
        "902b51809e09b51be3da7233ecaab13abc21663af21aea83c060a30830f6fc58",
    ),
    "Farm": (
        "move_asset_if_needed sync_slot_impl fund_rewards stake unstake claim",
        "b2d9d2fe4ba6d38332bc543ed2a93304c993bfc24f797dec152ab17c20f188d6",
    ),
    "IntentSettlementRouter": (
        "move_asset open_intent cancel_intent fill_intent",
        "83bdc4861d0f6c2118552fd86928eadef29d2460ddef74dd777ceabbcd6cf2ce",
    ),
    "ConditionalEscrow": (
        "accept_impl accept_escrow native_by_call_settle open_escrow cancel_escrow refund_expired",
        "0ff3a700fcf9e2b7e2077d8bd4d4161fdae00ba19c62eb39376425b75cc7e2ca",
    ),
    "DlmmHookManager": (
        "move_asset_if_needed settle_twamm_slice cancel_twamm remove_stale_twamm native_twamm_tick "
        "allocate_slot schedule_twamm claim_twamm",
        "3dcbeb77226741d9c365755ff3e3cda40b58858042d4ee14d19bc92458f0f8f5",
    ),
    "EpochAuction": (
        "epoch_status_for epoch_clearing_tick_for epoch_clearing_base_for "
        "epoch_bid_base_at_clearing_for epoch_ask_base_at_clearing_for quote_for_base "
        "lot_for_tick whole_lots capacity_for_order move_asset_if_needed "
        "capacity_before_order settle_order submit_order cancel_order",
        "f14572ee01124bbf9a59b960042bb89b2317416957eb554d50c7fbf6404014eb",
    ),
    "OptionsFactory": (
        "move_settlement_asset credit_writer debit_writer close_position sync_series "
        "fund_series_collateral close_series buy_shout buy_outperformance exercise_shout_position "
        "exercise_outperformance_position settle_expired_position withdraw_surplus "
        "withdraw_series_collateral",
        "ad5baeca49040c1186e5054d64f3e76a89817354a32bd6723e35c353d2ddf5c5",
    ),
    "PolicyManager": (
        "move_asset pay_claim fund_reserve route_claim push_claim withdraw_surplus register_policy "
        "native_lifecycle_tick",
        "7dcd620d8b14c35e56435939e315d493cb2b29aba8e9448c7cc29d089ede39ae",
    ),
    "SaleFactory": (
        "move_asset_if_needed create_token_sale deposit_seed_inventory deposit_claim_inventory "
        "seed_liquidity finalize_sale_activation withdraw_inventory contribute_recorded "
        "claim_allocation refund_allocation",
        "782cb14a5a42d6dd97d750886ef7136d680a2b577034db14701be662905d78a0",
    ),
}


def separate(words: list[str], functions: set[str]) -> tuple[list[str], str]:
    """Project only pinned clauses. Keep strings atomic and require balanced calls."""
    code, clauses = [], []
    function, start, i = "", 0, 0
    while i < len(words):
        if words[i] == "fn" and i + 1 < len(words):
            function, start = words[i + 1], len(code)
        elif words[i] in ("hajimari", "kaizen") and words[i] in functions:
            function, start = words[i], len(code)
        # `invariant name(...)` between declarations belongs to the whole contract.
        shared = words[i] == "invariant" and words[i+1:i+2] != ["("]
        if not shared and (function not in functions or
                           words[i] not in {"ensures", "invariant", "prove", "requires"}):
            code.append(words[i])
            i += 1
            continue
        begin = i
        i += shared
        if words[i+1:i+2] != ["("]:
            raise ValueError(f"{function} has a malformed proof clause")
        depth = 1
        i += 2
        while depth and i < len(words):
            # `requires` with an error argument is an executable check, not a clause.
            if (words[begin] == "requires" and depth == 1 and words[i] == "," and
                    words[i+1:i+2] != [")"]):
                raise ValueError(f"{function} has an executable precondition")
            depth += (words[i] == "(") - (words[i] == ")")
            i += 1
        if depth:
            raise ValueError(f"{function} has an unterminated proof clause")
        if words[begin] == "prove" or shared:
            if words[i:i+1] != [";"]:
                raise ValueError(f"{function} has an unterminated assertion")
            i += 1
        clauses.append(("" if shared else function, len(code) - start, words[begin:i]))
    if {name for name, _, _ in clauses} - {""} != functions:
        raise ValueError("missing proof annotations in the executable projection")
    payload = json.dumps(clauses, separators=(",", ":")).encode()
    return code, hashlib.sha256(payload).hexdigest()


def reviewed_tokens(source: str) -> list[str]:
    words = permission_tokens(source)
    if len(words) < 3 or words[0] != "seiyaku" or words[1] not in REVIEWED:
        raise ValueError("unreviewed contract projection")
    functions, expected = REVIEWED[words[1]]
    code, actual = separate(words, set(functions.split()))
    if actual != expected:
        raise ValueError(f"{words[1]} proof text or placement changed")
    return code
