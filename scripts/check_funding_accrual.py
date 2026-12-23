#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the perps funding index to FundingAccrual.Projection.

Check the arithmetic, every writer of the index, its remainder and its slot,
and that each call that settles funding against a fresh price advances the
index first. Assume a correct block height and unbounded integers: the VM's
signed 512-bit domain exceeds every product of admitted operands.
"""
from __future__ import annotations

import re

from check_asset_access import declarations
from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = ROOT / "contracts/perps/perps_engine.ko"
MODEL = ROOT / "formal/SoraSwap/FundingAccrual.lean"

BODIES = {
    "market_funding_rate_bps": """
        let funding_bps = PerpsMarketFundingBps.get(key: market_id).unwrap_or(default: 0);
        return (funding_bps * (mark_price_bps - index_price_bps)) / 10_000;""",
    "funded_slots": """
        let running = PerpsLifecycleEnabled * (1 - PerpsAutomationSafeMode);
        let funded = running * @PerpsMarketActive;
        return funded * min_int(a: context::block_height() - @PerpsMarketFundingSlot,
            b: interval_slots,);""",
    "accrue_market_funding": """
        let interval_slots = max_int(a: @PerpsMarketFundingIntervalSlots, b: 1,);
        let accrued = @PerpsMarketFundingRemainder
            + market_funding_rate_bps(market_id: market_id, mark_price_bps: mark_price_bps,
                index_price_bps: index_price_bps,)
                * funded_slots(market_id: market_id, interval_slots: interval_slots);
        let advance_bps = accrued / interval_slots;
        PerpsMarketFundingRemainder[market_id] = accrued - advance_bps * interval_slots;
        PerpsMarketFundingIndex[market_id] = @PerpsMarketFundingIndex + advance_bps;
        PerpsMarketFundingSlot[market_id] = context::block_height();""",
}

# The remainder counts units of the interval, so a new interval drops it.
RESET = "PerpsMarketFundingRemainder[market_id] = 0;"
INTERVALS = {
    "activate_due_market_terms": """PerpsMarketFundingIntervalSlots[market_id] =
        @PerpsMarketPendingFundingIntervalSlots;""" + RESET,
    "update_market": "PerpsMarketFundingIntervalSlots[market_id] = funding_interval_slots;" + RESET,
}

# Every writer of a flag stores 0 or 1, the domain of the products above.
FLAGS = {
    "PerpsLifecycleEnabled =": {
        "hajimari": "PerpsLifecycleEnabled = 0;", "configure_trigger_lifecycle":
            "require(enabled == 0 || enabled == 1, PerpsEngineError::InvalidEnabled);"},
    "PerpsAutomationSafeMode =": {
        name: "require(safe_mode == 0 || safe_mode == 1, PerpsEngineError::InvalidSafeMode);"
        for name in ("sync_automation", "heartbeat")} | {"hajimari": "PerpsAutomationSafeMode = 0;"},
    "PerpsMarketActive[market_id] =": {
        "register_market": "PerpsMarketActive[market_id] = 1;",
        "update_market": "assert_market_risk_params("},
}

REGISTER = """
    PerpsMarketFundingIndex[market_id] = 0;
    PerpsMarketFundingSlot[market_id] = context::block_height();
    PerpsMarketFundingRemainder[market_id] = 0;"""

ADVANCE = """accrue_market_funding(market_id: market_id, mark_price_bps: mark_price_bps,
    index_price_bps: index_price_bps,);"""

# Each path uses the advanced index only from this statement on.
CALLERS = {
    "open_position": "PerpsPositionFundingIndex[position_id]",
    "modify_position": "settle_position_funding(",
    "remove_margin": "settle_position_funding(",
    "close_position": "settle_position_funding(",
    "run_liquidation_pass": "begin_liquidation_scan(",
    "native_lifecycle_tick": "begin_liquidation_scan(",
}

PROJECTION = """namespace Projection

structure Index where
  whole : Int
  rest : Int

def period (interval : Int) : Int := max interval 1


def funded (enabled safe active passed interval : Int) : Int :=
  enabled * (1 - safe) * active * min passed (period interval)

def advance (x : Index) (rate slots interval : Int) : Index :=
  let accrued := x.rest + rate * slots
  let bps := accrued.tdiv (period interval)
  ⟨x.whole + bps, accrued - bps * period interval⟩

def change (x : Index) : Index := ⟨x.whole, 0⟩

end Projection"""


def expand(text: str) -> list[str]:
    return tokens(re.sub(r"@(\w+)", r"\1.get(key: market_id).unwrap_or(default: 0)", text))


def find(body: list[str], fragment: list[str]) -> list[int]:
    return [i for i in range(len(body)) if body[i:i+len(fragment)] == fragment]


def check(source: str, model: str) -> None:
    words = reviewed_tokens(source)
    table = declarations(words)
    for name, text in BODIES.items():
        kind, _, body = table.get(name, (None, None, []))
        # koto proves the clauses and assertions. contract_projection pins their text.
        if kind != "private" or body != expand(text):
            raise ValueError(f"review funding accrual in {name}")
    if len(find(table["register_market"][2], tokens(REGISTER))) != 1:
        raise ValueError("review the first funding interval of a market")
    active = tokens("require(active == 0 || active == 1, PerpsEngineError::InvalidMarketActiveFlag);")
    if len(find(table["assert_market_risk_params"][2], active)) != 1:
        raise ValueError("review the values of the active flag")
    for name, (_, _, body) in table.items():
        for state in ("PerpsMarketFundingIndex", "PerpsMarketFundingRemainder", "PerpsMarketFundingSlot"):
            writes = len(find(body, [state, "["]))
            writers = ("register_market", "accrue_market_funding") + (
                tuple(INTERVALS) if state == "PerpsMarketFundingRemainder" else ())
            if writes != int(name in writers):
                raise ValueError(f"unexpected write to {state} in {name}")
        intervals = len(find(body, ["PerpsMarketFundingIntervalSlots", "["]))
        if intervals != int(name in INTERVALS or name == "register_market") or (
                name in INTERVALS and len(find(body, expand(INTERVALS[name]))) != 1):
            raise ValueError(f"review a changed funding interval in {name}")
        for write, writers in FLAGS.items():
            sites = len(find(body, tokens(write)))
            if sites != int(name in writers) or (
                    sites and len(find(body, tokens(writers[name]))) != 1):
                raise ValueError(f"review the flag written in {name}")
        sites = find(body, ["accrue_market_funding"])
        if len(sites) != int(name in CALLERS):
            raise ValueError(f"unexpected funding advance in {name}")
        if name not in CALLERS:
            continue
        at, use = sites[0], find(body, tokens(CALLERS[name]))
        if body[at:at+len(tokens(ADVANCE))] != tokens(ADVANCE) or not use or min(use) < at:
            raise ValueError(f"{name} uses the funding index before it is advanced")
        # Only the tick skips an advance, in a branch that also skips the scan.
        depth = body[:at].count("{") - body[:at].count("}")
        if name != "native_lifecycle_tick" and (depth or "return" in body[:at]):
            raise ValueError(f"{name} can skip the funding advance")
        if name == "native_lifecycle_tick" and (
                body[:use[0]].count("{") - body[:use[0]].count("}") != depth):
            raise ValueError("the tick can scan without a funding advance")
    code = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if code.count("namespace Projection") != 1 or "\n" + PROJECTION + "\n" not in code:
        raise ValueError("review FundingAccrual.Projection")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Perps funding accrues by the slots passed before every size change, as in FundingAccrual")
