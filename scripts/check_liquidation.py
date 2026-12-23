"""Extract the two perps liquidation paths for one selected candidate.

Check both scan routes. Assume successful oracle, market and candidate
lookups. Funding helpers, collateral settlement and the final idle-market
release are checked by check_perps_funding.
"""
from __future__ import annotations

import re
from string import Template

import check_perps_funding as funding
from check_asset_access import declarations
from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = funding.CONTRACT
MODEL = ROOT / "formal/SoraSwap/Liquidation.lean"


def project(source: str) -> str:
    words = reviewed_tokens(source)
    table = declarations(words)
    operators = {"==": "=", "!=": "≠", ">": ">", ">=": "≥", "<": "<", "<=": "≤",
                 "-": "-", "+": "+", "min_int": "min", "max_int": "max"}
    slots = {}

    # Expand repeated reads in the template, including key choice and default.
    def read(match):
        key = match[1].lower() + "_id"
        return f"Perps{match[1]}{match[2]}.get(key: {key}).unwrap_or(default: 0)"

    def body(name, args, pattern, public=False):
        role = ("kotoage", "assetOps") if public else ("private", "initializer")
        if table.get(name, ())[:2] != role:
            raise ValueError(f"unexpected access for {name}")
        header = tokens(f"fn {name}(" + ", ".join("int " + a for a in args.split()) + ")")
        start = next(i for i, token in enumerate(words) if token == "fn" and words[i + 1] == name)
        expected = tokens(re.sub(r"@(Position|Market)(\w+)", read, pattern))
        actual = table[name][2]
        if words[start:start+len(header)] != header or len(actual) != len(expected):
            raise ValueError(f"review changed liquidation function {name}")
        for key, token in zip(expected, actual, strict=True):
            if key.startswith("SLOT_"):
                value = operators.get(token)
                if re.fullmatch(r"[0-9](?:_?[0-9]){0,8}", token):
                    value = str(int(token))
                if value is None or slots.setdefault(key[5:], value) != value:
                    raise ValueError(f"inconsistent {key} in {name}")
            elif key != token:
                raise ValueError(f"unexpected {token} in {name}, expected {key}")

    body("abs_int", "value", "if value < 0 { return 0 - value; } return value;")
    body("position_notional", "size mark_price_bps", """
        require(mark_price_bps > 0, PerpsEngineError::InvalidMarkPrice);
        return (abs_int(size) * mark_price_bps + SLOT_scale - 1) / SLOT_scale;""")
    body("required_maintenance_margin", "size mark_price_bps maintenance_margin_bps,", """
        let notional = position_notional(size: size, mark_price_bps: mark_price_bps);
        return (notional * maintenance_margin_bps + SLOT_scale - 1) / SLOT_scale;""")
    prices = """PerpsPositionMarkPrice[position_id] = mark_price_bps;
        PerpsPositionIndexPrice[position_id] = index_price_bps;"""
    decrement = "PerpsMarketQueuedLiquidations[market_id] = max_int(a: @MarketQueuedLiquidations - 1, b: 0,);"
    ids = "position_id: position_id, market_id: market_id,"
    quotes = "mark_price_bps: mark_price_bps, index_price_bps: index_price_bps,"
    args = "position_id market_id mark_price_bps index_price_bps"
    body("queue_position", "position_id market_id current_slot mark_price_bps index_price_bps,", """
        PerpsPositionStatus[position_id] = SLOT_queued; PerpsPositionQueuedSlot[position_id] = current_slot;
        """ + prices + "PerpsMarketQueuedLiquidations[market_id] = @MarketQueuedLiquidations + 1;")
    body("recover_position", args, """
        PerpsPositionStatus[position_id] = SLOT_active; PerpsPositionQueuedSlot[position_id] = 0;
        """ + prices + decrement)
    for native in (False, True):
        suffix = "_native" if native else ""
        # No other call site may switch keeper policy or bypass the delay.
        for fn in ("liquidate_position", "process_liquidation_candidate"):
            if words.count(fn + suffix) != 2:
                raise ValueError(f"review caller of {fn}{suffix}")
        reward = "" if native else """
            let reward_request = (margin * PerpsMarketLiquidationFeeBps.get(key: market_id).unwrap_or(default: 0,)) / SLOT_scale;
            let payout_budget = position_payout_budget(margin: margin);
            let settled_keeper_reward = settle_collateral(recipient: context::authority(),
                amount: SLOT_budget(a: SLOT_margin(a: reward_request, b: margin), b: payout_budget),);"""
        debit = "" if native else "- settled_keeper_reward"
        budget = "position_payout_budget(margin: margin)" if native else "payout_budget - settled_keeper_reward"
        body("liquidate_position" + suffix, args + ("," if native else ""), f"""
            settle_position_funding(position_id: position_id);
            let margin = @PositionMargin;
            let equity = position_equity(position_id: position_id, mark_price_bps: mark_price_bps);
            {reward}
            let owner_residual_request = max_int(a: equity {debit}, b: 0);
            let settled_owner_residual = settle_collateral(
                recipient: PerpsPositionOwner.get(key: position_id).unwrap_or(default: PerpsOwner),
                amount: SLOT_residual(a: owner_residual_request, b: {budget}),);
            release_margin_reserve(amount: margin);
            credit_unsettled_funding({ids} kept_margin: margin {debit} SLOT_kept settled_owner_residual,);
            keep_unpaid_funding_owed({ids} unpaid_payout: owner_residual_request SLOT_unpaid settled_owner_residual,);
            PerpsPositionRealizedPnl[position_id] = @PositionRealizedPnl
                {'' if native else '+ settled_keeper_reward'} + settled_owner_residual - margin;
            PerpsMarketOpenInterest[market_id] = max_int(a: @MarketOpenInterest - abs_int(@PositionSize), b: 0,);
            release_idle_funding_balance(market_id: market_id);
            {decrement}
            PerpsPositionSize[position_id] = 0; PerpsPositionMargin[position_id] = 0; {prices}
            PerpsPositionStatus[position_id] = SLOT_closed; PerpsPositionQueuedSlot[position_id] = 0;
            PerpsPositionLastKeeperReward[position_id] = {'0' if native else 'settled_keeper_reward'};
            PerpsPositionLastOwnerResidual[position_id] = settled_owner_residual;
            remove_active_position(market_id: market_id, position_id: position_id);""")
        body("process_liquidation_candidate" + suffix, args + " current_slot,", f"""
            let status = @PositionStatus;
            if status != SLOT_active && status != SLOT_queued {{ return 0; }}
            {prices}
            let maintenance = required_maintenance_margin(size: @PositionSize, mark_price_bps: mark_price_bps,
                maintenance_margin_bps: @MarketMaintenanceMarginBps,);
            let equity = position_equity(position_id: position_id, mark_price_bps: mark_price_bps);
            if status == SLOT_active {{
                if equity SLOT_queue maintenance {{
                    queue_position({ids} current_slot: current_slot, {quotes}); return SLOT_queueCode;
                }}
                return 0;
            }}
            if equity SLOT_recover maintenance {{ recover_position({ids} {quotes}); return SLOT_recoverCode; }}
            if current_slot SLOT_delay @PositionQueuedSlot {{
                liquidate_position{suffix}({ids} {quotes}); return SLOT_closeCode;
            }}
            return 0;""")

        count = "processed" if native else "scanned"
        loop = f"""
            var queued = 0; var recovered = 0; var liquidated = 0;
            let candidates = begin_liquidation_scan(market_id: market_id,
                limit: {'PerpsLifecycleMaxItems' if native else 'max_positions'});
            for position_id in candidates {{
                let action = process_liquidation_candidate{suffix}({ids} {quotes} current_slot: current_slot,);
                {count} = {count} + 1;
                if action == SLOT_queueCode {{ queued = queued + 1; }}
                if action == SLOT_recoverCode {{ recovered = recovered + 1; }}
                if action == SLOT_closeCode {{ liquidated = liquidated + 1; }}
            }}
            PerpsMarketLastPassScanned[market_id] = {count}; PerpsMarketLastPassQueued[market_id] = queued;
            PerpsMarketLastPassRecovered[market_id] = recovered; PerpsMarketLastPassLiquidated[market_id] = liquidated;"""
        if not native:
            body("assert_initialized", "", "require(PerpsInitialized == 1, PerpsEngineError::EngineNotInitialized);")
            body("assert_automation_runner", "", """
                assert_initialized(); if PerpsOwner == context::authority() { return; }
                require(PerpsAutomationExecutor == context::authority(), PerpsEngineError::AutomationExecutorMismatch,);""")
            body("run_liquidation_pass", "market_id max_positions", """
                assert_initialized(); assert_automation_runner();
                require(max_positions > 0, PerpsEngineError::InvalidScanSize);
                require(max_positions <= 4, PerpsEngineError::ScanSizeExceedsCap);
                let oracle = assert_fresh_market_oracle(market_id: market_id);
                let mark_price_bps = oracle.0; let index_price_bps = oracle.1; let current_slot = oracle.3;
                activate_due_market_terms(market_id: market_id);
                accrue_market_funding(market_id: market_id, mark_price_bps: mark_price_bps,
            index_price_bps: index_price_bps,); var scanned = 0;
                """ + loop + "return liquidated;", public=True)
        else:
            body("native_lifecycle_tick", "", """
                if PerpsInitialized == 0 { return; }
                if PerpsLifecycleEnabled == 0 || PerpsAutomationSafeMode != 0 { return; }
                let current_slot = context::block_height();
                if PerpsLifecycleNextSlot > 0 && current_slot < PerpsLifecycleNextSlot { return; }
                var market_id = PerpsLifecycleMarketCursor;
                if market_id <= 0 || market_id >= PerpsNextMarketId { market_id = 1; }
                var processed = 0; activate_due_market_terms(market_id: market_id);
                if market_id < PerpsNextMarketId {
                    let mark_price_bps = @MarketLastMarkPrice; let index_price_bps = @MarketLastIndexPrice;
                    let oracle_slot = @MarketLastOracleSlot;
                    if mark_price_bps > 0 && index_price_bps > 0 && oracle_slot > 0 && current_slot >= oracle_slot
                        && current_slot - oracle_slot <= @MarketOracleStaleSlots {
                        PerpsMarketLastNativeFundingDelta[market_id] = market_funding_rate_bps(
                            market_id: market_id, mark_price_bps: mark_price_bps,
                            index_price_bps: index_price_bps,);
                        accrue_market_funding(market_id: market_id, mark_price_bps: mark_price_bps,
            index_price_bps: index_price_bps,);
                        """ + loop + """
                        PerpsMarketLastNativePassSlot[market_id] = current_slot;
                    }
                }
                market_id = market_id + 1; if market_id >= PerpsNextMarketId { market_id = 1; }
                PerpsLifecycleMarketCursor = market_id; PerpsLifecycleLastSlot = current_slot;
                PerpsLifecycleLastProcessed = processed;
                PerpsLifecycleNextSlot = current_slot + PerpsLifecycleCadenceSlots;""", public=True)
    funding.check(source, funding.MODEL.read_text())
    return PROJECTION.substitute(slots)


PROJECTION = Template("""namespace Projection

def maintenance (size : Int) (mark bps : Nat) :=
  let notional := (size.natAbs * mark + $scale - 1) / $scale
  (notional * bps + $scale - 1) / $scale

def scan (status queued now : Nat) (net : Int) (required : Nat) : Nat × Nat × Nat :=
  if status ≠ $active ∧ status ≠ $queued then (0, status, queued)
  else if status = $active then
    if net $queue (required : Int) then ($queueCode, $queued, now) else (0, status, queued)
  else if net $recover (required : Int) then ($recoverCode, $active, 0)
  else if now $delay queued then ($closeCode, $closed, 0)
  else (0, status, queued)

def splitPayout (x : Accrual) (profit : Int) (native : Bool) (fee : Nat) : Result :=
  let budget := x.margin + surplus x.pool
  let request := x.margin * fee / $scale
  let keeper := if native then 0 else min ($budget ($margin request x.margin) budget) x.pool.cash
  let desired := equity x profit - keeper
  let residual := min ($residual desired (budget - keeper)) (x.pool.cash - keeper)
  let kept := min (-x.pending).toNat (x.margin - keeper $kept residual)
  ⟨⟨x.pool.cash - keeper - residual, x.pool.reserved - x.margin,
    x.pool.earmarked + kept, x.pool.selected + kept⟩, keeper, residual,
    min x.pending.toNat (desired $unpaid residual)⟩

def process (s : Pool) (p : Position) (mark : Nat) (index : Int)
    (bps status queued now : Nat) (native : Bool) (fee : Nat) : Option Result :=
  let net := (p.margin : Int) + pnl p mark + pending p index
  if (scan status queued now net (maintenance p.size mark bps)).1 = $closeCode then
    some (splitPayout (settle s p.margin (pending p index)) (pnl p mark) native fee)
  else none

def payments {n : Nat} (asset : Ledger.Asset) (vault keeper owner : Fin n) (t : Result) :=
  send asset vault keeper t.keeper ++ send asset vault owner t.residual

end Projection""")


def check(source: str, model: str):
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    lean = re.sub(r"\n\n+", "\n\n", lean)
    if lean.count("namespace Projection") != 1 or "\n" + project(source) + "\n" not in lean:
        raise ValueError("review perps liquidation against Liquidation.lean")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Perps scan, maintenance and both liquidation routes match the Lean projection")
