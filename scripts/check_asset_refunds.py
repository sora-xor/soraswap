"""Check exceptional refund paths and the TWAMM custody movements.

Check selected Ko token shapes and extract their guards and debits. The
separate asset-access gate checks the complete reachability/role inventory.
This does not establish storage consistency, successful execution or ABI
semantics. No chain, account configuration or deployment state is read.
"""
from __future__ import annotations

import re

from contract_projection import reviewed_tokens
from check_asset_access import declarations
from verify_contract_proofs import ROOT, permission_tokens as tokens

HOOK = ROOT / "contracts/dlmm_hooks/hook_manager.ko"
OPTIONS = ROOT / "contracts/options/factory.ko"
MODEL = ROOT / "formal/SoraSwap/AssetRefunds.lean"


def extract(hooks: str, options: str) -> str:
    values = {}

    def match(body, pattern, name):
        # A slot binds one token. All other tokens, including field names,
        # map keys, transfer endpoints and statement order, must match.
        expected = tokens(pattern)
        if len(body) != len(expected):
            raise ValueError(f"unexpected refund path in {name}")
        for actual, word in zip(body, expected, strict=True):
            if word.startswith("SLOT_"):
                field = word[5:]
                if field in ("active", "terminal"):
                    actual = {"1": ".live", "3": ".finished", "4": ".cancelled", "5": ".stale"}.get(actual)
                else:
                    actual = {">": ">", ">=": "≥", "==": "=", "!=": "≠", "<": "<",
                              "<=": "≤", "-": "-", "+": "+"}.get(actual)
                if actual is None or values.setdefault(field, actual) != actual:
                    raise ValueError(f"unreviewed {field} in {name}")
            elif actual != word:
                raise ValueError(f"expected {word!r} in {name}, got {actual!r}")

    def statement(body, fragment):
        part = tokens(fragment)
        hits = [i for i, t in enumerate(body) if t == part[0] and body[i:i+len(part)] == part]
        if len(hits) != 1:
            raise ValueError(f"missing or repeated refund control {fragment}")
        start = hits[0]
        before = body[:start]
        if (before and before[-1] not in (";", "}")) or before.count("{") != before.count("}") or "return" in before:
            raise ValueError(f"conditional or bypassed refund control {fragment}")
        return start

    def parse(source, contract, counts, helper, asset, error):
        words = reviewed_tokens(source)
        if words[:3] != ["seiyaku", contract, "{"]:
            raise ValueError(f"expected {contract}")
        table = declarations(words)
        for name, count in counts.items():
            if words.count(name) != count:
                raise ValueError(f"unreviewed use of {name}")
        bodies = {name: item[2] for name, item in table.items()}
        match(bodies["zero_quantity"], "let quantity zero = 0; return zero;", "zero_quantity")
        match(bodies[helper], """
            if amount > zero_quantity() {
                require(source != destination, ERROR);
                ledger::asset::transfer(source: source, destination: destination,
                                        asset_definition: ASSET, amount: amount,);
            }""".replace("ERROR", error).replace("ASSET", asset), helper)
        return table, bodies, words[3:-1]

    def unrelated(table, body, protected, permitted=()):
        # Index/slot operations do not participate in the principal calculation.
        # Reject extra contract calls or access to the refunded state there.
        if any(t in protected or t in ("ledger", "at") or (t in table and t not in permitted)
               for t in body):
            raise ValueError("unreviewed dependency of refund state")

    hook_fields = {"TwammOrderOwner": 7, "TwammOrderInputIsBase": 5, "TwammOrderRemainingIn": 11,
                   "TwammOrderTotalIn": 4, "TwammOrderSliceIn": 3, "TwammOrderMinTotalOut": 3,
                   "TwammOrderExecutedIn": 7, "TwammOrderExecutedOut": 9, "TwammOrderClaimedOut": 5,
                   "TwammOrderStatus": 7, "TwammOrderSkipStreak": 7, "TwammMaxConsecutiveSkips": 5,
                   "HookManagerCustodyAccount": 5, "HookManagerBaseAsset": 5, "HookManagerQuoteAsset": 5}
    ht, h, definitions = parse(hooks, "DlmmHookManager", hook_fields, "move_asset_if_needed", "asset",
                               "DlmmHookManagerError::CustodySelfTransfer")
    if ht["remove_stale_twamm"][:2] != ("kotoage", "anyone"):
        raise ValueError("unexpected TWAMM refund authority")
    statement(h["hajimari"], """HookManagerCustodyAccount = custody_account;
        HookManagerRouterContract = router_contract;
        HookManagerBaseAsset = base_asset; HookManagerQuoteAsset = quote_asset;""")
    statement(definitions, """const int DEFAULT_TWAMM_MAX_CONSECUTIVE_SKIPS = 32;
        const int MAX_TWAMM_MAX_CONSECUTIVE_SKIPS = 1000000;""")
    statement(h["hajimari"], "TwammMaxConsecutiveSkips = DEFAULT_TWAMM_MAX_CONSECUTIVE_SKIPS;")
    statement(h["configure_twamm_limits"], """
        require(max_consecutive_skips > 0 && max_consecutive_skips <= MAX_TWAMM_MAX_CONSECUTIVE_SKIPS,
                DlmmHookManagerError::InvalidLimit,);
        TwammMinSliceBase = min_slice_base; TwammMinSliceQuote = min_slice_quote;
        TwammMaxWaitSlots = max_wait_slots; TwammMaxConsecutiveSkips = max_consecutive_skips;""")
    fresh = statement(h["schedule_twamm"],
                      "require(!TwammOrderOwner.contains(order_id), DlmmHookManagerError::OrderExists);")
    funded = statement(h["schedule_twamm"], """move_asset_if_needed(source: context::authority(),
        destination: HookManagerCustodyAccount, asset: input_asset(input_is_base: input_is_base),
        amount: total_in,);
        TwammOrderOwner[order_id] = context::authority();
        TwammOrderInputIsBase[order_id] = input_is_base;""")
    if fresh >= funded:
        raise ValueError("order registration before freshness check")
    statement(h["schedule_twamm"], "TwammOrderRemainingIn[order_id] = total_in;")
    statement(h["schedule_twamm"], "TwammOrderStatus[order_id] = 1; TwammOrderSkipStreak[order_id] = 0;")
    match(h["input_asset"], """if input_is_base == 1 { return HookManagerBaseAsset; }
        require(input_is_base == 0, DlmmHookManagerError::InvalidDirection);
        return HookManagerQuoteAsset;""", "input_asset")
    match(h["assert_order_exists"],
          "require(TwammOrderOwner.contains(order_id), DlmmHookManagerError::OrderMissing);", "order lookup")
    match(h["remove_stale_twamm"], """assert_order_exists(order_id: order_id);
        require(TwammOrderSkipStreak.get(order_id).unwrap_or(0) SLOT_stale TwammMaxConsecutiveSkips,
                DlmmHookManagerError::OrderNotStale,);
        return close_twamm_order(order_id: order_id, status: SLOT_terminal);""", "remove_stale_twamm")
    match(h["close_twamm_order"], """require(TwammOrderStatus.get(order_id).unwrap_or(0) == SLOT_active,
            DlmmHookManagerError::OrderNotActive,);
        let refund = TwammOrderRemainingIn.get(order_id).unwrap_or(zero_quantity());
        TwammOrderRemainingIn[order_id] = zero_quantity();
        TwammOrderStatus[order_id] = status;
        release_slot(order_id: order_id);
        move_asset_if_needed(source: HookManagerCustodyAccount,
            destination: TwammOrderOwner.get(order_id).expect(DlmmHookManagerError::OrderMissing),
            asset: input_asset(input_is_base: TwammOrderInputIsBase.get(order_id).unwrap_or(0)),
            amount: refund,);
        return refund;""", "close_twamm_order")
    unrelated(ht, h["release_slot"], hook_fields)

    # The liabilities in TwammCustody are remaining input and executed
    # output less paid claims. Pin both directions, both owner exits, and
    # the updates performed only after an admitted full-input route.
    match(h["output_asset"], """if input_is_base == 1 { return HookManagerQuoteAsset; }
        require(input_is_base == 0, DlmmHookManagerError::InvalidDirection);
        return HookManagerBaseAsset;""", "output_asset")
    match(h["assert_order_owner"], """assert_order_exists(order_id);
        require(TwammOrderOwner.get(order_id).unwrap_or(HookManagerOwner) == context::authority(),
                DlmmHookManagerError::OrderOwnerMismatch,);""", "assert_order_owner")
    match(h["cancel_twamm"], """assert_order_owner(order_id: order_id);
        return close_twamm_order(order_id: order_id, status: 4);""", "cancel_twamm")
    match(h["claim_twamm"], """assert_order_owner(order_id: order_id);
        let status = TwammOrderStatus.get(order_id).unwrap_or(0);
        require(status >= 3 && status <= 5, DlmmHookManagerError::OrderNotClaimable);
        let executed = TwammOrderExecutedOut.get(order_id).unwrap_or(zero_quantity());
        let claimed = TwammOrderClaimedOut.get(order_id).unwrap_or(zero_quantity());
        require(executed > claimed, DlmmHookManagerError::NothingClaimable);
        let amount = executed - claimed;
        TwammOrderClaimedOut[order_id] = executed;
        move_asset_if_needed(source: HookManagerCustodyAccount, destination: context::authority(),
            asset: output_asset(input_is_base: TwammOrderInputIsBase.get(order_id).unwrap_or(0)),
            amount: amount,);
        return amount;""", "claim_twamm")
    statement(h["schedule_twamm"], """TwammOrderTotalIn[order_id] = total_in;
        TwammOrderSliceIn[order_id] = slice_in; TwammOrderMinTotalOut[order_id] = min_total_out;
        TwammOrderRemainingIn[order_id] = total_in;
        TwammOrderExecutedIn[order_id] = zero_quantity();
        TwammOrderExecutedOut[order_id] = zero_quantity();
        TwammOrderClaimedOut[order_id] = zero_quantity();""")
    match(h["min_quantity"], "if left <= right { return left; } return right;", "minimum")
    match(h["max_quantity"], "if left >= right { return left; } return right;", "maximum")
    match(h["twamm_slice_amount"], """return min_quantity(
        left: TwammOrderRemainingIn.get(order_id).unwrap_or(zero_quantity()),
        right: TwammOrderSliceIn.get(order_id).unwrap_or(zero_quantity()),);""", "slice")
    match(h["twamm_min_slice_out"], """
        let total_in = TwammOrderTotalIn.get(order_id).unwrap_or(zero_quantity());
        let min_total_out = TwammOrderMinTotalOut.get(order_id).unwrap_or(zero_quantity());
        require(total_in > zero_quantity(), DlmmHookManagerError::InvalidAmount);
        let proportional = min_total_out.mul_div_round(
            multiplier: decimal::from_quantity(value: amount_in),
            divisor: decimal::from_quantity(value: total_in), scale: 28, mode: Rounding::floor,);
        if amount_in >= remaining {
            let executed = TwammOrderExecutedOut.get(order_id).unwrap_or(zero_quantity());
            let residual = (min_total_out > executed) ? min_total_out - executed : zero_quantity();
            return max_quantity(left: proportional, right: residual);
        }
        return proportional;""", "slice output minimum")
    match(h["record_twamm_fill"], """
        let remaining = TwammOrderRemainingIn.get(order_id).unwrap_or(zero_quantity()) - amount_in;
        TwammOrderRemainingIn[order_id] = remaining;
        TwammOrderExecutedIn[order_id] = TwammOrderExecutedIn.get(order_id).unwrap_or(zero_quantity()) + amount_in;
        TwammOrderExecutedOut[order_id] = TwammOrderExecutedOut.get(order_id).unwrap_or(zero_quantity()) + amount_out;
        TwammOrderNextSlot[order_id] = current_slot + TwammOrderIntervalSlots.get(order_id).unwrap_or(1);
        TwammOrderSkipStreak[order_id] = 0; TwammOrderSuspect[order_id] = 0;
        if remaining == zero_quantity() {
            TwammOrderStatus[order_id] = 3;
            release_slot(order_id: order_id);
        }""", "record_twamm_fill")
    match(h["settle_twamm_slice"], """
        let min_out = twamm_min_slice_out(order_id: order_id, amount_in: amount_in,
            remaining: TwammOrderRemainingIn.get(order_id).unwrap_or(zero_quantity()),);
        let quoted = DlmmRouter::at(address: HookManagerRouterContract).quote_direct(
            amount_in: amount_in, input_is_base: input_is_base, min_out: zero_quantity(),);
        if quoted < min_out {
            TwammOrderSuspect[order_id] = 0;
            record_twamm_skip(order_id: order_id);
            return 0;
        }
        var amount_out = zero_quantity();
        if input_is_base == 1 {
            amount_out = DlmmRouter::at(address: HookManagerRouterContract).route_exact_in_base(
                amount_in: amount_in, min_out: min_out,);
        } else {
            amount_out = DlmmRouter::at(address: HookManagerRouterContract).route_exact_in_quote(
                amount_in: amount_in, min_out: min_out,);
        }
        require(amount_out >= min_out, DlmmHookManagerError::InsufficientOutput);
        record_twamm_fill(order_id: order_id, amount_in: amount_in,
                          amount_out: amount_out, current_slot: current_slot,);
        return 1;""", "settle_twamm_slice")

    writer_fields = {"OptFactoryOwner": 8, "OptFactoryAccount": 10, "OptFactorySettlementAsset": 7,
                     "OptFactorySeriesWriter": 9, "OptFactorySeriesFreeCollateral": 4,
                     "OptFactoryWriterFreeCollateral": 10, "OptFactorySeriesOpenNotional": 10}
    ot, o, _ = parse(options, "OptionsFactory", writer_fields, "move_settlement_asset",
                     "OptFactorySettlementAsset", "OptionsFactoryError::InvalidAuthoritySeparation")
    if ot["sync_series"][:2] != ("kotoage", "admin"):
        raise ValueError("unexpected sync_series authority")
    statement(o["hajimari"], """OptFactoryOwner = context::authority(); OptFactoryGuardian = guardian;
        OptFactoryAccount = factory_account; OptFactorySettlementAsset = settlement_asset;""")
    statement(o["fund_series_collateral"], """let writer =
        OptFactorySeriesWriter.get(series_id).unwrap_or(context::authority());
        require(writer == context::authority(), OptionsFactoryError::WriterMismatch);
        OptFactorySeriesWriter[series_id] = writer;
        move_settlement_asset(source: writer, destination: OptFactoryAccount, amount: amount);
        credit_writer(series_id: series_id, amount: amount);""")
    match(o["assert_owner"], "require(OptFactoryOwner SLOT_owner context::authority(), OptionsFactoryError::OwnerMismatch);",
          "assert_owner")
    match(o["series_free_collateral"],
          "return OptFactorySeriesFreeCollateral.get(series_id).unwrap_or(zero_quantity());", "free balance")
    match(o["debit_writer"], """let free = series_free_collateral(series_id: series_id);
        require(free >= amount, OptionsFactoryError::InsufficientCollateral);
        require(OptFactoryWriterFreeCollateral SLOT_available amount, OptionsFactoryError::ReserveInvariant);
        OptFactorySeriesFreeCollateral[series_id] = free SLOT_debit amount;
        OptFactoryWriterFreeCollateral = OptFactoryWriterFreeCollateral SLOT_total amount;""", "debit_writer")
    match(o["pay_from_custody"], """OptFactoryLastPaidSlot = context::block_height();
        move_settlement_asset(source: OptFactoryAccount, destination: destination, amount: amount,);""",
          "pay_from_custody")
    match(o["refund_writer"], """let free = series_free_collateral(series_id: series_id);
        if free SLOT_positive zero_quantity() {
            debit_writer(series_id: series_id, amount: free);
            pay_from_custody(destination: OptFactorySeriesWriter.get(series_id).expect(OptionsFactoryError::IndexCorrupt),
                amount: free,);
        }
        OptFactorySeriesWriter.remove(series_id);""", "refund_writer")
    # Only an existing series can enter the refund branch. Check the entire
    # branch, and exclude additional calls or changes to its inputs/outputs.
    sync = o["sync_series"]
    start = statement(sync, "if !OptFactorySeriesKind.contains(series_id) {")
    end = statement(sync, "if OptFactorySeriesStatus.get(series_id).unwrap_or(0) == 0 {")
    if statement(sync, "assert_owner();") != 0:
        raise ValueError("sync_series must assert owner first")
    match(sync[start:end], """if !OptFactorySeriesKind.contains(series_id) {
        OptFactorySeriesOpenNotional[series_id] = zero_quantity();
        OptFactorySeriesBumpActivateBps[series_id] = 8_000;
        OptFactorySeriesBumpDeactivateBps[series_id] = 6_000;
        OptFactorySeriesPauseThresholdBps[series_id] = 9_500;
        OptFactorySeriesBumpPercentBps[series_id] = 1_500;
        OptFactorySeriesOracleSlot[series_id] = -1;
    } else {
        require(OptFactorySeriesOpenNotional.get(series_id).unwrap_or(zero_quantity()) SLOT_idle zero_quantity(),
                OptionsFactoryError::SeriesCapacity,);
        refund_writer(series_id: series_id);
    }""", "sync_series")
    protected = set(writer_fields) | {"OptFactoryReservedCollateral"}
    unrelated(ot, sync[:start], protected | {"OptFactorySeriesKind", "series_id"}, ("assert_owner", "zero_quantity"))
    unrelated(ot, sync[end:], protected, ("add_live_series", "update_utilisation", "zero_decimal"))
    for name in ("add_live_series", "update_utilisation", "zero_decimal"):
        unrelated(ot, o[name], protected)

    return """namespace Projection

def stale (registered : Bool) (vault owner : Fin n) (base quoteAsset direction limit : Nat)
    (s : Twamm.State) : Option (Payment n) :=
  if registered ∧ s.skips {stale} limit ∧ s.status = {active} ∧ (direction = 1 ∨ direction = 0) ∧
      s.remaining > 0 ∧ vault ≠ owner then
    some ⟨vault, owner, if direction = 1 then base else quoteAsset, s.remaining⟩
  else none

def closed (s : Twamm.State) : Twamm.State :=
  {{ s with remaining := 0, status := {terminal}, refunded := s.refunded + s.remaining }}

def sync (admin known : Bool) (caller factoryOwner vault : Fin n) (asset : Nat)
    (s : Round n) : Option (Payment n) :=
  if admin ∧ factoryOwner {owner} caller ∧ known ∧ s.openNotional {idle} 0 ∧ s.pool.selected {positive} 0 ∧
      s.pool.earmarked {available} s.pool.selected ∧ s.writer ≠ some vault then
    s.writer.map fun w => ⟨vault, w, asset, s.pool.selected⟩
  else none

def refunded (s : Round n) : Round n :=
  {{ s with writer := none, pool := {{ s.pool with
      cash := s.pool.cash - s.pool.selected
      selected := s.pool.selected {debit} s.pool.selected
      earmarked := s.pool.earmarked {total} s.pool.selected }} }}

end Projection""".format(**values)


def check(hooks: str, options: str, model: str):
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if lean.count("namespace Projection") != 1 or extract(hooks, options) not in lean:
        raise ValueError("review the two exceptional transfer projections in AssetRefunds.lean")


if __name__ == "__main__":
    check(HOOK.read_text(), OPTIONS.read_text(), MODEL.read_text())
    print("TWAMM stale-order and existing-series writer refunds match the Lean projection")
