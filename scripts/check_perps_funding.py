"""Review boundary for integer funding, ordinary closes and receipt claims.

Translate selected arithmetic from the PerpsEngine token stream. The named
helper bodies below fix the remaining semantics used by the translation.
As in the Lean model, assume successful validation, a stable market snapshot,
consistent owner and market maps, and representable intermediates.
"""
from __future__ import annotations

from string import Template
import re

from check_asset_access import declarations
from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = ROOT / "contracts/perps/perps_engine.ko"
MODEL = ROOT / "formal/SoraSwap/PerpsFunding.lean"

def finish(size, margin, paid, unpaid, status, realized):
    """The last steps of a close and of both liquidations, after the payouts."""
    return f"""
        release_margin_reserve(amount: {margin});
        credit_unsettled_funding(position_id: position_id, market_id: market_id,
            kept_margin: margin SLOT_kept {paid},);
        keep_unpaid_funding_owed(position_id: position_id, market_id: market_id,
            unpaid_payout: {unpaid},);
        PerpsPositionRealizedPnl[position_id] =
            PerpsPositionRealizedPnl.get(key: position_id).unwrap_or(default: 0) + {realized};
        PerpsMarketOpenInterest[market_id] = max_int(
            a: PerpsMarketOpenInterest.get(key: market_id).unwrap_or(default: 0) - abs_int({size}), b: 0,);
        release_idle_funding_balance(market_id: market_id);
        PerpsPositionSize[position_id] = 0;
        PerpsPositionMargin[position_id] = 0;
        PerpsPositionMarkPrice[position_id] = mark_price_bps;
        PerpsPositionIndexPrice[position_id] = index_price_bps;
        PerpsPositionStatus[position_id] = {status};
        PerpsPositionQueuedSlot[position_id] = 0;
        remove_active_position(market_id: market_id, position_id: position_id);"""


def project(source: str) -> str:
    words = reviewed_tokens(source)
    if words[:3] != ["seiyaku", "PerpsEngine", "{"]:
        raise ValueError("unexpected perpetuals contract")
    table = declarations(words)
    values = {}
    operators = {"+": "+", "-": "-", ">=": "≥", "<=": "≤", "<": "<", ">": ">",
                 "==": "=", "!=": "≠", "min_int": "min", "max_int": "max"}

    def body(name, pattern):
        expected = tokens(pattern)
        actual = table.get(name, (None, None, []))[2]
        if len(actual) != len(expected):
            raise ValueError(f"review {name} shape")
        for tok, want in zip(actual, expected, strict=True):
            if want == "SLOT_scale" and re.fullmatch(r"[1-9](_?[0-9])*", tok):
                value = str(int(tok))
            elif want.startswith("SLOT_") and tok in operators:
                value = operators[tok]
            elif want != tok or want.startswith("SLOT_"):
                raise ValueError(f"review {name}, expected {want} and got {tok}")
            else:
                continue
            key = want[5:]
            if values.setdefault(key, value) != value:
                raise ValueError(f"review inconsistent {key} in {name}")

    for fn in ("close_position", "claim_funding_owed"):
        if table.get(fn, ())[:2] != ("kotoage", "assetOps"):
            raise ValueError(f"unexpected access for {fn}")

    body("min_int", "if a <= b { return a; } return b;")
    body("max_int", "if a >= b { return a; } return b;")
    body("trader_gain", """
        if scaled SLOT_gain 0 { return scaled / SLOT_scale; }
        return 0 - ((SLOT_scale - 1 - scaled) / SLOT_scale);""")
    body("pending_funding", """
        return pending_funding_for(position_id: position_id,
            market_id: PerpsPositionMarketId.get(key: position_id).unwrap_or(default: 0),
            size: PerpsPositionSize.get(key: position_id).unwrap_or(default: 0),);""")
    body("pending_funding_for", """
        let settled_index = PerpsPositionFundingIndex.get(key: position_id).unwrap_or(default: 0);
        let market_index = PerpsMarketFundingIndex.get(key: market_id).unwrap_or(default: 0);
        return trader_gain(scaled: size * (settled_index SLOT_index market_index))
            SLOT_owed PerpsPositionFundingOwed.get(key: position_id).unwrap_or(default: 0);""")
    body("unrealized_pnl", """
        require(entry_price_bps > 0, PerpsEngineError::InvalidEntryPrice);
        require(mark_price_bps > 0, PerpsEngineError::InvalidMarkPrice);
        return trader_gain(scaled: size * (mark_price_bps SLOT_price entry_price_bps));""")
    body("settle_position_funding", """
        let funding = pending_funding(position_id: position_id);
        let margin = PerpsPositionMargin.get(key: position_id).unwrap_or(default: 0);
        if margin + funding SLOT_insufficient 0 { return 0; }
        let market_id = PerpsPositionMarketId.get(key: position_id).unwrap_or(default: 0);
        var settled = funding;
        if funding SLOT_receipt 0 {
            settled = draw_funding_receipt(market_id: market_id, amount: funding);
            reserve_margin(amount: settled);
        }
        if funding < 0 {
            release_margin_reserve(amount: 0 - funding);
            credit_funding_balance(market_id: market_id, amount: 0 - funding);
        }
        set_funding_owed(position_id: position_id, market_id: market_id, amount: funding SLOT_remainder settled);
        PerpsPositionMargin[position_id] = margin SLOT_credit settled;
        PerpsPositionFundingAccrued[position_id] =
            PerpsPositionFundingAccrued.get(key: position_id).unwrap_or(default: 0) + settled;
        PerpsPositionFundingIndex[position_id] =
            PerpsMarketFundingIndex.get(key: market_id).unwrap_or(default: 0);
        return 1;""")
    body("position_equity", """
        return position_equity_for(position_id: position_id,
            market_id: PerpsPositionMarketId.get(key: position_id).unwrap_or(default: 0),
            size: PerpsPositionSize.get(key: position_id).unwrap_or(default: 0),
            entry_price_bps: PerpsPositionEntryPrice.get(key: position_id).unwrap_or(default: 0),
            mark_price_bps: mark_price_bps,);""")
    body("position_equity_for", """
        return PerpsPositionMargin.get(key: position_id).unwrap_or(default: 0)
            SLOT_pnl unrealized_pnl(size: size, entry_price_bps: entry_price_bps,
                mark_price_bps: mark_price_bps,)
            SLOT_pending pending_funding_for(position_id: position_id, market_id: market_id, size: size);""")
    body("settle_and_value", """
        settle_position_funding(position_id: position_id);
        return position_equity_for(position_id: position_id, market_id: market_id, size: size,
            entry_price_bps: entry_price_bps, mark_price_bps: mark_price_bps,);""")
    body("credit_unsettled_funding", """
        let unpaid = 0 - pending_funding(position_id: position_id);
        if unpaid > 0 && kept_margin > 0 {
            credit_funding_balance(market_id: market_id, amount: SLOT_retained(a: unpaid, b: kept_margin),);
        }""")
    body("keep_unpaid_funding_owed", """
        set_funding_owed(position_id: position_id, market_id: market_id,
            amount: SLOT_limit(a: max_int(a: pending_funding(position_id: position_id), b: 0),
                              b: max_int(a: unpaid_payout, b: 0),),);""")
    body("settle_collateral", """
        require(amount >= 0, PerpsEngineError::InvalidAmount);
        if amount > 0 {
            require(recipient != PerpsCustodyAccount, PerpsEngineError::InvalidAuthoritySeparation);
        }
        let settled = SLOT_cash(a: amount, b: PerpsCollateralPoolBalance);
        move_asset_if_needed(from: PerpsCustodyAccount, to: recipient,
                             asset: PerpsCollateralAsset, amount: settled,);
        PerpsCollateralPoolBalance = PerpsCollateralPoolBalance SLOT_out settled;
        return settled;""")
    body("release_idle_funding_balance", """
        if PerpsMarketOpenInterest.get(key: market_id).unwrap_or(default: 0) == 0 {
            let balance = PerpsMarketFundingBalance.get(key: market_id).unwrap_or(default: 0);
            let kept = SLOT_keep(a: balance, b: PerpsMarketFundingOwed.get(key: market_id).unwrap_or(default: 0),);
            PerpsFundingBalanceTotal = PerpsFundingBalanceTotal SLOT_release (balance - kept);
            PerpsMarketFundingBalance[market_id] = kept;
        }""")
    body("collateral_surplus", """
        require(
            PerpsCollateralPoolBalance >= PerpsReservedMargin,
            PerpsEngineError::CollateralPoolSettle,
        );
        return PerpsCollateralPoolBalance - PerpsReservedMargin;""")
    body("general_surplus", """
        let general = collateral_surplus() - PerpsFundingBalanceTotal;
        require(general >= 0, PerpsEngineError::CollateralPoolSettle);
        return general;""")
    body("position_payout_budget", """
        require(margin >= 0, PerpsEngineError::InvalidMargin);
        return margin + general_surplus();""")
    body("credit_funding_balance", """
        PerpsMarketFundingBalance[market_id] = PerpsMarketFundingBalance
                .get(key: market_id)
                .unwrap_or(default: 0)
            + amount;
        PerpsFundingBalanceTotal = PerpsFundingBalanceTotal + amount;""")
    body("draw_funding_receipt", """
        let balance = PerpsMarketFundingBalance.get(key: market_id).unwrap_or(default: 0);
        let from_balance = min_int(a: amount, b: balance);
        let from_surplus = min_int(a: amount - from_balance, b: general_surplus());
        PerpsMarketFundingBalance[market_id] = balance - from_balance;
        PerpsFundingBalanceTotal = PerpsFundingBalanceTotal - from_balance;
        return from_balance + from_surplus;""")
    body("set_funding_owed", """
        let previous = PerpsPositionFundingOwed.get(key: position_id).unwrap_or(default: 0);
        PerpsPositionFundingOwed[position_id] = amount;
        PerpsMarketFundingOwed[market_id] = PerpsMarketFundingOwed
                .get(key: market_id)
                .unwrap_or(default: 0)
            - previous
            + amount;
        PerpsFundingOwedTotal = PerpsFundingOwedTotal - previous + amount;""")
    body("reserve_margin", """
        require(amount >= 0, PerpsEngineError::InvalidMargin);
        let next_reserved = PerpsReservedMargin + amount;
        require(
            PerpsCollateralPoolBalance >= next_reserved,
            PerpsEngineError::CollateralPoolSettle,
        );
        PerpsReservedMargin = next_reserved;""")
    body("release_margin_reserve", """
        require(
            amount >= 0 && PerpsReservedMargin >= amount,
            PerpsEngineError::CollateralPoolSettle,
        );
        PerpsReservedMargin = PerpsReservedMargin - amount;
        require(
            PerpsCollateralPoolBalance >= PerpsReservedMargin,
            PerpsEngineError::CollateralPoolSettle,
        );""")
    body("checked_quantity", """
        require(value >= 0, PerpsEngineError::InvalidAmount);
        return match quantity::try_from_int(value: value) {
            Result::ok(amount) => amount,
            Result::err(_) => {
                require(false, PerpsEngineError::InvalidAmount);
                0
            },
        };""")
    body("move_asset_if_needed", """
        if amount > 0 {
            if from != to {
                ledger::asset::transfer(
                    source: from,
                    destination: to,
                    asset_definition: asset,
                    amount: checked_quantity(amount),
                );
            }
        }""")
    body("assert_position_manageable", """
        require(PerpsPositionOwner.contains(position_id), PerpsEngineError::PositionMissing);
        let status = PerpsPositionStatus.get(key: position_id).unwrap_or(default: 0);
        require(status == 1 || status == 3, PerpsEngineError::PositionNotManageable);""")
    body("assert_position_owner_manageable", """
        assert_position_manageable(position_id);
        require(
            PerpsPositionOwner.get(key: position_id).unwrap_or(default: PerpsOwner)
                == context::authority(),
            PerpsEngineError::PositionOwnerMismatch,
        );""")
    body("close_position", """
        assert_initialized();
        assert_position_owner_manageable(position_id);
        let market_id = PerpsPositionMarketId.get(key: position_id).unwrap_or(default: 0);
        let oracle = assert_fresh_market_oracle(market_id: market_id);
        let mark_price_bps = oracle.0;
        let index_price_bps = oracle.1;
        activate_due_market_terms(market_id: market_id);
        accrue_market_funding(market_id: market_id, mark_price_bps: mark_price_bps,
            index_price_bps: index_price_bps,);
        let size = PerpsPositionSize.get(key: position_id).unwrap_or(default: 0);
        let entry_price_bps = PerpsPositionEntryPrice.get(key: position_id).unwrap_or(default: 0);
        let equity = settle_and_value(position_id: position_id, market_id: market_id, size: size,
            entry_price_bps: entry_price_bps, mark_price_bps: mark_price_bps,);
        let status = PerpsPositionStatus.get(key: position_id).unwrap_or(default: 0);
        let payout = max_int(a: equity, b: 0);
        if status == 3 {
            let maintenance = required_maintenance_margin(
                size: size,
                mark_price_bps: mark_price_bps,
                maintenance_margin_bps: PerpsMarketMaintenanceMarginBps
                    .get(key: market_id)
                    .unwrap_or(default: 0),
            );
            require(equity >= maintenance, PerpsEngineError::PositionQueued);
            PerpsMarketQueuedLiquidations[market_id] = max_int(
                a: PerpsMarketQueuedLiquidations.get(key: market_id).unwrap_or(default: 0) - 1,
                b: 0,
            );
            PerpsPositionQueuedSlot[position_id] = 0;
        }
        let margin = PerpsPositionMargin.get(key: position_id).unwrap_or(default: 0);
        let settled_payout = settle_collateral(
            recipient: context::authority(),
            amount: SLOT_budget(a: payout, b: position_payout_budget(margin: margin)),
        );
        """ + finish("size", "margin", "settled_payout", "payout SLOT_unpaid settled_payout", "2",
                     "(settled_payout - margin)") + "return settled_payout;")
    body("claim_funding_owed", """
        assert_initialized();
        require(PerpsPositionOwner.contains(position_id), PerpsEngineError::PositionMissing);
        let status = PerpsPositionStatus.get(key: position_id).unwrap_or(default: 0);
        require(status == 2 || status == 4, PerpsEngineError::PositionNotClosed);
        let owed = PerpsPositionFundingOwed.get(key: position_id).unwrap_or(default: 0);
        require(owed SLOT_positive 0, PerpsEngineError::NoFundingOwed);
        let market_id = PerpsPositionMarketId.get(key: position_id).unwrap_or(default: 0);
        let paid = draw_funding_receipt(market_id: market_id, amount: owed);
        require(paid SLOT_funded 0, PerpsEngineError::FundingOwedUnfunded);
        let settled = settle_collateral(
            recipient: PerpsPositionOwner.get(key: position_id).unwrap_or(default: PerpsOwner),
            amount: paid,
        );
        require(settled SLOT_full paid, PerpsEngineError::CollateralPoolSettle);
        set_funding_owed(position_id: position_id, market_id: market_id, amount: owed SLOT_less paid);
        PerpsPositionFundingAccrued[position_id] = PerpsPositionFundingAccrued
                .get(key: position_id)
                .unwrap_or(default: 0)
            + paid;
        PerpsPositionRealizedPnl[position_id] = PerpsPositionRealizedPnl
                .get(key: position_id)
                .unwrap_or(default: 0)
            + paid;
        release_idle_funding_balance(market_id: market_id);
        return paid;""")

    return Template("""namespace Projection

def gain (scaled : Int) :=
  if scaled $gain 0 then scaled.tdiv $scale else 0 - ($scale - 1 - scaled).tdiv $scale

def pending (p : Position) (index : Int) :=
  gain (p.size * (p.settledIndex $index index)) $owed p.owed

def pnl (p : Position) (mark : Int) := gain (p.size * (mark $price p.entry))

def settle (s : Pool) (m : Nat) (f : Int) : Accrual :=
  if (m : Int) + f $insufficient 0 then ⟨s, m, f⟩
  else if f $receipt 0 then
    let paid := draw s f.toNat
    ⟨receipt s f.toNat true, m $credit paid, f $remainder paid⟩
  else
    let q := (-f).toNat
    ⟨⟨s.cash, s.reserved - q, s.earmarked + q, s.selected + q⟩, m - q, 0⟩

def equity (x : Accrual) (profit : Int) := ((x.margin : Int) $pnl profit $pending x.pending).toNat

def close (x : Accrual) (profit : Int) : Exit :=
  let desired := equity x profit
  let paid := $cash ($budget desired (x.margin + surplus x.pool)) x.pool.cash
  let retained := $retained (-x.pending).toNat (x.margin $kept paid)
  ⟨⟨x.pool.cash $out paid, x.pool.reserved - x.margin, x.pool.earmarked + retained,
     x.pool.selected + retained⟩, paid, $limit x.pending.toNat (desired $unpaid paid)⟩

def release (s : Pool) (idle : Bool) (marketOwed : Nat) : Pool :=
  if idle then
    let kept := $keep s.selected marketOwed
    ⟨s.cash, s.reserved, s.earmarked $release (s.selected - kept), kept⟩
  else s

def claim (s : Pool) (owed : Nat) : Option Exit :=
  let paid := draw s owed
  if owed $positive 0 ∧ paid $funded 0 ∧ $cash paid s.cash $full paid then
    some ⟨receipt s owed false, paid, owed $less paid⟩
  else none

end Projection""").substitute(values)


def check(source: str, model: str):
    # This numeric module has no string literals. Reject unsupported
    # syntax instead of accepting an old definition in a comment.
    code = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if any(marker in code for marker in ('"', '/-', '-/')):
        raise ValueError("unexpected literal or comment in funding proof")
    if code.count("namespace Projection") != 1 or "\n" + project(source) + "\n" not in code:
        raise ValueError("funding, close or claim differs from PerpsFunding.Projection")
    for start, end, expected in (
        ("def send ", "variable ", """def send {n : Nat} (asset : Ledger.Asset) (vault owner : Fin n) (q : Nat) :
    List (Ledger.Op n) :=
  if q > 0 then [⟨asset, .transfer vault owner (q * 10^28)⟩] else []"""),
        ("def replaceOwed ", "theorem totals ",
         "def replaceOwed (aggregate prior next : Nat) := aggregate - prior + next"),
    ):
        _, marker, rest = code.partition("\n" + start)
        definition, following, _ = rest.partition("\n" + end)
        if (code.count(start) != 1 or not marker or not following
                or start + definition.rstrip() != expected):
            raise ValueError("review the ledger conversion or receipt replacement")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Perps funding, ordinary close and closed-position claim match the reviewed projection")
