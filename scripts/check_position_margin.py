"""Check the six PerpsEngine collateral and position paths in PositionMargin.

Assume admitted risk and oracle checks, correct position and market lookup,
fresh position keys and representable whole-unit arithmetic. The liquidation
and funding projections cover the shared rounding and settlement helpers.
"""
from __future__ import annotations

import re
from string import Template

import check_liquidation as liquidation
from check_asset_access import declarations
from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = liquidation.CONTRACT
MODEL = ROOT / "formal/SoraSwap/PositionMargin.lean"


def project(source: str) -> str:
    words = reviewed_tokens(source)
    table = declarations(words)
    slots = {}
    operators = {"==": "=", "!=": "≠", ">": ">", ">=": "≥", "<": "<", "<=": "≤",
                 "-": "-", "+": "+", "min_int": "min", "max_int": "max"}

    def read(match):
        key = match[1].lower() + "_id"
        return f"Perps{match[1]}{match[2]}.get(key: {key}).unwrap_or(default: 0)"

    def body(signature, pattern, public=False):
        name = signature.split("(")[0]
        expected_role = ("kotoage", "assetOps") if public else ("private", "initializer")
        if table.get(name, ())[:2] != expected_role:
            raise ValueError(f"unexpected role for {name}")
        header = tokens("fn " + signature + (" authorize(AssetOps) -> int" if public else ""))
        start = next(i for i, w in enumerate(words) if w == "fn" and words[i+1] == name)
        # Expand exact repeated map reads and error names before matching.
        pattern = re.sub(r"@(Position|Market)(\w+)", read, pattern).replace("E::", "PerpsEngineError::")
        expected, actual = tokens(pattern), table[name][2]
        if words[start:start+len(header)] != header or len(expected) != len(actual):
            raise ValueError(f"review signature or body of {name}")
        for key, token in zip(expected, actual, strict=True):
            if key.startswith("SLOT_"):
                value = operators.get(token)
                if value is None or slots.setdefault(key[5:], value) != value:
                    raise ValueError(f"inconsistent {key} in {name}")
            elif key != token:
                raise ValueError(f"unexpected {token} in {name}, expected {key}")

    body("assert_owner()", "assert_initialized(); require(PerpsOwner == context::authority(), E::EngineOwnerMismatch);")
    body("assert_risk_on()", """
        require(PerpsWithdrawalOnly == 0, E::WithdrawalOnly);
        require(PerpsAutomationSafeMode == 0, E::AutomationSafeMode);""")
    body("assert_position_open(int position_id)", """
        require(PerpsPositionOwner.contains(position_id), E::PositionMissing);
        require(@PositionStatus == 1, E::PositionNotOpen,);""")
    body("assert_position_owner(int position_id)", """
        assert_position_open(position_id);
        require(PerpsPositionOwner.get(key: position_id).unwrap_or(default: PerpsOwner)
            == context::authority(), E::PositionOwnerMismatch,);""")
    body("collect_collateral(AccountId payer, int amount)", """
        require(amount > 0, E::InvalidAmount);
        require(payer != PerpsCustodyAccount, E::InvalidAuthoritySeparation);
        move_asset_if_needed(from: payer, to: PerpsCustodyAccount, asset: PerpsCollateralAsset, amount: amount,);
        PerpsCollateralPoolBalance = PerpsCollateralPoolBalance SLOT_cash amount;""")
    body("owner_withdrawable_surplus()",
         # `min_int` matters only for a negative owed total, which the model excludes.
         """let general = general_surplus();
         return min_int(a: general, b: max_int(a: general SLOT_surplus PerpsFundingOwedTotal, b: 0));""")
    body("required_initial_margin(int size, int mark_price_bps, int leverage_bps)", """
        require(leverage_bps > 0, E::InvalidLeverage);
        let notional = position_notional(size: size, mark_price_bps: mark_price_bps);
        return (notional * 10_000 + leverage_bps - 1) / leverage_bps;""")
    body("fund_collateral_pool(int amount)", """
        assert_initialized(); collect_collateral(payer: context::authority(), amount: amount);
        return PerpsCollateralPoolBalance;""", public=True)
    body("withdraw_collateral_surplus(AccountId recipient, int amount,)", """
        assert_owner(); require(PerpsWithdrawalOnly == 1, E::WithdrawalOnly);
        require(amount SLOT_takePositive 0, E::InvalidAmount);
        require(amount SLOT_takeLimit owner_withdrawable_surplus(), E::CollateralPoolSettle);
        let settled = settle_collateral(recipient: recipient, amount: amount);
        require(settled == amount, E::CollateralPoolSettle); return PerpsCollateralPoolBalance;""", public=True)

    oracle = """let oracle = assert_fresh_market_oracle(market_id: market_id);
        let mark_price_bps = oracle.0; let index_price_bps = oracle.1;
        activate_due_market_terms(market_id: market_id);
        accrue_market_funding(market_id: market_id, mark_price_bps: mark_price_bps,
            index_price_bps: index_price_bps,);"""
    leverage = """
        var effective_leverage = requested_leverage_bps;
        require(effective_leverage >= 0, E::InvalidLeverage);
        if effective_leverage <= 0 { effective_leverage = @MarketMaxLeverageBps; }
        require(effective_leverage <= @MarketMaxLeverageBps, E::LeverageExceedsMarketCap,);"""
    risk = """assert_market_accepts_risk(market_id: market_id, projected_open_interest: projected_open_interest,);"""
    prices = """PerpsPositionMarkPrice[position_id] = mark_price_bps;
        PerpsPositionIndexPrice[position_id] = index_price_bps;"""
    market = "let market_id = @PositionMarketId;"
    settle = market + oracle + """
        require(settle_position_funding(position_id: position_id) == 1, E::InsufficientMargin,);"""

    def maintenance(size, entry):
        return f"""
            let next_equity = next_margin SLOT_pending @PositionFundingOwed SLOT_pnl
                unrealized_pnl(size: {size}, entry_price_bps: {entry}, mark_price_bps: mark_price_bps,);
            let maintenance = required_maintenance_margin(size: {size}, mark_price_bps: mark_price_bps,
                maintenance_margin_bps: @MarketMaintenanceMarginBps,);
            require(next_equity SLOT_maintenance maintenance, E::MaintenanceMargin);"""

    body("open_position(int market_id, int size, int margin, int requested_leverage_bps,)", f"""
        assert_initialized(); assert_risk_on(); require(size SLOT_nonzero 0, E::InvalidSize);
        require(margin SLOT_positive 0, E::InvalidMargin); {oracle} {leverage}
        require(margin SLOT_start required_initial_margin(size: size, mark_price_bps: mark_price_bps,
            leverage_bps: effective_leverage,), E::InsufficientInitialMargin,);
        let projected_open_interest = @MarketOpenInterest + abs_int(size); {risk}
        let position_id = PerpsNextPositionId; PerpsNextPositionId = position_id + 1;
        collect_collateral(payer: context::authority(), amount: margin); reserve_margin(amount: margin);
        PerpsPositionOwner[position_id] = context::authority(); PerpsPositionMarketId[position_id] = market_id;
        PerpsPositionSize[position_id] = size; PerpsPositionMargin[position_id] = margin;
        PerpsPositionEntryPrice[position_id] = mark_price_bps; {prices}
        PerpsPositionFundingAccrued[position_id] = 0; PerpsPositionFundingIndex[position_id] = @MarketFundingIndex;
        PerpsPositionRealizedPnl[position_id] = 0; PerpsPositionStatus[position_id] = 1;
        PerpsPositionActiveSlot[position_id] = 0; PerpsPositionQueuedSlot[position_id] = 0;
        PerpsPositionLastKeeperReward[position_id] = 0; PerpsPositionLastOwnerResidual[position_id] = 0;
        append_active_position(market_id: market_id, position_id: position_id);
        PerpsMarketOpenInterest[market_id] = projected_open_interest; return position_id;""", public=True)
    body("add_margin(int position_id, int amount)", f"""
        assert_initialized(); assert_position_owner_manageable(position_id);
        require(amount > 0, E::InvalidAmount); {market}
        collect_collateral(payer: context::authority(), amount: amount); reserve_margin(amount: amount);
        PerpsPositionMargin[position_id] = @PositionMargin SLOT_topUp amount;
        settle_position_funding(position_id: position_id);
        return market_utilisation_bps(market_id: market_id, projected_open_interest: @MarketOpenInterest,);""", public=True)
    body("remove_margin(int position_id, int amount)", f"""
        assert_initialized(); assert_risk_on(); assert_position_owner(position_id);
        require(amount SLOT_withdraw 0, E::InvalidAmount); {settle}
        let next_margin = @PositionMargin SLOT_reduction amount;
        require(next_margin >= 0, E::InsufficientMargin);
        let required = required_initial_margin(size: @PositionSize, mark_price_bps: mark_price_bps,
            leverage_bps: @MarketMaxLeverageBps,);
        require(next_margin SLOT_remove required, E::InitialMargin);
        {maintenance("@PositionSize", "@PositionEntryPrice")}
        let settled = settle_collateral(recipient: context::authority(), amount: amount);
        require(settled == amount, E::CollateralPoolSettle); release_margin_reserve(amount: amount);
        PerpsPositionMargin[position_id] = next_margin; {prices} return next_margin;""", public=True)
    body("apply_margin_change(int realized_pnl, int margin_delta)", """
        var settled_pnl = realized_pnl;
        if realized_pnl > 0 {
            settled_pnl = settle_collateral(recipient: context::authority(),
                amount: SLOT_payment(a: realized_pnl, b: general_surplus()),);
        }
        if realized_pnl < 0 { release_margin_reserve(amount: 0 - realized_pnl); }
        if margin_delta > 0 {
            collect_collateral(payer: context::authority(), amount: margin_delta);
            reserve_margin(amount: margin_delta);
        }
        if margin_delta < 0 {
            let released_margin = 0 - margin_delta;
            let settled = settle_collateral(recipient: context::authority(), amount: released_margin,);
            require(settled == released_margin, E::CollateralPoolSettle);
            release_margin_reserve(amount: released_margin);
        }
        return settled_pnl;""")
    body("modify_position(int position_id, int size_delta, int margin_delta, int requested_leverage_bps,)", f"""
        assert_initialized(); assert_position_owner(position_id); {settle}
        let current_size = @PositionSize; let next_size = current_size SLOT_delta size_delta;
        require(current_size * next_size SLOT_side 0, E::UseClosePosition);
        let size_change = abs_int(next_size) SLOT_change abs_int(current_size); {leverage}
        let projected_open_interest = @MarketOpenInterest + size_change;
        var entry_price_bps = @PositionEntryPrice; var margin = @PositionMargin; var realized_pnl = 0;
        if size_change SLOT_realized 0 {{
            realized_pnl = unrealized_pnl(size: current_size SLOT_closed next_size,
                entry_price_bps: entry_price_bps, mark_price_bps: mark_price_bps,);
            if realized_pnl < 0 {{
                require(margin + realized_pnl >= 0, E::InsufficientMargin); margin = margin + realized_pnl;
            }}
        }}
        let next_margin = margin SLOT_marginDelta margin_delta;
        require(next_margin SLOT_stillLive 0, E::InvalidResultingMargin);
        if size_change > 0 || margin_delta < 0 {{
            assert_risk_on();
            if size_change SLOT_increase 0 {{
                {risk}
                let weighted_entry = abs_int(current_size) * entry_price_bps SLOT_weight size_change * mark_price_bps;
                entry_price_bps = weighted_entry / abs_int(next_size);
                if next_size SLOT_long 0 && entry_price_bps * next_size SLOT_inexact weighted_entry {{
                    entry_price_bps = entry_price_bps SLOT_ceiling 1;
                }}
            }}
            require(next_margin SLOT_modify required_initial_margin(size: next_size, mark_price_bps: mark_price_bps,
                leverage_bps: effective_leverage,), E::InitialMargin,);
        }}
        {maintenance("next_size", "entry_price_bps")}
        realized_pnl = apply_margin_change(realized_pnl: realized_pnl, margin_delta: margin_delta,);
        PerpsPositionSize[position_id] = next_size; PerpsPositionMargin[position_id] = next_margin;
        PerpsPositionEntryPrice[position_id] = entry_price_bps;
        PerpsPositionRealizedPnl[position_id] = @PositionRealizedPnl + realized_pnl; {prices}
        PerpsMarketOpenInterest[market_id] = projected_open_interest; return next_margin;""", public=True)

    # The liquidation gate includes the full shared funding projection.
    liquidation.check(source, liquidation.MODEL.read_text())
    return PROJECTION.substitute(slots)


PROJECTION = Template("""namespace Projection

def initial (size : Int) (mark leverage : Nat) :=
  let notional := (size.natAbs * mark + 10000 - 1) / 10000
  (notional * 10000 + leverage - 1) / leverage

def fund (s : Pool) (q : Nat) := { s with cash := s.cash $cash q }

def take (s : Pool) (owed q : Nat) : Option Pool :=
  if q $takePositive 0 ∧ q $takeLimit surplus s $surplus owed then some { s with cash := s.cash - q } else none

def lock (s : Pool) (q : Nat) := { fund s q with reserved := s.reserved + q }

def start (s : Pool) (size : Int) (margin mark leverage : Nat) (index : Int) :
    Option (Pool × Position) :=
  if size $nonzero 0 ∧ margin $positive 0 ∧ leverage > 0 ∧ margin $start initial size mark leverage then
    some (lock s margin, ⟨size, mark, index, margin, 0⟩)
  else none

def topUp (s : Pool) (p : Position) (index : Int) (q : Nat) :=
  settle (lock s q) (p.margin $topUp q) (pending p index)

def change (p : Position) (size : Int) : Int := (size.natAbs : Int) $change p.size.natAbs

def realized (p : Position) (size : Int) (mark : Nat) :=
  if change p size $realized 0 then gain ((p.size $closed size) * ((mark : Int) - p.entry)) else 0

def entryPrice (p : Position) (size : Int) (mark : Nat) : Nat :=
  if change p size $increase 0 then
    let weighted := p.size.natAbs * p.entry.toNat $weight (change p size).toNat * mark
    let price := weighted / size.natAbs
    if size $long 0 ∧ price * size.natAbs $inexact weighted then price $ceiling 1 else price
  else p.entry.toNat

def adjust (x : Accrual) (profit delta : Int) : Adjustment :=
  let loss := (-profit).toNat
  let paid := $payment profit.toNat (surplus x.pool)
  let incoming := delta.toNat
  let withdrawn := (-delta).toNat
  let cash := x.pool.cash - paid + incoming - withdrawn
  let reserved := x.pool.reserved - loss + incoming - withdrawn
  ⟨{ x.pool with cash, reserved }, ((x.margin : Int) - loss $marginDelta delta).toNat,
    paid, incoming, withdrawn⟩

def safeMargin (x : Accrual) (size : Int) (entry mark bps margin : Nat) : Bool :=
  decide ((margin : Int) $pending x.pending $pnl gain (size * ((mark : Int) - entry)) $maintenance
    (maintenance size mark bps : Int))

def modify (s : Pool) (p : Position) (index : Int) (mark leverage bps : Nat)
    (sizeDelta delta : Int) : Option Adjustment :=
  let size := p.size $delta sizeDelta
  let f := pending p index
  let x := settle s p.margin f
  let profit := realized p size mark
  let a := adjust x profit delta
  if (p.margin : Int) + f ≥ 0 ∧ p.size * size $side 0 ∧ (-profit).toNat ≤ x.margin ∧
     (x.margin : Int) - (-profit).toNat $marginDelta delta $stillLive 0 ∧
     ((change p size ≤ 0 ∧ delta ≥ 0) ∨
       (leverage > 0 ∧ a.margin $modify initial size mark leverage)) ∧
     safeMargin x size (entryPrice p size mark) mark bps a.margin then some a else none

def remove (s : Pool) (p : Position) (index : Int) (mark leverage bps q : Nat) :
    Option Adjustment :=
  let f := pending p index
  let x := settle s p.margin f
  if q $withdraw 0 ∧ (p.margin : Int) + f ≥ 0 ∧ q ≤ x.margin ∧ leverage > 0 ∧
      x.margin $reduction q $remove initial p.size mark leverage ∧
      safeMargin x p.size p.entry.toNat mark bps (x.margin $reduction q) then
    some (adjust x 0 (-(q : Int)))
  else none

def payments {n : Nat} (asset : Ledger.Asset) (vault owner : Fin n) (a : Adjustment) :=
  send asset vault owner a.profit ++ send asset owner vault a.deposit ++
    send asset vault owner a.withdrawal

end Projection""")


def check(source: str, model: str):
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if lean.count("namespace Projection") != 1 or "\n" + project(source) + "\n" not in lean:
        raise ValueError("review perps margin and collateral against PositionMargin.lean")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Perps collateral, opening and margin changes match the Lean projection")
