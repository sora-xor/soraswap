"""Bind the current epoch auction settlement body to its Lean projection.

Quantities are expressed in whole ticks of their asset until the final
conversion to ledger units. The translation assumes aligned nonnegative
amounts, faithful decimal rounding, valid side tags and a successful prefix
lookup. Storage, selection of the clearing tick and admission are separate.
"""
from __future__ import annotations

from hashlib import sha256
import re
from string import Template

from contract_projection import reviewed_tokens
from check_asset_access import declarations
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = ROOT / "contracts/batch_amm/epoch_auction.ko"
MODEL = ROOT / "formal/SoraSwap/AuctionSettlement.lean"


UNITS = MODEL.with_name("AuctionUnits.lean")
UNITS_SHA256 = "9a47db7e6583ef43de7334ee3f0956fe730136b08258db821314596dedf7722d"


def check_units(model: str) -> None:
    # The second calculation keeps ledger units through every rounding.
    terms = re.findall(r"^(?:abbrev|def) [^\n]+(?:\n +[^\n]+)*", model, flags=re.M)
    if sha256("\n".join(terms).encode()).hexdigest() != UNITS_SHA256:
        raise ValueError("review the ledger-unit auction rounding expressions")


def project(source: str) -> str:
    words = reviewed_tokens(source)
    if words[:3] != ["seiyaku", "EpochAuction", "{"]:
        raise ValueError("unexpected settlement contract")
    table = declarations(words)
    bindings = {}
    choices = {
        "op": {">=": "≥", "<=": "≤", "==": "=", "!=": "≠", ">": ">", "<": "<", "+": "+", "-": "-"},
        "asset": {"AuctionBaseAsset": "base", "AuctionQuoteAsset": "quote"},
        "qty": {"base_out": "baseOut", "quote_out": "quoteOut",
                "base_refund": "baseRefund", "quote_refund": "quoteRefund"},
        "side": {"bid_base_at_clearing": "e.bids", "ask_base_at_clearing": "e.asks"},
    }

    def body(name, shape):
        if name not in table:
            raise ValueError(f"missing settlement helper {name}")
        kind, role, actual = table[name]
        if (kind, role) != (("kotoage", "assetOps") if name == "settle_order" else ("private", "initializer")):
            raise ValueError(f"unexpected authority in {name}")
        pattern = tokens(shape)
        if len(pattern) != len(actual):
            raise ValueError(f"review changed {name} body")
        for word, value in zip(pattern, actual, strict=True):
            if not word.startswith("SLOT_"):
                if value != word:
                    raise ValueError(f"expected {word!r} in {name}, found {value!r}")
                continue
            group, field = word[5:].split("_", 1)
            if group == "num":
                if len(value) > 16 or not re.fullmatch(r"[1-9](?:_?[0-9])*", value):
                    raise ValueError(f"invalid {field} in {name}")
                value = int(value)
            else:
                value = choices[group].get(value)
            if value is None or bindings.setdefault(field, value) != value:
                raise ValueError(f"unreviewed {field} in {name}")

    # Named calls carry parameter names. Pin the order of positional calls
    # with multiple arguments, including same-typed scale arguments.
    for signature in (
        "fn lot_for_tick(int _ tick, int _ base_scale, int _ quote_scale)",
        "fn whole_lots(quantity _ amount, quantity _ lot)",
        "fn filled_prefix(quantity _ capacity, quantity _ matched, quantity _ total, int _ scale)",
        "fn settle_order(Name order_id) authorize(AssetOps) -> quantity",
    ):
        header = tokens(signature)
        if sum(words[i:i+len(header)] == header for i, word in enumerate(words) if word == "fn") != 1:
            raise ValueError(f"review {header[1]} signature")

    body("zero_quantity", "let quantity zero = 0; return zero;")
    body("assert_order_exists", """
        require(OrderOwner.contains(order_id), EpochAuctionError::OrderMissing);
        require(OrderEpoch.contains(order_id), EpochAuctionError::OrderMissing);""")
    body("order_owner_value", """assert_order_exists(order_id);
        return OrderOwner.get(order_id).unwrap_or(context::authority());""")
    body("order_epoch_value", """assert_order_exists(order_id);
        return OrderEpoch.get(order_id).unwrap_or(0);""")
    body("order_amount_value", "return OrderAmount.get(order_id).unwrap_or(zero_quantity());")
    body("epoch_status_for", """if order_epoch == EpochId { return EpochStatus; }
        return EpochStatusById.get(order_epoch).unwrap_or(0);""")
    for helper, field, default in (
        ("clearing_tick", "ClearingTick", "0"),
        ("clearing_base", "ClearingBase", "zero_quantity()"),
        ("bid_base_at_clearing", "BidBaseAtClearing", "zero_quantity()"),
        ("ask_base_at_clearing", "AskBaseAtClearing", "zero_quantity()"),
    ):
        body(f"epoch_{helper}_for", f"""
            if order_epoch == EpochId && !Epoch{field}ById.contains(order_epoch) {{
                return Epoch{field};
            }}
            return Epoch{field}ById.get(order_epoch).unwrap_or({default});""")
    body("tick_price", """let decimal scale = SLOT_num_price;
        return decimal::from_int(value: tick) / scale;""")
    body("asset_scale", """let definition = ledger::query::asset_definition(asset)
            .expect(EpochAuctionError::AssetDefinitionMissing);
        return definition.numeric_scale.unwrap_or(SLOT_num_precision);""")
    body("asset_unit", """let quantity smallest = 0.0000000000000000000000000001;
        return smallest.div_round(divisor: 1, scale: scale, mode: Rounding::ceil);""")
    body("lot_for_tick", """let unit = asset_unit(quote_scale);
        let size = unit.div_round(divisor: tick_price(tick), scale: base_scale, mode: Rounding::ceil);
        if size SLOT_op_sentinel asset_unit(base_scale) { return zero_quantity(); }
        return size;""")
    body("whole_lots", """if lot == zero_quantity() { return amount; }
        let size = decimal::from_quantity(value: lot);
        let count = amount.div_round(divisor: size, scale: 0, mode: Rounding::floor);
        return count.mul_div_round(multiplier: size, divisor: 1, scale: SLOT_num_precision, mode: Rounding::floor);""")
    body("base_capacity_for_bid", """
        if quote_amount == zero_quantity() || tick <= 0 { return zero_quantity(); }
        return quote_amount.div_round(divisor: tick_price(tick), scale: scale, mode: Rounding::floor);""")
    body("quote_for_base", """if base_amount == zero_quantity() || tick <= 0 { return zero_quantity(); }
        return base_amount.mul_div_round(multiplier: tick_price(tick), divisor: 1,
                                         scale: scale, mode: Rounding::floor,);""")
    body("crossing_side", """
        let side = OrderSide.get(order_id).unwrap_or(0);
        let limit = OrderLimitTick.get(order_id).unwrap_or(0);
        if side == 1 && limit SLOT_op_bidCross tick { return 1; }
        if side == 2 && limit SLOT_op_askCross tick { return 2; }
        return 0;""")
    body("capacity_for_order", """let amount = order_amount_value(order_id);
        if side == 1 {
            return whole_lots(base_capacity_for_bid(quote_amount: amount, tick: tick, scale: scale), lot);
        }
        return whole_lots(amount, lot);""")
    body("capacity_before_order", """
        let first = EpochFirstOrderIndexById.get(order_epoch).expect(EpochAuctionError::OrderIndexCorrupt);
        var prefix = zero_quantity();
        for offset in range(64) {
            let prior = OrderByIndex.get(first + offset).expect(EpochAuctionError::OrderIndexCorrupt);
            if prior == order_id { return prefix; }
            require(order_epoch_value(prior) == order_epoch, EpochAuctionError::OrderIndexCorrupt);
            if OrderStatus.get(prior).unwrap_or(0) SLOT_op_count SLOT_num_cancelled
                && crossing_side(order_id: prior, tick: tick) == side {
                prefix = prefix + capacity_for_order(order_id: prior, side: side, tick: tick, scale: scale, lot: lot);
            }
        }
        require(false, EpochAuctionError::OrderIndexCorrupt);
        return zero_quantity();""")
    body("filled_prefix", """return capacity.mul_div_round(
        multiplier: decimal::from_quantity(value: matched),
        divisor: decimal::from_quantity(value: total), scale: scale, mode: Rounding::floor,);""")
    body("move_asset_if_needed", """
        if amount SLOT_op_positive zero_quantity() {
            require(source SLOT_op_distinct destination, EpochAuctionError::SelfTransfer);
            ledger::asset::transfer(source: source, destination: destination,
                                    asset_definition: asset, amount: amount,);
        }""")

    def pair(side):
        return "".join(f"""
            move_asset_if_needed(source: AuctionContractId, destination: context::authority(),
                asset: SLOT_asset_{side}{leg}Asset, amount: SLOT_qty_{side}{leg},);"""
                       for leg in ("Payout", "Refund")) + f"return SLOT_qty_{side}Return;"

    body("settle_order", """
        let order_epoch = order_epoch_value(order_id);
        require(epoch_status_for(order_epoch) == SLOT_num_closed, EpochAuctionError::EpochNotClosed);
        require(order_owner_value(order_id) SLOT_op_owner context::authority(), EpochAuctionError::OrderOwnerMismatch,);
        require(OrderStatus.get(order_id).unwrap_or(0) == SLOT_num_open, EpochAuctionError::OrderSettled);
        let side = OrderSide.get(order_id).unwrap_or(0);
        let amount = order_amount_value(order_id);
        let tick = epoch_clearing_tick_for(order_epoch);
        let matched_base = epoch_clearing_base_for(order_epoch);
        let bid_base_at_clearing = epoch_bid_base_at_clearing_for(order_epoch);
        let ask_base_at_clearing = epoch_ask_base_at_clearing_for(order_epoch);
        var base_out = zero_quantity();
        var quote_out = zero_quantity();
        var base_refund = zero_quantity();
        var quote_refund = zero_quantity();
        if tick <= 0 || matched_base == zero_quantity() ||
            crossing_side(order_id: order_id, tick: tick) == 0 {
            if side == 1 { quote_refund = amount; } else { base_refund = amount; }
        } else {
            let base_scale = asset_scale(AuctionBaseAsset);
            let quote_scale = asset_scale(AuctionQuoteAsset);
            let lot = lot_for_tick(tick, base_scale, quote_scale);
            let total = (side == 1) ? SLOT_side_bids : SLOT_side_asks;
            let prior = capacity_before_order(order_id: order_id, order_epoch: order_epoch, side: side,
                                              tick: tick, scale: base_scale, lot: lot);
            let capacity = capacity_for_order(order_id: order_id, side: side, tick: tick, scale: base_scale, lot: lot);
            let before = whole_lots(filled_prefix(prior, matched_base, total, base_scale), lot);
            let after = whole_lots(filled_prefix(prior SLOT_op_extend capacity, matched_base, total, base_scale), lot);
            base_out = after SLOT_op_baseDelta before;
            let quote = quote_for_base(base_amount: after, tick: tick, scale: quote_scale)
                SLOT_op_quoteDelta quote_for_base(base_amount: before, tick: tick, scale: quote_scale);
            if side == 1 {
                require(amount SLOT_op_budget quote, EpochAuctionError::EpochAccountingInvariant);
                quote_refund = amount SLOT_op_bidSub quote;
            } else {
                quote_out = quote;
                require(amount SLOT_op_budget base_out, EpochAuctionError::EpochAccountingInvariant);
                base_refund = amount SLOT_op_askSub base_out;
            }
        }
        OrderStatus[order_id] = SLOT_num_done;
        OrderBaseOut[order_id] = base_out;
        OrderQuoteOut[order_id] = quote_out;
        OrderBaseRefund[order_id] = base_refund;
        OrderQuoteRefund[order_id] = quote_refund;
        if side == 1 {""" + pair("bid") + "}" + pair("ask"))

    # An indivisible quote tick divided by the price, rounded UP in base
    # ticks, is ceil(quoteUnit * priceScale / (baseUnit * tick)). The price
    # divisor must be representable at the assumed fixed precision.
    if bindings["price"] != 10 ** (len(str(bindings["price"])) - 1) or bindings["precision"] != 28:
        raise ValueError("review price or quantity precision")
    for leg in ("bidPayout", "bidRefund", "askPayout", "askRefund", "bidReturn", "askReturn"):
        bindings[leg + "Scale"] = bindings[leg].removesuffix("Out").removesuffix("Refund") + "Scale"

    return Template("""namespace Projection

def unit (scale : Option (Fin 29)) := 10 ^ ($precision - (scale.getD $precision).val)
def numerator (e : Epoch) := unit e.baseScale * max 1 e.tick
def denominator (e : Epoch) := unit e.quoteScale * $price

def lot (e : Epoch) :=
  let size := Pricing.up (denominator e) (numerator e)
  if size $sentinel 1 then 0 else size

def whole (amount size : Nat) := if size = 0 then amount else amount / size * size

def capacity (e : Epoch) (o : Slot) :=
  let raw := if o.bid then o.amount * denominator e / numerator e else o.amount
  whole raw (lot e)

def crosses (e : Epoch) (o : Slot) :=
  if o.bid then decide (o.limit $bidCross e.tick) else decide (o.limit $askCross e.tick)

def prior (e : Epoch) (bid : Bool) (slots : List Slot) :=
  (slots.map fun o =>
    if o.status $count $cancelled ∧ o.bid = bid ∧ crosses e o then capacity e o else 0).sum

def total (e : Epoch) (o : Slot) := if o.bid then $bids else $asks

def skipped (e : Epoch) (o : Slot) :=
  decide (e.tick = 0 ∨ e.matched = 0 ∨ crosses e o = false)

def portion (e : Epoch) (sideTotal cap : Nat) :=
  whole (cap * e.matched / sideTotal) (lot e)

def cost (e : Epoch) (base : Nat) := base * numerator e / denominator e

def fill (e : Epoch) (o : Slot) (pre : List Slot) : Nat × Nat :=
  if skipped e o then (0, 0) else
    let i := prior e o.bid pre
    let before := portion e (total e o) i
    let after := portion e (total e o) (i $extend capacity e o)
    (after $baseDelta before, cost e after $quoteDelta cost e before)

def receipt (o : Slot) (f : Nat × Nat) : Receipt :=
  if o.bid then ⟨$done, f.1, 0, 0, o.amount $bidSub f.2⟩
  else ⟨$done, f.1, f.2, o.amount $askSub f.1, 0⟩

def affordableCheck (e : Epoch) (o : Slot) (pre : List Slot) :=
  let f := fill e o pre
  decide ((skipped e o = true ∨ 0 < total e o) ∧ o.amount $budget (if o.bid then f.2 else f.1))

def leg {n : Nat} (vault owner : Fin n) (asset : Asset) (amount : Nat) : List (Op n) :=
  if amount $positive 0 then [⟨asset, .transfer vault owner amount⟩] else []

def transfers {n : Nat} (e : Epoch) (o : Slot) (r : Receipt)
    (vault owner : Fin n) (base quote : Asset) :=
  if o.bid then
    leg vault owner $bidPayoutAsset (r.$bidPayout * unit e.$bidPayoutScale) ++
    leg vault owner $bidRefundAsset (r.$bidRefund * unit e.$bidRefundScale)
  else
    leg vault owner $askPayoutAsset (r.$askPayout * unit e.$askPayoutScale) ++
    leg vault owner $askRefundAsset (r.$askRefund * unit e.$askRefundScale)

def returned (e : Epoch) (o : Slot) (r : Receipt) :=
  if o.bid then r.$bidReturn * unit e.$bidReturnScale else r.$askReturn * unit e.$askReturnScale

def settle {n : Nat} (auth : Admit n) (s : State n) (e : Epoch) (o : Slot) (pre : List Slot)
    (caller owner vault : Fin n) (base quote : Asset) : Option (Receipt × State n) :=
  if e.status = $closed ∧ owner $owner caller ∧ o.status = $open ∧ affordableCheck e o pre = true then
    let r := receipt o (fill e o pre)
    let ops := transfers e o r vault caller base quote
    if vault $distinct caller ∨ ops.isEmpty then (run auth s ops).map (fun t => (r,t))
    else none
  else none

end Projection""").substitute(bindings)


def check(source: str, model: str):
    expected = project(source)
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if lean.count("namespace Projection") != 1 or expected not in lean:
        raise ValueError("review epoch auction settlement against AuctionSettlement.lean")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    check_units(UNITS.read_text())
    print("Epoch auction settlement and refund expressions match the Lean projection")
