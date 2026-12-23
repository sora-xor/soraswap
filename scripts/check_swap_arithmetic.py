"""Check DLMM swap arithmetic, ordered fill writes and fee allocation.

The selected branch shapes encode the translation of Ko scale-aware numeric
operations. This checks source correspondence, not VM decimal semantics,
the choice of visited bins, oracle/cache integrity or ledger admission.
"""
from __future__ import annotations

import re
from string import Template

from check_asset_access import declarations
from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

POOL = ROOT / "contracts/dlmm/dlmm_pool.ko"
MODEL = ROOT / "formal/SoraSwap/SwapArithmetic.lean"
FEE_MODEL = ROOT / "formal/SoraSwap/SwapFees.lean"
EXECUTION_MODEL = ROOT / "formal/SoraSwap/SwapExecution.lean"


def visit_limit(words: list[str], init: list[str]) -> None:
    """Pool.bounds requires the checked constructor input to reach the stored limit unchanged."""
    start = words.index("hajimari")
    header = words[start:words.index("{", start)]
    if not any(header[i:i+3] == ["int", "max_bins_per_swap", ","] for i in range(len(header))):
        raise ValueError("review DLMM swap visit parameter")
    cursor = 0
    for statement in (
        "require(max_bins_per_swap > 0, DlmmPoolError::InvalidMaxBinsPerSwap);",
        "require(max_bins_per_swap <= 64, DlmmPoolError::InvalidMaxBinsPerSwap);",
        "MaxBinsPerSwap = max_bins_per_swap;",
    ):
        part = tokens(statement)
        hits = [i for i in range(cursor, len(init)) if init[i:i+len(part)] == part]
        if len(hits) != 1:
            raise ValueError("review DLMM swap visit limit")
        i = hits[0]
        if (init[:i].count("{") != init[:i].count("}") or "return" in init[:i]
                or (i and init[i-1] not in {";", "}"})):
            raise ValueError("conditional DLMM swap visit limit")
        cursor = i + len(part)
    # Two guards and the stored value must be the only uses of the parameter.
    writes = sum(words[i+1] == "=" or (words[i+1] in "+-*/%" and words[i+2] == "=")
                 for i, word in enumerate(words[:-2]) if word == "MaxBinsPerSwap")
    if init.count("max_bins_per_swap") != 3 or writes != 1:
        raise ValueError("unexpected reassignment of DLMM swap visit limit")


def projections(source: str) -> tuple[str, str]:
    words = reviewed_tokens(source)
    if words[:3] != ["seiyaku", "DlmmPool", "{"]:
        raise ValueError("unexpected DLMM swap contract")
    table = declarations(words)
    if "hajimari" not in table:
        raise ValueError("missing DLMM pool constructor")
    visit_limit(words, table["hajimari"][2])
    values = {}
    choices = {
        "asset": {"BaseAsset": "c.baseScale", "QuoteAsset": "c.quoteScale"},
        "reserve": {"reserve_base": "b.base", "reserve_quote": "b.quoteReserve"},
        "floor": {"MinReserveBase": "c.minBase", "MinReserveQuote": "c.minQuote"},
        "op": {">=": "≥", "<=": "≤", ">": ">", "<": "<", "==": "=", "!=": "≠", "-": "-", "+": "+"},
    }

    def body(name, shape):
        actual = table[name][2]
        expected = tokens(shape)
        if len(actual) != len(expected):
            raise ValueError(f"changed DLMM function {name}")
        for word, token in zip(expected, actual, strict=True):
            if not word.startswith("SLOT_"):
                if word != token:
                    raise ValueError(f"changed {name}: expected {word!r}, found {token!r}")
                continue
            kind, key = word[5:].split("_", 1)
            if kind == "number":
                if len(token) > 16 or not re.fullmatch(r"[1-9](?:_?[0-9])*", token):
                    raise ValueError(f"unexpected {key} in {name}")
                value = int(token)
            else:
                value = choices[kind].get(token)
            if value is None or values.setdefault(key, value) != value:
                raise ValueError(f"unreviewed {key} in {name}")

    # Include the returned list capacity independently of the local list,
    # and the view ABI used to discard the list after planning a quote.
    for header in (
        """fn swap_plan(quantity _ amount_in, quantity _ min_out, int _ require_full_fill, int _ base_input)
            -> (quantity, quantity, List<(int, quantity, quantity, quantity), 64>) {""",
        """fn swap_direction(AccountId trader, AccountId recipient, quantity amount_in,
            quantity min_out, int require_full_fill, int base_input,) -> quantity {""",
        "view fn execution_account() authorize(anyone) -> AccountId {",
        """view fn quote_exact_in(quantity amount_in, int input_is_base, quantity min_out,
            bool require_full_fill,) authorize(anyone) -> quantity {""",
        """fn checked_swap_debit(quantity _ amount_in, quantity _ amount_remaining,
            quantity _ amount_out, quantity _ min_out, int _ require_full_fill,)""",
        "fn available_output(quantity _ reserve, quantity _ minimum, int _ scale)",
        "fn credit_bin_fee(int _ id, quantity _ fee, int _ base_input)",
    ):
        part = tokens(header)
        if sum(words[i:i+len(part)] == part for i, word in enumerate(words) if word == part[0]) != 1:
            raise ValueError(f"review swap signature in {part[part.index('fn')+1]}")

    body("execution_account", "return context::seiyaku_subject();")
    body("zero_quantity", "let quantity zero = 0; return zero;")
    body("zero_decimal", "let decimal zero = 0; return zero;")
    body("min_quantity", "if left <= right { return left; } return right;")
    body("asset_scale", """let definition = ledger::query::asset_definition(asset)
        .expect(DlmmPoolError::AssetDefinitionMissing,);
        return definition.numeric_scale.unwrap_or(SLOT_number_precision);""")
    # SwapExecution.impact models both ceilings. Keep the absolute difference,
    # original price denominator and exact conversion to basis points fixed.
    body("price_impact_bps", """var delta = current_price - start_price;
        if delta < 0 { delta = 0 - delta; }
        let ratio = delta.div_round(divisor: start_price, scale: 12, mode: Rounding::ceil);
        return decimal::to_int_round(ratio * 10_000, mode: Rounding::ceil);""")
    body("floor_asset_amount", "return amount.div_round(divisor: 1.0, scale: scale, mode: Rounding::floor);")
    body("available_output", """if reserve <= minimum { return zero_quantity(); }
        return floor_asset_amount(amount: reserve SLOT_op_available minimum, scale: scale);""")
    body("assert_valid_fee", """require(fee_pips >= 0, DlmmPoolError::InvalidFeePips);
        require(fee_pips < SLOT_number_pips, DlmmPoolError::InvalidFeePips);""")
    body("fee_multiplier", """let decimal scale = SLOT_number_pips;
        let fee = decimal::from_int(fee_pips);
        return (scale SLOT_op_fee fee) / scale;""")
    body("fee_adjusted_amount", """return amount_in.mul_div_round(multiplier: fee_multiplier(fee_pips),
        divisor: 1.0, scale: SLOT_number_precision, mode: Rounding::floor,);""")
    body("swap_output_from_gross", """let net = fee_adjusted_amount(amount_in: gross, fee_pips: fee_pips);
        if base_input == 1 {
            return net.mul_div_round(multiplier: price, divisor: 1.0, scale: output_scale, mode: Rounding::floor,);
        }
        return net.div_round(divisor: price, scale: output_scale, mode: Rounding::floor);""")
    body("swap_net_for_available", """if base_input == 1 {
            return available.div_round(divisor: price, scale: SLOT_number_precision, mode: Rounding::ceil);
        }
        return available.mul_div_round(multiplier: price, divisor: 1.0, scale: SLOT_number_precision,
            mode: Rounding::ceil,);""")
    for asset in ("Base", "Quote"):
        body("bin_reserve_" + asset.lower() + "_value",
             f"return BinReserve{asset}.get(bin_id).unwrap_or(zero_quantity());")
        body("fees_" + asset.lower(),
             f"return BinFeePot{asset}.get(bin_id).unwrap_or((zero_quantity(), zero_decimal()));")
    body("bin_share_supply_value", "return BinShareSupply.get(bin_id).unwrap_or(zero_quantity());")
    # The allocation is directional. Both sides must use exactly the same
    # arithmetic against the correct old pot and the current bin's supply.
    body("credit_bin_fee", """
        if fee == zero_quantity() { return; }
        let growth = fee.ratio_round(divisor: bin_share_supply_value(id),
            scale: SLOT_number_growthScale, mode: Rounding::floor);
        if base_input == 1 {
            let old = fees_base(id);
            BinFeePotBase[id] = (old.0 SLOT_op_pot fee, old.1 SLOT_op_growth growth);
        } else {
            let old = fees_quote(id);
            BinFeePotQuote[id] = (old.0 SLOT_op_pot fee, old.1 SLOT_op_growth growth);
        }""")
    body("checked_swap_debit", """let amount_used = amount_in SLOT_op_used amount_remaining;
        require(amount_used > zero_quantity(), DlmmPoolError::InsufficientInputUsed);
        if require_full_fill == 1 { require(amount_used == amount_in, DlmmPoolError::PartialFill); }
        require(amount_out SLOT_op_slippage min_out, DlmmPoolError::Slippage);
        return amount_used;""")
    # Keep the whole loop context, so changing cap equality, swapping a tick,
    # moving a debit outside the positive-fill branch or an early return fails.
    body("swap_plan", """
        let input_asset = base_input == 1 ? SLOT_asset_inBase : SLOT_asset_inQuote;
        let input_scale = asset_scale(input_asset);
        let output_asset = base_input == 1 ? SLOT_asset_outBase : SLOT_asset_outQuote;
        let output_scale = asset_scale(output_asset);
        require(floor_asset_amount(amount: amount_in, scale: input_scale) == amount_in, DlmmPoolError::InvalidAmount,);
        let fee_pips = FeePips;
        let start_price = BinPrice.get(ActiveBin).unwrap_or(InitialPrice);
        var current_bin = ActiveBin;
        if !BinPrice.contains(current_bin) { current_bin = adjacent_bin(current_bin, base_input); }
        require(abs_int(current_bin) <= 200_000, DlmmPoolError::NoExecutableLiquidity);
        var List<(int, quantity, quantity, quantity), 64> fills = [];
        var amount_remaining = amount_in;
        var amount_out = zero_quantity();
        var bins_visited = 0;
        for _index_step in range(64) {
            let price = BinPrice.get(current_bin).expect(DlmmPoolError::BinIndexCorrupt);
            if ImpactCapBps > 0 && price_impact_bps(start_price: start_price, current_price: price) > ImpactCapBps { break; }
            let reserve_base = bin_reserve_base_value(current_bin);
            let reserve_quote = bin_reserve_quote_value(current_bin);
            let reserve_in = base_input == 1 ? SLOT_reserve_riBase : SLOT_reserve_riQuote;
            let reserve_out = base_input == 1 ? SLOT_reserve_roBase : SLOT_reserve_roQuote;
            let floor_out = base_input == 1 ? SLOT_floor_floorBase : SLOT_floor_floorQuote;
            let available = available_output(reserve_out, floor_out, output_scale);
            var output = zero_quantity();
            if available > zero_quantity() {
                var gross_limit = amount_remaining;
                if BinLiquidityCap > zero_quantity() {
                    gross_limit = min_quantity(left: amount_remaining,
                        right: available_output(BinLiquidityCap, reserve_in, input_scale));
                }
                var gross_used = gross_limit;
                output = swap_output_from_gross(gross: gross_limit, fee_pips: fee_pips,
                    price: price, output_scale: output_scale, base_input: base_input,);
                if output SLOT_op_cap available {
                    let net_needed = swap_net_for_available(available: available, price: price, base_input: base_input,);
                    gross_used = min_quantity(left: gross_limit, right: net_needed.div_round(
                        divisor: fee_multiplier(fee_pips), scale: input_scale, mode: Rounding::ceil),);
                    output = available;
                }
                if gross_used > zero_quantity() && output > zero_quantity() {
                    let net_used = fee_adjusted_amount(amount_in: gross_used, fee_pips: fee_pips);
                    let next_in = reserve_in + net_used; let next_out = reserve_out - output;
                    fills.try_push((current_bin, base_input == 1 ? next_in : next_out,
                        base_input == 1 ? next_out : next_in, gross_used SLOT_op_feePart net_used))
                        .expect(DlmmPoolError::BinIndexCorrupt);
                    amount_remaining = amount_remaining SLOT_op_spend gross_used;
                    amount_out = amount_out SLOT_op_earn output;
                }
            }
            bins_visited = bins_visited + 1;
            if amount_remaining == zero_quantity() || output < available || bins_visited >= MaxBinsPerSwap { break; }
            current_bin = adjacent_bin(current_bin, base_input);
            if abs_int(current_bin) > 200_000 { break; }
        }
        let amount_used = checked_swap_debit(amount_in, amount_remaining, amount_out, min_out, require_full_fill,);
        return (amount_used, amount_out, fills);""")
    body("swap_direction", """
        let plan = swap_plan(amount_in, min_out, require_full_fill, base_input);
        var last_traded = ActiveBin;
        for fill in plan.2 {
            let id = fill.0; BinReserveBase[id] = fill.1; BinReserveQuote[id] = fill.2;
            credit_bin_fee(id, fill.3, base_input); last_traded = id;
        }
        ActiveBin = last_traded;
        let amount_used = plan.0; let amount_out = plan.1;
        let input_asset = base_input == 1 ? SLOT_asset_inBase : SLOT_asset_inQuote;
        let output_asset = base_input == 1 ? SLOT_asset_outBase : SLOT_asset_outQuote;
        move_asset_if_needed(source: trader, destination: VaultAccount, asset: input_asset, amount: amount_used,);
        move_asset_if_needed(source: VaultAccount, destination: recipient, asset: output_asset, amount: amount_out,);
        return amount_out;""")
    body("move_asset_if_needed", """if amount > zero_quantity() {
        require(source != destination, DlmmPoolError::CustodySelfTransfer);
        ledger::asset::transfer(source: source, destination: destination,
            asset_definition: asset, amount: amount,);
    }""")
    body("swap_exact_in_impl", """
        let base_input = input_asset == BaseAsset ? 1 : 0;
        if base_input == 0 { require(input_asset == QuoteAsset, DlmmPoolError::AssetNotInPool); }
        return swap_direction(trader: trader, recipient: recipient, amount_in: amount_in,
            min_out: min_out, require_full_fill: require_full_fill, base_input: base_input,);""")
    body("swap_exact_in", """return swap_exact_in_impl(
        trader: context::authority(), recipient: context::authority(), input_asset: input_asset,
        amount_in: amount_in, min_out: min_out, require_full_fill: 0,);""")
    for direction, flag in (("base", 1), ("quote", 0)):
        body("swap_exact_in_" + direction, f"""return swap_direction(
            trader: context::authority(), recipient: context::authority(), amount_in: amount_in,
            min_out: min_out, require_full_fill: 1, base_input: {flag},);""")
    body("quote_exact_in", """
        require(input_is_base == 0 || input_is_base == 1, DlmmPoolError::AssetNotInPool);
        return swap_plan(amount_in, min_out, require_full_fill ? 1 : 0, input_is_base).1;""")

    digits = len(str(values["pips"])) - 1
    if values["pips"] != 10 ** digits or digits > values["precision"]:
        raise ValueError("fee ratio is not an exact decimal at this precision")
    values["exponent"] = values["precision"] - digits
    arithmetic = Template("""namespace Projection

def unit : Nat := 10 ^ $precision
def tick (s : Option (Fin 29)) := 10 ^ ($precision - (s.getD $precision).val)
def inputTick (c : Config) := tick (if c.baseInput then $inBase else $inQuote)
def outputTick (c : Config) := tick (if c.baseInput then $outBase else $outQuote)
def reserveIn (c : Config) (b : Snapshot) := if c.baseInput then $riBase else $riQuote
def reserveOut (c : Config) (b : Snapshot) := if c.baseInput then $roBase else $roQuote
def floorOut (c : Config) := if c.baseInput then $floorBase else $floorQuote

def multiplier (c : Config) := ($pips $fee c.fee) * 10 ^ $exponent
def adjusted (c : Config) (gross : Nat) := gross * multiplier c / unit

def output (c : Config) (b : Snapshot) (gross : Nat) :=
  let net := adjusted c gross
  if c.baseInput then Pricing.down (net * b.price) unit (outputTick c)
  else Pricing.down (net * unit) b.price (outputTick c)

def netNeeded (c : Config) (b : Snapshot) (available : Nat) :=
  if c.baseInput then Pricing.up (available * unit) b.price
  else Pricing.up (available * b.price) unit

def grossNeeded (c : Config) (b : Snapshot) (available : Nat) :=
  Pricing.up (netNeeded c b available * unit) (inputTick c * multiplier c) * inputTick c

def available (reserve floor tickSize : Nat) :=
  if reserve ≤ floor then 0 else Pricing.down (reserve $available floor) 1 tickSize

def fill (c : Config) (b : Snapshot) (limit payable : Nat) : Nat × Nat :=
  if payable = 0 then (0, 0) else
    let out := output c b limit
    if out $cap payable then (min limit (grossNeeded c b payable), payable)
    else (limit, out)

def offer (c : Config) (b : Snapshot) (remaining : Nat) :=
  let payable := available (reserveOut c b) (floorOut c) (outputTick c)
  let limit := if c.liquidityCap > 0 then
    min remaining (available c.liquidityCap (reserveIn c b) (inputTick c)) else remaining
  fill c b limit payable

def plan (c : Config) : List Snapshot → Nat → Bins.Plan
  | [], left => ⟨left, 0, 0, 0⟩
  | b :: bins, left =>
    let (gross, paid) := offer c b left
    if gross > 0 ∧ paid > 0 then
      let net := adjusted c gross
      let tail := plan c bins (left $spend gross)
      ⟨tail.remaining, paid $earn tail.output, net + tail.reserves, (gross $feePart net) + tail.fees⟩
    else plan c bins left

def run (c : Config) (bins : List Snapshot) (amount minOut : Nat) (full : Bool) :=
  let p := plan c bins amount
  let used := amount $used p.remaining
  if Pricing.down amount 1 (inputTick c) = amount ∧ used > 0 ∧
      (full = true → used = amount) ∧ p.output $slippage minOut then some (used, p.output)
  else none

end Projection""").substitute(values)
    allocation = Template("""namespace Allocation

def credit (b : BinLedger.Bin) (fee : Nat) :=
  if fee = 0 then b else
    let growth := fee * 10^$growthScale / b.total
    { b with pot := b.pot $pot fee, growth := b.growth $growth growth }

def write (baseInput : Bool) (w : Write) (s : Sides) : Sides :=
  let base := { s true with reserve := w.base }
  let quote := { s false with reserve := w.quoteReserve }
  if baseInput then fun side => if side then credit base w.fee else quote
  else fun side => if side then base else credit quote w.fee

end Allocation""").substitute(values)
    return arithmetic, allocation


def extract(source: str) -> str:
    return projections(source)[0]


# These fixed fragments correspond to the exact push and iteration shapes
# checked above. A fill stores both post-trade reserves in base/quote order.
WRITES = """structure Write where
  key : Int
  base : Nat
  quoteReserve : Nat
  fee : Nat

def record (p : Pool) (k : Int) (gross paid : Nat) : Write :=
  let c := p.cfg
  let net := adjusted c gross
  let nextIn := reserveIn c (p.read k) + net
  let nextOut := reserveOut c (p.read k) - paid
  ⟨k, if c.baseInput then nextIn else nextOut, if c.baseInput then nextOut else nextIn,
    gross - net⟩

def writes (p : Pool) : List Int → Nat → List Write
  | [], _ => []
  | k :: ks, amount =>
    let (used, paid) := offer p.cfg (p.read k) amount
    if 0 < used ∧ 0 < paid then
      record p k used paid :: writes p ks (amount - used)
    else writes p ks amount"""

FEE_REPLAY = """def replay (direction : Bool) (k : Int) : List Write → Sides → Sides
  | [], s => s
  | w :: ws, s =>
    replay direction k ws (if w.key = k then write direction w s else s)"""


def check(source: str, model: str, fee_model: str | None = None, execution_model: str | None = None):
    arithmetic, allocation = projections(source)
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if lean.count("namespace Projection") != 1 or arithmetic not in lean:
        raise ValueError("review DLMM swap arithmetic against SwapArithmetic.lean")
    if fee_model is None:
        fee_model = FEE_MODEL.read_text()
    fees = re.sub(r"/-.*?-/|--[^\n]*", "", fee_model, flags=re.S)
    if (fees.count("namespace Allocation") != 1 or allocation not in fees
            or fees.count("def replay ") != 1 or FEE_REPLAY + "\n\n" not in fees):
        raise ValueError("review DLMM fee allocation against SwapFees.lean")
    if execution_model is None:
        execution_model = EXECUTION_MODEL.read_text()
    execution = re.sub(r"/-.*?-/|--[^\n]*", "", execution_model, flags=re.S)
    if (execution.count("structure Write ") != 1 or WRITES + "\n\n" not in execution
            or "  limit : Nat\n  bounds : 0 < limit ∧ limit ≤ 64\n\n" not in execution
            or "def posted (p : Pool) (amount : Nat) := writes p (keys p amount) amount\n\n" not in execution):
        raise ValueError("review DLMM fill records against SwapExecution.lean")


if __name__ == "__main__":
    check(POOL.read_text(), MODEL.read_text())
    print("DLMM directional swap, fill records and fee allocation tokens match the Lean projections")
