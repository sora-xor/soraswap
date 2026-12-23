"""Project DLMM deposit, exit, fee and pair-transfer logic into Liquidity.lean.

Assume the selected bin, price, position and native scales are read correctly.
Bin indexing and ledger admission are separate. Both asset views share one
position. Require the same update operators on both sides of the projection.
"""
from __future__ import annotations

import re
from string import Template

import check_bin_ledger
import check_swap_arithmetic
from check_asset_access import declarations
from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

POOL = check_bin_ledger.POOL
MODEL = ROOT / "formal/SoraSwap/Liquidity.lean"
FEES = ROOT / "formal/SoraSwap/BinFees.lean"


def extract(source: str) -> str:
    words = reviewed_tokens(source)
    table = declarations(words)
    if words[:3] != ["seiyaku", "DlmmPool", "{"] or "hajimari" not in table:
        raise ValueError("expected the DLMM pool and initializer")
    values = {}
    choices = {
        "op": {"==": "=", "!=": "≠", "<=": "≤", ">=": "≥", ">": ">", "<": "<", "+": "+", "-": "-"},
        "asset": {"BaseAsset": "base", "QuoteAsset": "quote"},
        "qty": {"base": "x", "quote": "y"},
        "account": {"source": "src", "destination": "dst"},
    }

    def unique(scope, fragment):
        pattern = tokens(fragment)
        matches = [i for i, t in enumerate(scope) if t == pattern[0] and scope[i:i+len(pattern)] == pattern]
        if len(matches) != 1:
            raise ValueError(f"expected one DLMM liquidity fragment {fragment}")
        return matches[0]

    def body(signature, pattern, *, public=False):
        name = signature.partition("(")[0]
        role = ("kotoage", "assetOps") if public else ("private", "initializer")
        if name not in table or table[name][:2] != role:
            raise ValueError(f"unexpected liquidity entry {name}")
        unique(words, "fn " + signature + (" authorize(AssetOps) -> quantity" if public else ""))
        actual, expected = table[name][2], tokens(pattern)
        if len(actual) != len(expected):
            raise ValueError(f"review changed liquidity control flow in {name}")
        for slot, token in zip(expected, actual, strict=True):
            if slot.startswith("SLOT_"):
                kind, key = slot[5:].split("_", 1)
                value = choices[kind].get(token)
                if value is None or values.setdefault(key, value) != value:
                    raise ValueError(f"unexpected {key} in {name}")
            elif token != slot:
                raise ValueError(f"expected {slot} in {name}, got {token}")

    init = table["hajimari"][2]
    unique(init, """require(base_asset != quote_asset, DlmmPoolError::IdenticalAssets);
        require(launchpad_executor != context::authority() && launchpad_executor != vault_account,
            DlmmPoolError::InvalidAuthoritySeparation,);
        assert_valid_fee(fee_pips);""")
    unique(init, "FeePips = fee_pips; BinStep = bin_step; ActiveBin = active_bin;")
    for name, origin in (("BaseAsset", "base_asset"), ("QuoteAsset", "quote_asset"),
                         ("VaultAccount", "vault_account"), ("InitializationBin", "active_bin"),
                         ("LaunchpadExecutorAccount", "launchpad_executor"),
                         ("BinLiquidityCap", "bin_liquidity_cap")):
        unique(words, f"{name} =")
        unique(init, f"{name} = {origin};")
    body("launchpad_position_id()", 'return Name::parse("launchpad_executor");')
    body("transfer_pair(AccountId _ source, AccountId _ destination, quantity _ base, quantity _ quote)", """
        move_asset_if_needed(source: SLOT_account_firstFrom, destination: SLOT_account_firstTo,
            asset: SLOT_asset_first, amount: SLOT_qty_firstQty);
        move_asset_if_needed(source: SLOT_account_secondFrom, destination: SLOT_account_secondTo,
            asset: SLOT_asset_second, amount: SLOT_qty_secondQty);""")
    body("proportional_amount(quantity _ amount, quantity _ part, quantity _ total, int _ scale)", """
        return amount.mul_div_round(multiplier: decimal::from_quantity(part),
            divisor: decimal::from_quantity(total), scale: scale, mode: Rounding::floor);""")
    body("weighted_value(quantity _ base, quantity _ quote, decimal _ base_weight, decimal _ quote_weight)",
         "return base * base_weight + quote * quote_weight;")
    body("composition_fee(quantity _ amount, quantity _ retained, int _ scale)", """
        if retained >= amount { return zero_quantity(); }
        let fee = decimal::from_int(FeePips);
        let charge = (amount - retained).mul_div_round(multiplier: fee,
            divisor: 1_000_000.0 - fee, scale: scale, mode: Rounding::ceil);
        return min_quantity(left: amount, right: charge);""")
    body("deposit_terms(int _ bin_id, quantity _ base, quantity _ quote)", """
        require((base == zero_quantity() || bin_id SLOT_op_baseSide ActiveBin)
            && (quote == zero_quantity() || bin_id SLOT_op_quoteSide ActiveBin), DlmmPoolError::WrongSide);
        let base_scale = asset_scale(BaseAsset); let quote_scale = asset_scale(QuoteAsset);
        require(floor_asset_amount(amount: base, scale: base_scale) SLOT_op_baseAligned base &&
            floor_asset_amount(amount: quote, scale: quote_scale) SLOT_op_quoteAligned quote,
            DlmmPoolError::InvalidAmount);
        let price = BinPrice.get(bin_id).expect(DlmmPoolError::BinIndexCorrupt);
        let supply = bin_share_supply_value(bin_id);
        let rb = bin_reserve_base_value(bin_id); let rq = bin_reserve_quote_value(bin_id);
        let decimal unit = 10_000_000_000_000_000_000_000_000_000;
        let base_weight = price * unit;
        let contribution = weighted_value(base, quote, base_weight, unit);
        var minted = zero_quantity(); var fb = zero_quantity(); var fq = zero_quantity();
        if supply > zero_quantity() {
            let value = weighted_value(rb, rq, base_weight, unit);
            require(value SLOT_op_live zero_quantity(), DlmmPoolError::ZeroLiquidity);
            minted = proportional_amount(supply, contribution, value, 28);
            let cb = proportional_amount(rb SLOT_op_cb base, minted, supply + minted, base_scale);
            let cq = proportional_amount(rq SLOT_op_cq quote, minted, supply + minted, quote_scale);
            if cb SLOT_op_chargeQuote base { fq = composition_fee(quote, cq, quote_scale); }
            else if cq SLOT_op_chargeBase quote { fb = composition_fee(base, cb, base_scale); }
            if fb > zero_quantity() || fq > zero_quantity() {
                minted = proportional_amount(supply, weighted_value(base SLOT_op_netB fb,
                    quote SLOT_op_netQ fq, base_weight, unit), value, 28);
            }
        } else {
            minted = contribution.div_round(divisor: unit, scale: 28, mode: Rounding::floor);
        }
        require(minted SLOT_op_positive zero_quantity(), DlmmPoolError::ZeroLiquidity);
        if BinLiquidityCap > zero_quantity() {
            require(rb + (base - fb) SLOT_op_baseCap BinLiquidityCap, DlmmPoolError::BaseReserveCap);
            require(rq + (quote - fq) SLOT_op_quoteCap BinLiquidityCap, DlmmPoolError::QuoteReserveCap);
        }
        return (minted, fb, fq);""")
    for name, minimum, argument in (("add_position_liquidity", "min_shares_out", "quantity min_shares_out,"),
                                    ("seed_bin", "zero_quantity()", "")):
        body(f"{name}(Name position_id, int bin_id, quantity base_amount, quantity quote_amount, {argument})", f"""
            require(position_id != launchpad_position_id(), DlmmPoolError::PositionOwnerMismatch);
            return add_position_liquidity_impl(position_id: position_id, provider: context::authority(),
                bin_id: bin_id, base_amount: base_amount, quote_amount: quote_amount,
                min_shares_out: {minimum},);""", public=True)
    body("seed_launchpad_liquidity(quantity amount_in, quantity min_out,)", """
        require(context::authority() SLOT_op_executor LaunchpadExecutorAccount, DlmmPoolError::LaunchpadExecutorMismatch,);
        require(amount_in SLOT_op_seedB zero_quantity() && min_out SLOT_op_seedQ zero_quantity(),
            DlmmPoolError::ZeroLiquidity,);
        return add_position_liquidity_impl(position_id: launchpad_position_id(), provider: LaunchpadExecutorAccount,
            bin_id: InitializationBin, base_amount: amount_in, quote_amount: min_out,
            min_shares_out: zero_quantity());""", public=True)
    body("assert_position_size(quantity _ shares)", """
        require(shares == zero_quantity() || shares SLOT_op_floor 0.000000000001, DlmmPoolError::InvalidShares);""")
    # Credit growth against the old supply. Checkpoint before increasing the
    # old owner's shares. A transfer uses gross inputs and reserves get net.
    body("""add_position_liquidity_impl(Name position_id, AccountId provider, int bin_id,
             quantity base_amount, quantity quote_amount, quantity min_shares_out,)""", """
        ensure_bin_indexed(bin_id);
        let terms = deposit_terms(bin_id, base_amount, quote_amount);
        let minted = terms.0;
        credit_bin_fee(bin_id, terms.1, 1); credit_bin_fee(bin_id, terms.2, 0);
        require(minted SLOT_op_minimum min_shares_out, DlmmPoolError::InsufficientSharesOut);
        var p = Positions.get(position_id).unwrap_or(empty_position(provider, bin_id));
        require(p.owner == provider, DlmmPoolError::PositionOwnerMismatch);
        require(p.bin == bin_id, DlmmPoolError::PositionBinMismatch);
        p = settled(p);
        transfer_pair(provider, VaultAccount, base_amount, quote_amount);
        BinReserveBase[bin_id] = bin_reserve_base_value(bin_id) SLOT_op_in (base_amount SLOT_op_net terms.1);
        BinReserveQuote[bin_id] = bin_reserve_quote_value(bin_id) SLOT_op_in (quote_amount SLOT_op_net terms.2);
        BinShareSupply[bin_id] = bin_share_supply_value(bin_id) + minted;
        p.shares = p.shares + minted; assert_position_size(p.shares);
        Positions[position_id] = p; return minted;""")
    owner = """
        let recipient = context::authority();
        var p = settled(Positions.get(position_id).expect(DlmmPoolError::PositionNotFound));
        require(recipient == p.owner, DlmmPoolError::UnexpectedRecipient);
        let bin_id = p.bin;"""
    body("remove_position_liquidity(Name position_id, quantity shares,)", owner + """
        let owned_shares = p.shares; let supply = bin_share_supply_value(bin_id);
        require(shares SLOT_op_burn zero_quantity(), DlmmPoolError::InvalidShares);
        require(shares SLOT_op_owned owned_shares, DlmmPoolError::InsufficientPositionShares);
        require(shares SLOT_op_issued supply, DlmmPoolError::BinIndexCorrupt);
        let reserve_base = bin_reserve_base_value(bin_id);
        let reserve_quote = bin_reserve_quote_value(bin_id);
        let base_out = proportional_amount(reserve_base, shares, supply, asset_scale(BaseAsset));
        let quote_out = proportional_amount(reserve_quote, shares, supply, asset_scale(QuoteAsset));
        require(base_out SLOT_op_payB zero_quantity() || quote_out SLOT_op_payQ zero_quantity(), DlmmPoolError::ZeroRemoval,);
        p.shares = owned_shares - shares; assert_position_size(p.shares);
        if shares SLOT_op_last supply {
            let dust_base = reserve_base SLOT_op_dust base_out;
            let dust_quote = reserve_quote SLOT_op_dust quote_out;
            let pot_base = fees_base(bin_id); let pot_quote = fees_quote(bin_id);
            BinFeePotBase[bin_id] = (pot_base.0 SLOT_op_bonus dust_base, pot_base.1);
            BinFeePotQuote[bin_id] = (pot_quote.0 SLOT_op_bonus dust_quote, pot_quote.1);
            p.credit_base = p.credit_base + dust_base; p.credit_quote = p.credit_quote + dust_quote;
            retire_bin(bin_id); BinReserveBase.remove(bin_id); BinReserveQuote.remove(bin_id);
        } else {
            BinReserveBase[bin_id] = reserve_base SLOT_op_out base_out;
            BinReserveQuote[bin_id] = reserve_quote SLOT_op_out quote_out;
        }
        Positions[position_id] = p; BinShareSupply[bin_id] = supply - shares;
        transfer_pair(VaultAccount, recipient, base_out, quote_out);
        return base_out + quote_out;""", public=True)
    body("payable_credit(quantity _ base, quantity _ quote)", """
        return (floor_asset_amount(amount: base, scale: asset_scale(BaseAsset)),
                floor_asset_amount(amount: quote, scale: asset_scale(QuoteAsset)));""")
    body("collect_position_fees(Name position_id)", owner + """
        let payout = payable_credit(p.credit_base, p.credit_quote);
        let payout_base = payout.0; let payout_quote = payout.1;
        if payout_base SLOT_op_emptyB zero_quantity() && payout_quote SLOT_op_emptyQ zero_quantity() {
            return zero_quantity();
        }
        p.credit_base = p.credit_base - payout_base; p.credit_quote = p.credit_quote - payout_quote;
        Positions[position_id] = p;
        let pot_base = fees_base(bin_id);
        BinFeePotBase[bin_id] = (pot_base.0 SLOT_op_claim payout_base, pot_base.1);
        let pot_quote = fees_quote(bin_id);
        BinFeePotQuote[bin_id] = (pot_quote.0 SLOT_op_claim payout_quote, pot_quote.1);
        transfer_pair(VaultAccount, recipient, payout_base, payout_quote);
        return payout_base + payout_quote;""", public=True)
    # Reuse the complete checks for empty/settled positions, share supply,
    # scale fallback, pot growth, per-side reads and the ledger transfer helper.
    check_bin_ledger.check(source, check_bin_ledger.MODEL.read_text())
    check_swap_arithmetic.check(source, check_swap_arithmetic.MODEL.read_text())
    return PROJECTION.substitute(values)


PROJECTION = Template("""namespace Projection

def terms (r : Request) (rb rq shares : Nat) : Terms :=
  let contribution := value r.base r.quote r.price
  if shares > 0 then
    let before := value rb rq r.price
    let initial := shares * contribution / before
    let cb := down ((rb $cb r.base) * initial) (shares + initial) r.baseTick
    let cq := down ((rq $cq r.quote) * initial) (shares + initial) r.quoteTick
    let fq := if cb $chargeQuote r.base then composition r.quote cq r.pips r.quoteTick else 0
    let fb := if cb $chargeQuote r.base then 0 else
      if cq $chargeBase r.quote then composition r.base cb r.pips r.baseTick else 0
    let minted := if fb > 0 ∨ fq > 0 then
      shares * value (r.base $netB fb) (r.quote $netQ fq) r.price / before else initial
    ⟨minted, fb, fq⟩
  else ⟨contribution / scale, 0, 0⟩

def accept (r : Request) (rb rq shares : Nat) : Option Terms :=
  let t := terms r rb rq shares
  if (r.base = 0 ∨ r.bin $baseSide r.active) ∧ (r.quote = 0 ∨ r.bin $quoteSide r.active) ∧
      down r.base 1 r.baseTick $baseAligned r.base ∧ down r.quote 1 r.quoteTick $quoteAligned r.quote ∧
      (shares = 0 ∨ value rb rq r.price $live 0) ∧ t.minted $positive 0 ∧
      (r.cap = 0 ∨ (rb + (r.base - t.fb) $baseCap r.cap ∧ rq + (r.quote - t.fq) $quoteCap r.cap)) ∧
      t.minted $minimum r.minimum then some t else none

def deposit (b : Side) (amount fee minted : Nat) : Side :=
  let growth := b.growth + fee * scale / b.total
  { b with
    reserve := b.reserve $in (amount $net fee), pot := b.pot + fee, growth := growth,
    total := Updates.issue b.total minted,
    current := replace growth b.current (Updates.increase b.current.shares minted) 0 }

def remove (b : Side) (shares tick : Nat) : Side × Nat :=
  let paid := down (b.reserve * shares) b.total tick
  let dust := if shares $last b.total then b.reserve $dust paid else 0
  ({ b with
     reserve := if shares $last b.total then 0 else b.reserve $out paid,
     pot := b.pot $bonus dust, total := Updates.retire b.total shares,
     current := replace b.growth b.current (Updates.decrease b.current.shares shares) dust }, paid)

def claim (b : Side) (tick : Nat) : Side × Nat :=
  let paid := payout b.growth tick b.current
  ({ b with pot := b.pot $claim paid, current := collect b.growth tick b.current }, paid)

def pair {n : Nat} (src dst : Fin n) (base quote : Ledger.Asset) (x y : Nat) :=
  AuctionSettlement.Projection.leg $firstFrom $firstTo $first $firstQty ++ AuctionSettlement.Projection.leg $secondFrom $secondTo $second $secondQty

def route {n : Nat} (launch reserved : Bool) (caller executor : Fin n)
    (initial : Int) (r : Request) : Bool :=
  if launch then decide (caller $executor executor ∧ reserved ∧ r.bin = initial ∧
    r.base $seedB 0 ∧ r.quote $seedQ 0 ∧ r.minimum = 0)
  else !reserved


def sized (shares : Nat) : Bool := decide (shares = 0 ∨ shares $floor 10^16)

def withdraw (b q : Side) (shares tb tq : Nat) : Option ((Side × Nat) × (Side × Nat)) :=
  let x := remove b shares tb
  let y := remove q shares tq
  if shares $burn 0 ∧ shares $owned b.current.shares ∧ shares $issued b.total ∧ (x.2 $payB 0 ∨ y.2 $payQ 0) ∧
      sized (b.current.shares - shares)
    then some (x,y) else none

def collectPair (b q : Side) (tb tq : Nat) : (Side × Nat) × (Side × Nat) :=
  let x := claim b tb
  let y := claim q tq
  if x.2 $emptyB 0 ∧ y.2 $emptyQ 0 then ((b,0),(q,0)) else (x,y)

end Projection""")


def code(model: str):
    return re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)


def check(source: str, model: str, fees: str | None = None):
    projection = extract(source)
    lean = code(model)
    if lean.count("namespace Projection") != 1 or "\n" + projection + "\n" not in lean:
        raise ValueError("review DLMM liquidity against Liquidity.lean")
    # The projection calls the existing BinFees definitions directly.
    fees = code(FEES.read_text() if fees is None else fees)
    for fragment in (
        "theorem scale_value : scale = 10^28 := precision.property",
        "def value (base quote price : Nat) := base * price + quote * scale",
        """def composition (amount retained pips tick : Nat) :=
  if retained ≥ amount then 0
  else min amount (up ((amount - retained) * pips) (tick * (1000000 - pips)) * tick)""",
        """def settle (growth : Nat) (p : Position) : Position :=
  ⟨p.shares, growth, p.credit + p.shares * (growth - p.debt) / scale⟩""",
        """def replace (growth : Nat) (p : Position) (shares dust : Nat) : Position :=
  ⟨shares, growth, (settle growth p).credit + dust⟩""",
        """def payout (growth tick : Nat) (p : Position) :=
  down (settle growth p).credit 1 tick""",
        """def collect (growth tick : Nat) (p : Position) : Position :=
  let s := settle growth p
  { s with credit := s.credit - payout growth tick p }""",
    ):
        if "\n" + fragment + "\n" not in fees:
            raise ValueError("review the imported BinFees calculation")


if __name__ == "__main__":
    check(POOL.read_text(), MODEL.read_text())
    print("DLMM liquidity terms, reserve edits, fee claims and transfers match the Lean projection")
