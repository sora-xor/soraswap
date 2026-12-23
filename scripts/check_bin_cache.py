# SPDX-License-Identifier: Apache-2.0
"""Check the DLMM links, cached prices, count and impact reference against BinCache."""
import re

from check_asset_access import declarations
import check_bin_price as prices
import check_range_governor as governor
from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

POOL = prices.POOL
MODEL = ROOT / "formal/SoraSwap/BinCache.lean"
MAPS = {"BinPrice", "NextIndexedBin", "PreviousIndexedBin"}
SCALARS = {"BinStep", "ActiveBin", "InitialPrice", "FirstIndexedBin", "IndexedBinCount",
           "InitializationBin"}


def check(source: str, model: str):
    words = reviewed_tokens(source)
    table = declarations(words)
    # Includes adjacent_bin, both cursor moves, and the swap's price fallback.
    governor.check(source, governor.MODEL.read_text())
    prices.check(source, prices.ROUTER.read_text(), prices.MODEL.read_text())
    expected = tokens(INDEX)
    begin = words.index("ensure_bin_indexed") - 1
    if words[begin:begin+len(expected)] != expected:
        raise ValueError("review index insertion and retirement")
    for name in ("ensure_bin_indexed", "retire_bin"):
        if table[name][0] != "private":
            raise ValueError(f"unexpected public helper {name}")

    # The constructor initially stores active_bin as FirstIndexedBin. The
    # insertion path reads a virtual end sentinel while the count is zero.
    init = table["hajimari"][2]
    assignments = []
    for i, word in enumerate(init):
        if word in SCALARS and init[i+1] == "=":
            if init[:i].count("{") != init[:i].count("}"):
                raise ValueError(f"conditional initialization of {word}")
            assignments.extend(init[i:init.index(";", i)+1])
    if assignments != tokens("""
        InitialPrice = bin_price(bin_id: active_bin, bin_step: bin_step);
        InitializationBin = active_bin;
        BinStep = bin_step;
        ActiveBin = active_bin;
        IndexedBinCount = 0;
        FirstIndexedBin = active_bin;"""):
        raise ValueError("review pool price initialization")

    add = table["add_position_liquidity_impl"][2]
    head = tokens("ensure_bin_indexed(bin_id); let terms = deposit_terms(bin_id, base_amount, quote_amount);")
    if add[:len(head)] != head:
        raise ValueError("expected insertion before deposit")
    remove = table["remove_position_liquidity"][2]
    part = tokens(WITHDRAW)
    if remove[:len(part)] != part:
        raise ValueError("review last-share retirement")
    for name, (_, _, body) in table.items():
        if name in ("ensure_bin_indexed", "retire_bin"):
            continue
        for op, caller in (("ensure_bin_indexed", "add_position_liquidity_impl"),
                           ("retire_bin", "remove_position_liquidity")):
            if body.count(op) != int(name == caller):
                raise ValueError(f"unexpected call to {op} in {name}")
        for i, word in enumerate(body):
            if word in MAPS and (body[i+1] != "." or body[i+2] not in ("get", "contains")):
                raise ValueError(f"unreviewed use of {word} in {name}")
            if word in SCALARS and body[i+1] == "=" and name != "hajimari" and not (
                    word == "ActiveBin" and name in ("swap_direction", "native_range_governor_tick")):
                raise ValueError(f"unreviewed write to {word} in {name}")
    code = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if (code.count("namespace Projection") != 1 or PROJECTION not in code
            or code.count("def lastTraded ") != 1 or CURSOR not in code):
        raise ValueError("review BinCache projection")


CURSOR = """def lastTraded (p : SwapExecution.Pool) (amount : Nat) :=
  ((SwapExecution.posted p amount).map SwapExecution.Write.key).foldl
    (fun _ k => orient p.cfg.baseInput k) (orient p.cfg.baseInput p.active)"""


INDEX = """
    fn ensure_bin_indexed(int _ bin_id) {
        if BinPrice.contains(bin_id) { return; }
        let reserved = bin_id == InitializationBin || BinPrice.contains(InitializationBin) ? 0 : 1;
        require(IndexedBinCount + reserved < 64, DlmmPoolError::TooManyBins);
        PreviousIndexedBin.remove(bin_id);
        NextIndexedBin.remove(bin_id);
        BinPrice[bin_id] = bin_price(bin_id: bin_id, bin_step: BinStep);
        var next = IndexedBinCount == 0 ? 200_001 : FirstIndexedBin;
        var previous = -200_001;
        for _index_step in range(64) {
            if next >= bin_id { break; }
            previous = next;
            next = adjacent_bin(next, 0);
        }
        if previous >= -200_000 {
            NextIndexedBin[previous] = bin_id;
            PreviousIndexedBin[bin_id] = previous;
        } else {
            FirstIndexedBin = bin_id;
        }
        if next <= 200_000 {
            PreviousIndexedBin[next] = bin_id;
            NextIndexedBin[bin_id] = next;
        }
        if !BinPrice.contains(ActiveBin) {
            if bin_id < ActiveBin && bin_id > adjacent_bin(ActiveBin, 1) { PreviousIndexedBin[ActiveBin] = bin_id; }
            if bin_id > ActiveBin && bin_id < adjacent_bin(ActiveBin, 0) { NextIndexedBin[ActiveBin] = bin_id; }
        }
        IndexedBinCount = IndexedBinCount + 1;
    }

    fn retire_bin(int _ id) {
        let left = adjacent_bin(id, 1);
        let right = adjacent_bin(id, 0);
        require(IndexedBinCount > 0 && BinPrice.contains(id), DlmmPoolError::BinIndexCorrupt);
        if left < -200_000 {
            FirstIndexedBin = right;
        } else if right > 200_000 {
            NextIndexedBin.remove(left);
        } else {
            NextIndexedBin[left] = right;
        }
        if right <= 200_000 {
            if left < -200_000 {
                PreviousIndexedBin.remove(right);
            } else {
                PreviousIndexedBin[right] = left;
            }
        }
        if id == ActiveBin {
            InitialPrice = BinPrice.get(id).expect(DlmmPoolError::BinIndexCorrupt);
        } else {
            PreviousIndexedBin.remove(id);
            NextIndexedBin.remove(id);
            if !BinPrice.contains(ActiveBin) {
                if adjacent_bin(ActiveBin, 1) == id {
                    if left < -200_000 { PreviousIndexedBin.remove(ActiveBin); }
                    else { PreviousIndexedBin[ActiveBin] = left; }
                }
                if adjacent_bin(ActiveBin, 0) == id {
                    if right > 200_000 { NextIndexedBin.remove(ActiveBin); }
                    else { NextIndexedBin[ActiveBin] = right; }
                }
            }
        }
        BinPrice.remove(id);
        IndexedBinCount = IndexedBinCount - 1;
    }"""

WITHDRAW = """
        let recipient = context::authority();
        var p = settled(Positions.get(position_id).expect(DlmmPoolError::PositionNotFound));
        require(recipient == p.owner, DlmmPoolError::UnexpectedRecipient);
        let bin_id = p.bin;
        let owned_shares = p.shares;
        let supply = bin_share_supply_value(bin_id);
        require(shares > zero_quantity(), DlmmPoolError::InvalidShares);
        require(shares <= owned_shares, DlmmPoolError::InsufficientPositionShares);
        require(shares <= supply, DlmmPoolError::BinIndexCorrupt);
        let reserve_base = bin_reserve_base_value(bin_id);
        let reserve_quote = bin_reserve_quote_value(bin_id);
        let base_out = proportional_amount(reserve_base, shares, supply, asset_scale(BaseAsset));
        let quote_out = proportional_amount(reserve_quote, shares, supply, asset_scale(QuoteAsset));
        require(
            base_out > zero_quantity() || quote_out > zero_quantity(),
            DlmmPoolError::ZeroRemoval,
        );
        p.shares = owned_shares - shares;
        assert_position_size(p.shares);
        if shares == supply {
            let dust_base = reserve_base - base_out;
            let dust_quote = reserve_quote - quote_out;
            let pot_base = fees_base(bin_id);
            let pot_quote = fees_quote(bin_id);
            BinFeePotBase[bin_id] = (pot_base.0 + dust_base, pot_base.1);
            BinFeePotQuote[bin_id] = (pot_quote.0 + dust_quote, pot_quote.1);
            p.credit_base = p.credit_base + dust_base;
            p.credit_quote = p.credit_quote + dust_quote;
            retire_bin(bin_id);
            BinReserveBase.remove(bin_id);
            BinReserveQuote.remove(bin_id);
        } else {"""

PROJECTION = """namespace Projection

def start (s : Pool) := (s.cache s.active).getD s.fallback

def init (id step : Int) : Option Pool := do
  let p ← BinPrice.price id step
  return ⟨step, id, p, id, fun _ => none, 0, fun _ => last, fun _ => last⟩


def splice (links : Int → Int) (anchor : Bool) (a p y q x : Int) :=
  let cleared := if x = y then last else links x
  let left := if x = p then y else cleared
  let linked := if x = y ∧ q ≤ 200000 then q else left
  if anchor ∧ x = a ∧ a < y ∧ y < linked then y else linked


def held (s : Pool) (y : Int) := if y = s.home ∨ (s.cache s.home).isSome then 0 else 1

def ensure (s : Pool) (y : Int) : Option Pool := do
  if (s.cache y).isSome then return s
  if s.count + held s y ≥ 64 then none else
    let price ← BinPrice.price y s.step
    let (p,q) := scan s.next y 64 first
    let cache := fun x => if x = y then some price else s.cache x
    let anchor := (cache s.active).isNone
    return { s with
      cache := cache
      count := s.count + 1
      next := splice s.next anchor s.active p y q
      back := splice s.back anchor (-s.active) (-q) (-y) (-p) }


def bypass (links : Int → Int) (anchor : Bool) (a p y q x : Int) :=
  let linked := if x = p then q else links x
  if y = a then linked
  else if x = y then last
  else if anchor ∧ x = a ∧ linked = y then q else linked

def retire (s : Pool) (y : Int) : Option Pool := do
  let p := -s.back (-y)
  let q := s.next y
  if p ≥ y ∨ q ≤ y ∨ s.count = 0 then none else
    let price ← s.cache y
    let anchor := (s.cache s.active).isNone
    return { s with
      fallback := if y = s.active then price else s.fallback
      cache := fun x => if x = y then none else s.cache x
      count := s.count - 1
      next := bypass s.next anchor s.active p y q
      back := bypass s.back anchor (-s.active) (-q) (-y) (-p) }

end Projection"""


if __name__ == "__main__":
    check(POOL.read_text(), MODEL.read_text())
    print("DLMM cache initialization, insertion, retirement and impact reference match BinCache")
