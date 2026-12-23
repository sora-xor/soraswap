"""Bind the reviewed DLMM governor to both directions of the Lean scan."""
from __future__ import annotations

import re
from string import Template

from check_asset_access import declarations
from check_swap_arithmetic import POOL, MODEL as ARITHMETIC, check as check_arithmetic
from verify_contract_proofs import ROOT, permission_tokens as tokens

MODEL = ROOT / "formal/SoraSwap/RangeGovernor.lean"


def projection(source: str) -> str:
    words = tokens(source)
    table = declarations(words)
    values = {}

    def body(header: str, expected: str, public=False):
        head = tokens(header + " {")
        name = head[1]
        kind, role, actual = table.get(name, ("", "", []))
        if kind != ("kotoage" if public else "private") or (public and role != "admin"):
            raise ValueError(f"unexpected governor declaration {name}")
        at = next(i for i in range(len(words)) if words[i:i+2] == head[:2])
        if words[at:at+len(head)] != head:
            raise ValueError(f"changed signature for {name}")
        for word, token in zip(tokens(expected), actual, strict=True):
            if word.startswith("SLOT_"):
                key = word[5:]
                if not re.fullmatch(r"[1-9][0-9]{0,5}", token) or values.setdefault(key, token) != token:
                    raise ValueError(f"unexpected {key} in {name}")
            elif word != token:
                raise ValueError(f"changed {name}, expected {word!r}, found {token!r}")

    body("fn abs_int(int _ value) -> int", """
        if value < 0 { return 0 - value; }
        return value;""")
    body("""fn adjacent_bin(int _ bin_id, int _ descending) -> int
        ensures(implies(descending == 1, result < bin_id))
        ensures(implies(descending != 1, result > bin_id))""", """
        if descending == 1 {
            let previous = PreviousIndexedBin.get(bin_id).unwrap_or(-200_001);
            require(previous < bin_id, DlmmPoolError::BinIndexCorrupt);
            return previous;
        }
        let next = NextIndexedBin.get(bin_id).unwrap_or(200_001);
        require(next > bin_id, DlmmPoolError::BinIndexCorrupt);
        return next;""")
    body("fn governor_move_allowed(int _ target) -> bool", """
        if !BinPrice.contains(target) { return false; }
        let down = target < ActiveBin ? 1 : 0;
        let scale = asset_scale(down == 1 ? QuoteAsset : BaseAsset);
        let minimum = down == 1 ? MinReserveQuote : MinReserveBase;
        var cursor = target;
        for _index_step in range(SLOT_limit) {
            cursor = adjacent_bin(cursor, 1 - down);
            if (down == 1 && cursor > ActiveBin) || (down == 0 && cursor < ActiveBin) { return true; }
            let reserve = down == 1 ? bin_reserve_quote_value(cursor) : bin_reserve_base_value(cursor);
            if available_output(reserve, minimum, scale) > zero_quantity() { return false; }
        }
        return false;""")
    body("fn native_range_governor_tick() authorize(Admin)", """
        if RangeGovernorEnabled == 0 { return; }
        let current_slot = context::block_height();
        if RangeGovernorNextSlot > 0 && current_slot < RangeGovernorNextSlot { return; }
        var action = 0;
        if FeePips > RangeGovernorMaxFeePips {
            FeePips = RangeGovernorMaxFeePips;
            action = SLOT_cap;
        }
        let drift = abs_int(ActiveBin - RangeGovernorTargetActiveBin);
        if RangeGovernorMaxActiveBinDrift > 0 && drift > RangeGovernorMaxActiveBinDrift {
            if governor_move_allowed(RangeGovernorTargetActiveBin) {
                ActiveBin = RangeGovernorTargetActiveBin;
                action = action + SLOT_move;
            } else {
                action = action + SLOT_block;
            }
        }
        RangeGovernorLastSlot = current_slot;
        RangeGovernorLastAction = action;
        RangeGovernorNextSlot = current_slot + RangeGovernorCadenceSlots;""", public=True)

    # Reuse the reserve readers, scale lookup and available_output rounding.
    check_arithmetic(source, ARITHMETIC.read_text())
    return Template("""namespace Projection

def pays (side : Side) (k : Int) :=
  decide (available (side.reserve k) side.minimum (tick side.scale) > 0)

def checkedScan (step : Int → Int) (pay : Int → Bool) (a : Int) : Nat → Int → Option Bool
  | 0, _ => some false
  | n + 1, x =>
    let next := step x
    if next ≤ x then none
    else if next > a then some true
    else if pay next then some false else checkedScan step pay a n next

def checked (b : Book) (a t : Int) : Option Bool :=
  if !b.keys.contains t then some false
  else if t < a then checkedScan b.next (pays b.quote) a $limit t
  else checkedScan b.back (fun k => pays b.base (-k)) (-a) $limit (-t)

def allowed (b : Book) (a t : Int) :=
  b.keys.contains t &&
    if t < a then permits b.next (pays b.quote) a $limit t
    else permits b.back (fun k => pays b.base (-k)) (-a) $limit (-t)

def far (c : Config) (a : Int) :=
  decide (c.maxDrift > 0 ∧ (a - c.target).natAbs > c.maxDrift)

def run (c : Config) (now : Nat) (s : State) : State :=
  if !c.enabled then s
  else if s.due > 0 ∧ now < s.due then s
  else
    let fee := if s.fee > c.maxFee then c.maxFee else s.fee
    let action := if s.fee > c.maxFee then $cap else 0
    let move := far c s.active && allowed s.book s.active c.target
    { s with
      fee := fee
      active := if move then c.target else s.active
      action := action + (if far c s.active then (if move then $move else $block) else 0)
      lastSlot := now
      due := now + c.cadence }

end Projection""").substitute(values)


def check(source: str, model: str):
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if lean.count("namespace Projection") != 1 or projection(source) not in lean:
        raise ValueError("review DLMM governor against RangeGovernor.lean")


if __name__ == "__main__":
    check(POOL.read_text(), MODEL.read_text())
    print("DLMM governor scan, fee clamp, action and scheduling match the Lean projection")
