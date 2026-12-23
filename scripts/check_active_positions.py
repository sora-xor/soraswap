"""Bind the perps active-position index and candidate snapshot to Lean.

This recognizes the reviewed token shapes. The caller checkers bind admission,
opening, closing and liquidation including the mapping from action 3 to removal.
Assume immutable declarations, fresh positive IDs, correct market association,
valid initial state, representable arithmetic and atomic successful storage.
"""
from __future__ import annotations

import re
from string import Template

import check_position_margin as margin
from check_asset_access import declarations
from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = margin.CONTRACT
MODEL = ROOT / "formal/SoraSwap/ActivePositions.lean"


def check_uses(words, table, reviewed):
    """Exclude additional writers or unreviewed calls to an index mutator."""
    maps = {"PerpsMarketActivePositionCount", "PerpsMarketScanCursor",
            "PerpsPositionActiveSlot", "PerpsActivePositionBySlot"}
    scalars = {"PerpsLifecycleMaxItems", "PerpsNextMarketId", "PerpsNextPositionId"}
    for name in maps | scalars:
        expected = tokens("state " + ("StateMap<int, int>" if name in maps else "int") + f" {name};")
        starts = [i for i, word in enumerate(words) if word == "state"
                  and words[i:i+len(expected)] == expected]
        if len(starts) != 1:
            raise ValueError(f"review active position state {name}")

    # Each of these functions is matched in full here or in the caller checks.
    paths = {"open_position", "close_position", "run_liquidation_pass", "native_lifecycle_tick",
             "liquidate_position", "liquidate_position_native", "finish_liquidation",
             "process_liquidation_candidate", "process_liquidation_candidate_native"}
    tracked = paths | maps | scalars | {
        "begin_liquidation_scan", "append_active_position", "remove_active_position",
        "configure_trigger_lifecycle", "register_market", "hajimari",
    }
    # Pin relevant statements in the straight-line initializers, and the
    # read-only references in views. Reject any additional occurrence.
    fragments = {
        "hajimari": ["PerpsLifecycleMaxItems = 1;", "PerpsNextMarketId = 1;", "PerpsNextPositionId = 1;"],
        "register_market": ["let market_id = PerpsNextMarketId; PerpsNextMarketId = market_id + 1;",
                            "PerpsMarketActivePositionCount[market_id] = 0; PerpsMarketScanCursor[market_id] = 0;"],
        "engine_config": ["PerpsNextMarketId, PerpsNextPositionId,"],
        "trigger_lifecycle_state": ["PerpsLifecycleMaxItems,"],
        "liquidation_state": ["PerpsMarketActivePositionCount.get(key: market_id).unwrap_or(default: 0),"
                              "PerpsMarketScanCursor.get(key: market_id).unwrap_or(default: 0),"],
    }
    if not fragments.keys() <= table.keys():
        raise ValueError("missing active position initializer or view")
    for fn, (kind, role, body) in table.items():
        if fn in reviewed or fn in paths:
            continue
        if fn in ("hajimari", "register_market"):
            if ("{" in body or "}" in body or body.count("return") != int(fn == "register_market")
                    or (fn == "register_market" and ((kind, role) != ("kotoage", "assetOps")
                        or body[-3:] != tokens("return market_id;")))):
                raise ValueError(f"review active position initialization in {fn}")
        elif fn in fragments and kind != "view":
            raise ValueError(f"unexpected view role {fn}")
        residual = list(body)
        for fragment in fragments.get(fn, ()):
            expected = tokens(fragment)
            hits = [i for i, word in enumerate(body) if word == expected[0]
                    and body[i:i+len(expected)] == expected]
            if len(hits) != 1:
                raise ValueError(f"review active position reference in {fn}")
            residual[hits[0]:hits[0]+len(expected)] = [None] * len(expected)
        if tracked.intersection(residual):
            raise ValueError(f"unreviewed active position access in {fn}")


def project(source: str) -> str:
    words = reviewed_tokens(source)
    table = declarations(words)
    values = {}
    operators = {"==": "=", "!=": "≠", ">": ">", ">=": "≥", "<": "<", "<=": "≤",
                 "-": "-", "+": "+", "*": "*"}
    reviewed = set()
    for snippet in FUNCTIONS.split("\n\n"):
        pattern = tokens(snippet)
        start = pattern.index("fn")
        name = pattern[start+1]
        reviewed.add(name)
        access = ("kotoage", "admin") if start else ("private", "initializer")
        if table.get(name, ())[:2] != access:
            raise ValueError(f"unexpected access for {name}")
        begin = next(i for i, word in enumerate(words) if word == "fn" and words[i+1] == name) - start
        actual = words[begin:words.index("{", begin)] + ["{"] + table[name][2] + ["}"]
        if len(actual) != len(pattern):
            raise ValueError(f"changed signature or body of {name}")
        for want, token in zip(pattern, actual, strict=True):
            if want.startswith("SLOT_"):
                key = want[5:]
                if key in ("stride", "bound"):
                    value = str(int(token)) if re.fullmatch(r"[1-9](?:_?[0-9]){0,17}", token) else None
                else:
                    value = operators.get(token)
                if value is None or values.setdefault(key, value) != value:
                    raise ValueError(f"inconsistent {key} in {name}")
            elif token != want:
                raise ValueError(f"unexpected {token} in {name}, expected {want}")

    check_uses(words, table, reviewed)
    # Includes liquidation and funding, binding scan limits and both candidate loops.
    margin.check(source, margin.MODEL.read_text())
    return PROJECTION.substitute(values)


FUNCTIONS = """fn min_int(int a, int b) -> int {
    if a <= b {
        return a;
    }
    return b;
}

fn market_slot_key(int market_id, int slot) -> int {
    return market_id SLOT_pack SLOT_stride SLOT_add slot;
}

fn normalized_scan_cursor(int cursor, int active_count) -> int {
    if active_count <= 0 {
        return 0;
    }
    if cursor < 0 || cursor >= active_count {
        return 0;
    }
    return cursor;
}

fn wrapped_market_slot(int cursor, int offset, int active_count) -> int {
    if active_count <= 0 {
        return 0;
    }
    let slot = cursor SLOT_offset offset;
    if slot SLOT_wrap active_count {
        return slot SLOT_modulo active_count;
    }
    return slot;
}

fn append_active_position(int market_id, int position_id) {
    let slot = PerpsMarketActivePositionCount.get(key: market_id).unwrap_or(default: 0);
    require(slot SLOT_lower 0 && slot SLOT_upper SLOT_stride, PerpsEngineError::OpenInterestCap);
    PerpsActivePositionBySlot[market_slot_key(market_id: market_id, slot: slot)] = position_id;
    PerpsPositionActiveSlot[position_id] = slot;
    PerpsMarketActivePositionCount[market_id] = slot SLOT_step 1;
}

fn remove_active_position(int market_id, int position_id) {
    let count = PerpsMarketActivePositionCount.get(key: market_id).unwrap_or(default: 0);
    if count <= 0 {
        PerpsPositionActiveSlot[position_id] = -1;
        return;
    }
    let slot = PerpsPositionActiveSlot.get(key: position_id).unwrap_or(default: -1);
    if slot < 0 || slot SLOT_stale count {
        PerpsPositionActiveSlot[position_id] = -1;
        return;
    }
    let last_slot = count SLOT_drop 1;
    let last_key = market_slot_key(market_id: market_id, slot: last_slot);
    let removed_key = market_slot_key(market_id: market_id, slot: slot);
    if slot SLOT_other last_slot {
        let moved_position_id = PerpsActivePositionBySlot.get(key: last_key).unwrap_or(default: 0);
        PerpsActivePositionBySlot[removed_key] = moved_position_id;
        PerpsPositionActiveSlot[moved_position_id] = slot;
    }
    PerpsActivePositionBySlot[last_key] = 0;
    PerpsMarketActivePositionCount[market_id] = last_slot;
    PerpsPositionActiveSlot[position_id] = -1;
    if last_slot <= 0 {
        PerpsMarketScanCursor[market_id] = 0;
        return;
    }
    let cursor = PerpsMarketScanCursor.get(key: market_id).unwrap_or(default: 0);
    if cursor SLOT_redirect last_slot && slot SLOT_other last_slot {
        PerpsMarketScanCursor[market_id] = slot;
        return;
    }
    if cursor SLOT_reset last_slot {
        PerpsMarketScanCursor[market_id] = 0;
    }
}

fn begin_liquidation_scan(int market_id, int limit) -> List<int, SLOT_bound> {
    let active_count = PerpsMarketActivePositionCount.get(key: market_id).unwrap_or(default: 0);
    let cursor = normalized_scan_cursor(
        cursor: PerpsMarketScanCursor.get(key: market_id).unwrap_or(default: 0),
        active_count: active_count,
    );
    let scan_limit = min_int(a: limit, b: active_count);
    var List<int, SLOT_bound> candidates = [];
    for offset in range(SLOT_bound) {
        if offset >= scan_limit { break; }
        let slot = wrapped_market_slot(cursor: cursor, offset: offset, active_count: active_count);
        let position_id = PerpsActivePositionBySlot
            .get(key: market_slot_key(market_id: market_id, slot: slot))
            .expect(PerpsEngineError::PositionMissing);
        candidates.try_push(position_id).expect(PerpsEngineError::ScanSizeExceedsCap);
    }
    if scan_limit SLOT_partial active_count {
        PerpsMarketScanCursor[market_id] = wrapped_market_slot(
            cursor: cursor, offset: scan_limit, active_count: active_count,
        );
    } else {
        PerpsMarketScanCursor[market_id] = 0;
    }
    return candidates;
}

kotoage fn configure_trigger_lifecycle(
    int cadence_slots,
    int max_items_per_tick,
    int enabled,
) authorize(Admin) {
    assert_owner();
    require(cadence_slots >= 0, PerpsEngineError::InvalidCadence);
    require(max_items_per_tick > 0, PerpsEngineError::InvalidMaxItems);
    require(max_items_per_tick <= SLOT_bound, PerpsEngineError::MaxItemsTooHigh);
    require(enabled == 0 || enabled == 1, PerpsEngineError::InvalidEnabled);
    PerpsLifecycleCadenceSlots = cadence_slots;
    PerpsLifecycleMaxItems = max_items_per_tick;
    PerpsLifecycleEnabled = enabled;
    PerpsLifecycleNextSlot = context::block_height() + cadence_slots;
    if PerpsLifecycleMarketCursor <= 0 {
        PerpsLifecycleMarketCursor = 1;
    }
    ledger::trigger::set_enabled(
        trigger: Name::parse("soraswap_perps_lifecycle_tick"),
        enabled: enabled == 1,
    );
}"""


PROJECTION = Template("""namespace Projection

def stride : Nat := $stride

def packed (market : Int) (slot : Nat) := market $pack (stride : Int) $add slot

structure Table where
  count : Nat
  slot : Nat → Nat
  index : Nat → Int
  cursor : Int

def empty : Table := ⟨0, fun _ => 0, fun _ => -1, 0⟩

def room (slot : Int) := decide (slot $lower 0 ∧ slot $upper stride)

def append (b : Table) (id : Nat) : Option Table :=
  let i := b.count
  if room i then
    some { b with
      slot := fun j => if j = i then id else b.slot j
      index := fun x => if x = id then i else b.index x
      count := i $step 1 }
  else none

abbrev Slots := Int → Nat

def install (store : Slots) (market : Int) (i id : Nat) : Slots :=
  fun key => if key = packed market i then id else store key

def compact (store : Slots) (market : Int) (slot last : Nat) : Slots :=
  let lastKey := packed market last
  let removedKey := packed market slot
  let shifted := if slot $other last then
    fun key => if key = removedKey then store lastKey else store key
  else store
  fun key => if key = lastKey then 0 else shifted key

def adjust (cursor : Int) (slot last : Nat) : Int :=
  if last ≤ 0 then 0
  else if cursor $redirect last ∧ slot $other last then slot
  else if cursor $reset last then 0
  else cursor

def erase (b : Table) (id slot : Nat) : Table :=
  let last := b.count $drop 1
  let moved := b.slot last
  { count := last
    slot := fun j =>
      if j = last then 0 else if slot $other last ∧ j = slot then moved else b.slot j
    index := fun x =>
      if x = id then -1 else if slot $other last ∧ x = moved then slot else b.index x
    cursor := adjust b.cursor slot last }

def remove (b : Table) (id : Nat) :=
  let position := b.index id
  if b.count ≤ 0 ∨ position < 0 ∨ position $stale b.count then
    { b with index := fun x => if x = id then -1 else b.index x }
  else erase b id position.toNat

def normal (cursor : Int) (count : Nat) :=
  if count ≤ 0 then 0
  else if cursor < 0 ∨ cursor ≥ count then 0 else cursor.toNat

def wrap (cursor offset count : Nat) :=
  if count ≤ 0 then 0
  else if cursor $offset offset $wrap count then cursor $offset offset $modulo count else cursor $offset offset

def candidate (b : Table) (offset : Nat) :=
  b.slot (wrap (normal b.cursor b.count) offset b.count)

structure Batch where
  table : Table
  ids : List Nat

def scan (b : Table) (limit : Nat) : Batch :=
  let size := min limit b.count
  let cursor := normal b.cursor b.count
  let ids := (List.range (min $bound size)).map (candidate b)
  let next := if size $partial b.count then wrap cursor size b.count else 0
  ⟨{ b with cursor := next }, ids⟩

def run (action : Nat → Nat) (b : Table) : List Nat → Table
  | [] => b
  | id :: rest => run action (if action id = 3 then remove b id else b) rest

def pass (action : Nat → Nat) (b : Table) (limit : Nat) :=
  let batch := scan b limit
  run action batch.table batch.ids

def decision (positions : Nat → PerpsFunding.Position) (status queued : Nat → Nat)
    (now mark bps : Nat) (index : Int) (id : Nat) :=
  let p := positions id
  let net := (p.margin : Int) + PerpsFunding.Projection.pnl p mark +
    PerpsFunding.Projection.pending p index
  (Liquidation.Projection.scan (status id) (queued id) now net
    (Liquidation.Projection.maintenance p.size mark bps)).1

end Projection""")


def check(source: str, model: str):
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if (lean.count("namespace Projection") != 1 or '"' in lean or "/-" in lean or "-/" in lean
            or "\n" + project(source) + "\n" not in lean):
        raise ValueError("review PerpsEngine active position index against ActivePositions.lean")


# check() above checks both admitted loops, the candidate snapshot,
# active-ID lookups, transfer order, interest and funding writes through
# check_position_margin, check_liquidation and check_perps_funding. Keep
# the composition fixed too. Only an action-3 result advances these funds.
PASS_MODEL = MODEL.with_name("LiquidationPass.lean")
PASS = """namespace Projection

def action (m : Terms n) :=
  decision m.position m.status m.queued m.now m.mark m.bps m.index

def candidateResult (m : Terms n) (s : Funds) (i : Nat) :=
  process s.pool (m.position i) m.mark m.index m.bps (m.status i) (m.queued i)
    m.now m.native m.fee

def advance (s : Funds) (p : Position) (r : Liquidation.Result) : Funds :=
  let interest := s.interest - p.size.natAbs
  let owed := s.owed - p.owed + r.owed
  ⟨release r.pool (interest == 0) owed, interest, owed, s.totalOwed - p.owed + r.owed⟩

def plan (m : Terms n) (s : Funds) : List Nat → Plan
  | [] => ⟨s, []⟩
  | i :: ids =>
    match candidateResult m s i with
    | none => plan m s ids
    | some r =>
      let tail := plan m (advance s (m.position i) r) ids
      ⟨tail.funds, ⟨i, r⟩ :: tail.rows⟩

def journal (m : Terms n) (rows : List Receipt) :=
  rows.flatMap fun row =>
    payments m.asset m.vault m.keeper (m.owner row.id) row.result

def selected (m : Terms n) (b : Table) (limit : Nat) (s : Funds) :=
  plan m s (scan b limit).ids

end Projection"""


def check_pass(source: str, model: str):
    check(source, MODEL.read_text())
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    blocks = re.findall(r"^namespace Projection\b.*?^end Projection\b", lean, re.M | re.S)
    routes = re.findall(r"^def name\b.*?(?=^abbrev Roots\b)", lean, re.M | re.S)
    dispatch = '''def name (native : Bool) :=
  if native then "perps.perps_engine.native_lifecycle_tick" else
    "perps.perps_engine.run_liquidation_pass"'''
    if (lean.count("namespace Projection") != 1 or blocks != [PASS]
            or [entry.strip() for entry in routes] != [dispatch]):
        raise ValueError("review both scan loops against LiquidationPass.lean")


if __name__ == "__main__":
    check_pass(CONTRACT.read_text(), PASS_MODEL.read_text())
    print("Perps active slots, inverse index, cursor and both liquidation journals match the Lean projection")
