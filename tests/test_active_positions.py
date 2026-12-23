"""Offline drift controls and perps index checks against a mutable Python list."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_active_positions as proof
from lean_test_support import build_lean_modules


def evaluate(program):
    build_lean_modules("SoraSwap.ActivePositions")
    header = """import SoraSwap.ActivePositions
open SoraSwap.ActivePositions SoraSwap.ActivePositions.Projection
def key (i : Nat) := 7 + i * 3
def make (n : Nat) (cursor : Int) : Table :=
  let b := (List.range n).foldl (fun t i => (append t (key i)).getD t) empty
  { b with cursor := cursor }
def dump (n : Nat) (b : Table) : List Int :=
  [Int.ofNat b.count, b.cursor, Int.ofNat (candidate b 0)] ++
  (List.range (n + 1)).map (fun j => (b.slot j : Int)) ++
  (List.range (n + 1)).map (fun j => b.index (key j))
"""
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", text=True, input=header + program, capture_output=True)
    if result.returncode:
        raise AssertionError(result.stdout[:1800] + result.stderr)
    return json.loads(result.stdout)


def expected(n, cursor, limit, mask):
    # Retain the ID at the cursor rather than deriving its new slot
    # arithmetically. Snapshot from a cyclic list, then mutate by ID.
    original = list(range(7, 7 + 3 * n, 3))
    active = original.copy()
    first = cursor if cursor in range(n) else 0
    order = active[first:] + active[:first]
    ids = order[:limit]
    next_id = order[limit] if limit < n else (active[0] if n else None)
    for position in ids:
        if mask & (1 << original.index(position)):
            removed_slot = active.index(position)
            active[removed_slot] = active[-1]
            active.pop()
            if next_id == position:
                # Keep the displaced ID, wrapping only for tail removal.
                next_id = active[removed_slot % len(active)] if active else None
    cursor = active.index(next_id) if active else 0
    slots = active + [0] * (n + 1 - len(active))
    inverse = [active.index(x) if x in active else -1 for x in original] + [-1]
    return [len(ids), *ids, len(active), cursor, next_id or 0, *slots, *inverse]


class ActivePositions(unittest.TestCase):
    def test_snapshot_and_swap_delete(self):
        rows = evaluate("""
def cases (n : Nat) (cursor : Int) (limit mask : Nat) : List Int :=
  let b := make n cursor
  let action := fun id => if mask.testBit ((id-7)/3) then 3 else id/3 % 3
  let ids := (scan b limit).ids
  [Int.ofNat ids.length] ++ ids.map Int.ofNat ++ dump n (pass action b limit)
#eval (List.range 7).flatMap fun n =>
  (List.range (n+2)).flatMap fun start =>
    (List.range 4).flatMap fun lim =>
      (List.range (2^n)).map (cases n (Int.ofNat start - 1) (lim+1))
""")
        grid = ((n, cursor, limit, mask) for n in range(7) for cursor in range(-1, n + 1)
                for limit in range(1, 5) for mask in range(1 << n))
        for args, result in zip(grid, rows, strict=True):
            self.assertEqual(result, expected(*args), args)

    def test_guards_and_packed_writes(self):
        results = evaluate("""
def packedWrites (i : Nat) : List Nat :=
  let slots : Slots := fun k => if k < packed 2 0 then 91 else if k ≥ packed 3 0 then 93
                       else 7 + 3 * (k - packed 2 0).toNat
  let changed := compact slots 2 i 3
  let out := install changed 2 3 99
  [changed (packed 1 (stride-1)), changed (packed 3 0), out (packed 1 (stride-1)), out (packed 3 0)] ++
    (List.range 4).map (fun j => changed (packed 2 j)) ++ (List.range 4).map (fun j => out (packed 2 j))
def guards : List Int :=
  let b := { empty with count := stride }
  let bs := ([-1,0,999999999,1000000000,1000000001] : List Int).map (fun i =>
    if room i then (1 : Int) else 0)
  bs ++ [if (append b 9).isSome then 1 else 0,
         if (append { b with count := stride-1 } 9).isSome then 1 else 0,
         packed 2 (stride-1), packed 3 0]
def invalid (i : Int) : List Int :=
  let b := make 3 2
  let after := remove {b with index := fun x => if x = key 3 then i else b.index x} (key 3)
  dump 3 after
#eval [guards, (packedWrites 0).map Int.ofNat, (packedWrites 3).map Int.ofNat,
       invalid (-2), invalid (-1), invalid 3, invalid 9, dump 3 (remove (make 3 2) (key 2)),
       dump 3 (remove (make 3 2) (key 0))]
""")
        self.assertEqual(results[0], [0, 1, 1, 0, 0, 0, 1, 2999999999, 3000000000])
        self.assertEqual(results[1], [91, 93, 91, 93, 16, 10, 13, 0, 16, 10, 13, 99])
        self.assertEqual(results[2], [91, 93, 91, 93, 7, 10, 13, 0, 7, 10, 13, 99])
        self.assertEqual(results[3:7], [[3, 2, 13, 7, 10, 13, 0, 0, 1, 2, -1]] * 4)
        self.assertEqual(results[7], [2, 0, 7, 7, 10, 0, 0, 0, 1, -1, -1])
        self.assertEqual(results[8], [2, 0, 13, 13, 10, 0, 0, -1, 1, 0, -1])

    def test_candidate_processing(self):
        # Snapshot [19, 7, 10, 13]. 19 is insolvent but only queued now,
        # 7 liquidates, 10 recovers at the threshold, and 13 is queued.
        result = evaluate("""
def positions (id : Nat) : SoraSwap.PerpsFunding.Position :=
  ⟨100,10000,0,if id == 10 then 10 else 9,0⟩
def status (id : Nat) := if id == 13 then 1 else 3
def queued (id : Nat) := if id == 19 then 9 else 8
def one (now : Nat) : List Int :=
  let act := decision positions status queued now 10000 1000 0
  let b := make 5 4
  (scan b 4).ids.map (fun id => Int.ofNat (act id)) ++ dump 5 (pass act b 4)
#eval [one 9, one 10]
""")
        self.assertEqual(result[0], [0, 3, 2, 1, 4, 3, 16, 19, 10, 13, 16, 0, 0, -1, 1, 2, 3, 0, -1])
        self.assertEqual(result[1], [3, 3, 2, 1, 3, 0, 16, 16, 10, 13, 0, 0, 0, -1, 1, 2, 0, -1, -1])

    def test_source_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for old, new in (
            ("state StateMap<int, int> PerpsPositionActiveSlot", "state StateMap<int, Name> PerpsPositionActiveSlot"),
            ("market_id * 1_000_000_000", "market_id * 1_000_000"),
            ("slot >= 0 && slot <", "slot > 0 && slot <"),
            ("slot < 1_000_000_000", "slot <= 1_000_000_000"),
            ("PerpsPositionActiveSlot[position_id] = slot;", "PerpsPositionActiveSlot[position_id] = 0;"),
            ("PerpsMarketActivePositionCount[market_id] = slot + 1;", "PerpsMarketActivePositionCount[market_id] = slot;"),
            ("if slot < 0 || slot >= count", "if slot < 0 || slot > count"),
            ("PerpsPositionActiveSlot[position_id] = -1;", "PerpsPositionActiveSlot[position_id] = 0;"),
            ("let last_slot = count - 1;", "let last_slot = count + 1;"),
            ("let removed_key = market_slot_key(market_id: market_id, slot: slot);",
             "let removed_key = market_slot_key(market_id: market_id, slot: last_slot);"),
            ("get(key: last_key)", "get(key: removed_key)"),
            ("PerpsActivePositionBySlot[removed_key]", "PerpsActivePositionBySlot[last_key]"),
            ("PerpsPositionActiveSlot[moved_position_id] = slot;", "PerpsPositionActiveSlot[moved_position_id] = 1;"),
            ("PerpsActivePositionBySlot[last_key] = 0;", "PerpsActivePositionBySlot[removed_key] = 0;"),
            ("cursor == last_slot &&", "cursor != last_slot &&"),
            ("cursor >= last_slot", "cursor > last_slot"),
            ("cursor < 0 || cursor >= active_count", "cursor < 0 || cursor > active_count"),
            ("return slot - active_count;", "return slot;"),
            ("if offset >= scan_limit", "if offset > scan_limit"),
            ("if scan_limit < active_count", "if scan_limit <= active_count"),
            ("offset: scan_limit", "offset: limit"),
            ("candidates.try_push(position_id)", "candidates.try_push(market_id)"),
            ("max_items_per_tick <= 4", "max_items_per_tick <= 5"),
            ("PerpsLifecycleMaxItems = 1;", "PerpsLifecycleMaxItems = 5;"),
            ("PerpsNextPositionId = 1;", "PerpsNextPositionId = 0;"),
            ("PerpsMarketActivePositionCount[market_id] = 0;", "PerpsMarketActivePositionCount[market_id] = 1;"),
            ("fn assert_initialized() {", "fn assert_initialized() { PerpsPositionActiveSlot[1] = 9;"),
            ("fn assert_initialized() {", "fn assert_initialized() { remove_active_position(1, 1);"),
            ("append_active_position(market_id: market_id, position_id: position_id);", ""),
            ("remove_active_position(market_id: market_id, position_id: position_id);", ""),
            ("require(max_positions <= 4", "require(max_positions <= 5"),
            ("for position_id in candidates", "for position_id in range(1)"),
            ("limit: PerpsLifecycleMaxItems", "limit: 0"),
        ):
            with self.subTest(source=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new, 1), model)

    def test_projection_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        for old, new in (
            ("slot < stride", "slot ≤ stride"), ("count := i + 1", "count := i + 2"),
            ("store lastKey", "store removedKey"), ("if key = lastKey then 0", "if key = lastKey then 1"),
            ("if j = last then 0", "if j = slot then 0"), ("x = moved then slot", "x = moved then last"),
            ("cursor = last ∧", "cursor ≠ last ∧"), ("position ≥ b.count", "position > b.count"),
            ("cursor + offset - count", "cursor + offset + count"), ("min 4 size", "min 3 size"),
            ("if action id = 3", "if action id = 1"), ("run action batch.table", "run action b"),
            ("(status id) (queued id)", "(queued id) (status id)"),
        ):
            with self.subTest(model=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
