# SPDX-License-Identifier: Apache-2.0
"""TWAMM slot projection against an independent registry of live orders."""
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_twamm_slots as proof
from lean_test_support import build_lean_modules

PLACE, CANCEL, STALE, FILL = range(4)
ABSENT = 255
IDS = 112


def history():
    # Five numbers encode action, ID (or slot), caller (or exhausted
    # flag or skips), maximum skips and surrounding transaction success.
    yield PLACE, 0, 1, 0, 0
    for x in range(64):
        yield PLACE, x, x % 5, 0, 1
    yield PLACE, 70, 6, 0, 1        # full
    yield CANCEL, 9, 0, 0, 1        # wrong owner
    yield CANCEL, 9, 4, 0, 0        # later send failed
    yield CANCEL, 9, 4, 0, 1
    yield STALE, 2, 8, 8, 1
    yield STALE, 2, 9, 8, 1
    yield PLACE, 70, 6, 0, 1        # lowest slot 3 before 10
    yield CANCEL, 2, 2, 0, 1        # stale inverse points to order 70
    yield STALE, 2, 20, 1, 1
    yield PLACE, 2, 2, 0, 1
    yield PLACE, 71, 3, 0, 1
    yield FILL, 64, 0, 0, 1
    yield FILL, 64, 1, 0, 0
    yield FILL, 64, 1, 0, 1
    yield FILL, 64, 1, 0, 1
    yield PLACE, 72, 4, 0, 1
    yield FILL, 0, 1, 0, 1
    yield FILL, 65, 1, 0, 1
    rng = random.Random(2697)
    for _ in range(150):
        kind = rng.randrange(4)
        key = rng.randrange(1, 65) if kind == FILL else rng.randrange(IDS)
        arg = rng.randrange(2) if kind == FILL else rng.randrange(6)
        yield kind, key, arg, rng.randrange(6), int(rng.random() > .15)
    for slot in range(1, 65):
        yield FILL, slot, 1, 0, 1
    yield PLACE, 9, 4, 0, 1         # draining never unregisters a name


def oracle(events):
    owner, assigned, last, status = {}, {}, {}, {}
    live = {}
    for kind, key, arg, maximum, success in events:
        free = sorted(set(range(1, 65)) - live.keys())
        if kind == PLACE:
            accepted = bool(free) and key not in owner
            if accepted and success:
                slot = free[0]
                live[slot] = last[slot] = key
                owner[key], assigned[key], status[key] = arg, slot, 1
        else:
            order = live.get(key) if kind == FILL else key
            accepted = (order in live.values() and (
                kind == FILL or kind == CANCEL and owner[order] == arg or kind == STALE and arg > maximum
            ))
            if accepted and success and (kind != FILL or arg):
                del live[assigned[order]]
                status[order] = {CANCEL: 4, STALE: 5, FILL: 3}[kind]
        free = sorted(set(range(1, 65)) - live.keys())
        row = [int(accepted), len(live), free[0] if free else 0]
        for slot in range(66):
            row.extend([int(slot in live), last.get(slot, ABSENT), live.get(slot, ABSENT)])
        for x in range(IDS):
            row.extend([owner.get(x, ABSENT), assigned.get(x, 0), status.get(x, 0)])
        yield row


def evaluate(code):
    build_lean_modules("SoraSwap.TwammSlots")
    program = """import Lean
import SoraSwap.TwammSlots
open Lean SoraSwap.TwammSlots.Projection
""" + code
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", text=True, input=program, capture_output=True)
    if result.returncode:
        raise AssertionError(result.stdout[:1200] + result.stderr)
    return json.loads(result.stdout)


class TwammSlots(unittest.TestCase):
    def test_history(self):
        events = list(history())
        rows = evaluate(f"""
def trace : Except String (List (List Nat)) :=
  Json.parse "{json.dumps(events, separators=(',', ':'))}" >>= fromJson?
def observe (b : Book) (accepted : Bool) :=
  [if accepted then 1 else 0, b.count, vacancy b] ++
  ((List.range 66).flatMap fun j => [if b.occupied j then 1 else 0,
    (b.bySlot j).getD {ABSENT}, (lookup b j).getD {ABSENT}]) ++
  ((List.range {IDS}).flatMap fun x => [(b.owner x).getD {ABSENT}, b.slot x, b.status x])
def replay (b : Book) : List (List Nat) → List (List Nat)
  | [kind, key, arg, maximum, success] :: rest =>
    let a : Action := match kind with
      | 0 => .place key arg
      | 1 => .cancel key arg
      | 2 => .stale key arg maximum
      | _ => .fill key (arg == 1)
    let next := commit b a (success == 1)
    observe next (step b a).isSome :: replay next rest
  | _ => []
#eval IO.println (toJson (replay empty (trace.toOption.getD []))).compress
""")
        for at, (event, expected, got) in enumerate(zip(events, oracle(events), rows, strict=True)):
            self.assertEqual(expected, got, (at, event))

    def test_bare_release(self):
        # The private helper alone cannot check stale identity after reuse.
        # Public close and native dispatch use different guards to avoid it.
        values = evaluate("""
def corrupt (i count : Nat) (used : Bool) : Book :=
  {empty with count := count, slot := fun _ => i, occupied := fun _ => used}
def sample : List Nat :=
  let a := commit empty (.place 2 7) true
  let b := commit a (.cancel 2 7) true
  let c := commit b (.place 3 8) true
  let bad := [corrupt 0 1 true, corrupt 65 1 true, corrupt 1 1 false, corrupt 1 0 true]
  [b.count, (b.bySlot 1).getD 99, b.slot 2, (lookup b 1).getD 99,
   c.slot 2, c.slot 3, (lookup c 1).getD 99, (release c 2).isSome.toNat,
   (step c (.cancel 2 7)).isSome.toNat, (step c (.stale 2 9 1)).isSome.toNat,
   (commit c (.fill 1 true) true).status 3, (allocate (corrupt 1 2 true) 4).isSome.toNat] ++
    bad.map (fun x => (release x 4).isSome.toNat)
#eval sample
""")
        self.assertEqual(values, [0, 2, 1, 99, 1, 1, 3, 1, 0, 0, 3, 0, 0, 0, 0, 0])

    def test_source_and_projection_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for old, new in (
            ("state StateMap<Name, int> TwammOrderSlot", "state StateMap<int, int> TwammOrderSlot"),
            ("TwammActiveOrderCount = 0;", "TwammActiveOrderCount = 1;"),
            ("TwammActiveOrderCount < 64", "TwammActiveOrderCount <= 64"),
            ("range(64) invariant(chosen", "range(63) invariant(chosen"),
            ("TwammSlotOccupied.get(offset + 1)", "TwammSlotOccupied.get(offset)"),
            ("chosen = offset + 1;", "chosen = offset;"),
            ("require(chosen > 0,", "require(chosen >= 0,"),
            ("TwammSlotOccupied[chosen] = 1;", "TwammSlotOccupied[chosen] = 0;"),
            ("TwammOrderBySlot[chosen] = order_id;", "TwammOrderBySlot[1] = order_id;"),
            ("TwammOrderSlot[order_id] = chosen;", "TwammOrderSlot[order_id] = 0;"),
            ("TwammActiveOrderCount + 1", "TwammActiveOrderCount - 1"),
            ("TwammOrderSlot.get(order_id).unwrap_or(0)", "TwammOrderSlot.get(order_id).unwrap_or(1)"),
            ("slot >= 1 && slot <= 64", "slot > 1 && slot <= 64"),
            ("slot >= 1 && slot <= 64", "slot >= 1 && slot <= 65"),
            ("TwammSlotOccupied.get(slot).unwrap_or(0) == 1", "TwammSlotOccupied.get(slot).unwrap_or(0) == 0"),
            ("TwammActiveOrderCount > 0", "TwammActiveOrderCount >= 0"),
            ("TwammSlotOccupied[slot] = 0;", "TwammSlotOccupied[slot] = 1;"),
            ("TwammActiveOrderCount - 1", "TwammActiveOrderCount + 1"),
            ("!TwammOrderOwner.contains(order_id)", "TwammOrderOwner.contains(order_id)"),
            ("allocate_slot(order_id: order_id);", ""),
            ("TwammOrderOwner[order_id] = context::authority();", "TwammOrderOwner[order_id] = HookManagerOwner;"),
            ("TwammOrderStatus[order_id] = 1;", "TwammOrderStatus[order_id] = 4;"),
            ("TwammOrderStatus.get(order_id).unwrap_or(0) == 1", "TwammOrderStatus.get(order_id).unwrap_or(0) == 3"),
            ("order_id: order_id, status: 4", "order_id: order_id, status: 5"),
            ("order_id: order_id, status: 5", "order_id: order_id, status: 4"),
            ("> TwammMaxConsecutiveSkips", ">= TwammMaxConsecutiveSkips"),
            ("if remaining == zero_quantity()", "if remaining > zero_quantity()"),
            ("release_slot(order_id: order_id);", ""),
            ("TwammOrderStatus[order_id] = 3;", "TwammOrderStatus[order_id] = 1;"),
            ("TwammOrderBySlot\n                    .get(slot)", "TwammOrderBySlot.get(first)"),
            ("fn release_slot(Name order_id) {", "kotoage fn release_slot(Name order_id) authorize(anyone) {"),
            ("fn assert_order_exists(Name order_id) {", "fn assert_order_exists(Name order_id) { release_slot(order_id);"),
            ("fn assert_order_exists(Name order_id) {", "fn assert_order_exists(Name order_id) { cancel_twamm(order_id);"),
        ):
            with self.subTest(source=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new, 1), model)
        for old, new in (
            ("List.range' 1 capacity", "List.range' 0 capacity"),
            ("if b.occupied i then b.bySlot i", "if true then b.bySlot i"),
            ("slots.find?", "slots.reverse.find?"),
            ("!b.occupied i", "b.occupied i"),
            ("then i else b.slot x", "then 1 else b.slot x"),
            ("if b.count < capacity", "if b.count ≤ capacity"),
            ("then false else b.occupied j", "then true else b.occupied j"),
            ("b.count - 1", "b.count + 1"),
            ("if b.owner id = none", "if b.owner id ≠ none"),
            ("if b.status id = 1 then retire", "if b.status id ≥ 1 then retire"),
            ("skips > maximum", "skips ≥ maximum"),
            ("then retire b id 3", "then retire b id 5"),
            ("if exhausted", "if !exhausted"),
            ("if success", "if !success"),
        ):
            with self.subTest(model=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
