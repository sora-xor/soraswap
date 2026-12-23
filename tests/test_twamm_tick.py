# SPDX-License-Identifier: Apache-2.0
"""Compare the pure Lean selection with the hook's forward, mutable scan."""
import itertools
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_twamm_tick as proof
from lean_test_support import build_lean_modules


def expected(layout, first, limit, now, mode):
    occupied = {}
    for slot in range(1, 65):
        if (layout == 1 and slot in (1, 2, 18, 63, 64)) or layout in (2, 3):
            occupied[slot] = 100 + slot
    if mode >= 2 or now < 12:
        return [10, first, 77]
    live = len(occupied)
    cursor, seen, handled, executed = first, 0, 0, 0
    actions = []
    for offset in range(64):
        if handled >= limit or seen >= live:
            break
        pos = (first + offset - 1) % 64 + 1
        if pos not in occupied:
            continue
        ticket = occupied[pos]
        seen += 1
        if layout != 2 and ticket % 5 == 0:  # first due at 13, after the missed tick
            continue
        routable = layout == 2 or ticket % 3 != 0
        suspect = layout != 2 and ticket % 7 == 0
        alone = routable and suspect
        if alone and handled:
            break
        if not routable:
            actions.extend([ticket, 0, int(suspect)])
        elif now > 12:
            actions.extend([ticket, 1, 1])
        elif mode == 1:
            break
        elif ticket % 2 == 0:  # quote is one below minimum
            actions.extend([ticket, 2, 0])
        else:
            actions.extend([ticket, 3, 0])
            del occupied[pos]  # final fill
            executed += 1
        handled += 1
        cursor = pos % 64 + 1
        if alone:
            break
    return [now, cursor, executed] + actions


class Tick(unittest.TestCase):
    def test_scan(self):
        build_lean_modules("SoraSwap.TwammTick")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", capture_output=True, text=True, input="""
import SoraSwap.TwammTick
open SoraSwap.Twamm SoraSwap.TwammTick.Projection

def sample (layout first limit now mode : Nat) : List Nat :=
  let occupied := fun j => layout ≥ 2 || (layout == 1 && [1,2,18,63,64].contains j)
  let order := fun id => Order.mk 2 10 10 5 (if layout != 2 && id%5 == 0 then 13 else 12) 2 1 1 1
  let state := fun id => { initial (order id) with suspect := layout != 2 && id%7 == 0 }
  let b : Book :=
    { initialized := mode != 2, withdrawal := mode == 3, enabled := mode != 4
      last := 10, cadence := 2, first, most := limit
      live := (List.range' 1 64).countP occupied
      slot := fun j => if occupied j then some (100+j) else none
      order, state, minimum := fun id => if layout != 2 && id%3 == 0 then 11 else 10
      venue := mode != 1
      quoted := fun id => 4 + id%2 }
  let (height, next, total) := report b now 77
  [height,next,total] ++ (batch b now).flatMap fun p =>
    let code := match action b now p.id with
      | .small => 0 | .mark => 1 | .miss => 2 | .swap => 3
    [p.id, code, if code != 3 && (skipped b now p.id).suspect then 1 else 0]

#eval (List.range 4).flatMap fun layout =>
  [1,2,5,12,18,62,63,64].flatMap fun first =>
    [1,2,7,64].flatMap fun limit =>
      [11,12,13].flatMap fun now =>
        (List.range 5).map (sample layout first limit now)
""")
        self.assertEqual(result.returncode, 0, result.stdout[:1600] + result.stderr)
        grid = itertools.product(range(4), [1, 2, 5, 12, 18, 62, 63, 64],
                                 [1, 2, 7, 64], [11, 12, 13], range(5))
        for args, actual in zip(grid, json.loads(result.stdout), strict=True):
            self.assertEqual(actual, expected(*args), args)

    def test_source_binding(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        mutations = (
            ("native_twamm_tick() authorize(AssetOps)", "native_twamm_tick() authorize(anyone)"),
            ("TwammTriggerEnabled == 0", "TwammTriggerEnabled == 1"),
            ("max_orders_per_tick <= 16", "max_orders_per_tick <= 17"),
            ("cadence_slots > 0", "cadence_slots >= 0"),
            ("let due_slot = TwammLastTickSlot +", "let due_slot = TwammLastTickSlot -"),
            ("current_slot < due_slot", "current_slot <= due_slot"),
            ("current_slot > due_slot", "current_slot >= due_slot"),
            ("live == 0", "live < 0"),
            ("for offset in range(64) invariant(executed", "for offset in range(63) invariant(executed"),
            ("handled <= offset && handled <= 64", "handled <= offset && handled <= 65"),
            ("handled >= most", "handled > most"),
            ("(first - 1 + offset)", "(first + offset)"),
            ("TwammSlotOccupied.get(slot).unwrap_or(0) == 1 {", "TwammSlotOccupied.get(slot).unwrap_or(0) == 0 {"),
            ("due_slot >= TwammOrderNextSlot", "current_slot >= TwammOrderNextSlot"),
            ("amount_in >= twamm_min_slice", "amount_in > twamm_min_slice"),
            ("routable && TwammOrderSuspect", "routable || TwammOrderSuspect"),
            ("alone && handled > 0", "alone && handled > 1"),
            ("if !routable", "if routable"),
            ("else if marking", "else if !marking"),
            ("TwammOrderSuspect[order_id] = 1", "TwammOrderSuspect[order_id] = 0"),
            ("venue == 2", "venue == 1"),
            ("handled = handled + 1", "handled = handled + 2"),
            ("cursor = slot % 64 + 1", "cursor = first % 64 + 1"),
            ("if alone {", "if !alone {"),
            ("seen >= live", "seen > live"),
            ("TwammLastTickProcessed = executed", "TwammLastTickProcessed = handled"),
            ("TwammNextSlotCursor = cursor", "TwammNextSlotCursor = first"),
            ("config.5 == 0", "config.5 == 1"),
            ("return TwammMinSliceBase;", "return TwammMinSliceQuote;"),
            ("quoted < min_out", "quoted <= min_out"),
            ("TwammOrderSkipStreak.get(order_id).unwrap_or(0) + 1",
             "TwammOrderSkipStreak.get(order_id).unwrap_or(0) + 2"),
            ("TwammOrderSuspect[order_id] = 1;", "TwammOrderSuspect[order_id] = 1; TwammLastTickSlot = 0;"),
        )
        for old, new in mutations:
            with self.subTest(fragment=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new, 1), model)

    def test_model_binding(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        for fragment in ("b.enabled", "live+1", "alone b id && !fresh", "decide (due b < now)",
                         "b.quoted id <", "p.slot % 64", "previous)", "Pick where"):
            with self.subTest(fragment=fragment):
                self.assertIn(fragment, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(fragment, "changed", 1))
