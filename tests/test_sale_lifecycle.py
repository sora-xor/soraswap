# SPDX-License-Identifier: Apache-2.0
"""Exercise the Lean sale lifecycle against an independent mutable sale list."""
import itertools
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_sale_lifecycle as proof
from lean_test_support import build_lean_modules


def evaluate(program):
    build_lean_modules("SoraSwap.SaleLifecycle")
    header = """import SoraSwap.SaleLifecycle
open SoraSwap.SaleLifecycle.Projection SoraSwap
def terms (mask : Nat) : Terms :=
  ⟨fun i => if mask.testBit (i-1) then 10 else 90, fun _ => 2, fun _ => 3, 9, fun i => i+7⟩
def initBook (n cursor : Nat) : Book :=
  let sale := fun i =>
    let q := 1+i%3
    { Launchpad.initial 10 5 with book := [⟨q,10,0,0⟩], raised := q, sold := 10 }
  let admitted := (List.range' 1 n).foldl (fun b id => addSale b id (sale id)) empty
  { admitted with cursor := cursor }
def dump (n : Nat) (b : Book) (processed : Nat) :=
  [b.cursor, processed, b.table.count] ++
    ((List.range' 1 b.table.count).map b.table.slot) ++
    ((List.range' 1 n).flatMap fun i =>
      let s := b.sale i
      let phase := match s.phase with
        | .collecting => 0 | .refundable => 1 | .ready d => d | .seeded => 2
      [b.table.index i, phase, Launchpad.cash s, Launchpad.stock s])
def sample (n cursor limit mask : Nat) : List Nat :=
  let (b, k) := tick (terms mask) 10 limit (initBook n cursor)
  dump n b k
"""
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            input=header + program, capture_output=True, text=True, cwd=ROOT / "formal")
    if result.returncode:
        raise AssertionError(result.stdout[:1600] + result.stderr)
    return json.loads(result.stdout)


def expected(n, cursor, limit, mask):
    sales = list(range(1, n+1))
    phases = [0] * (n+1)
    handled = 0
    for _ in range(64):
        if handled < limit and sales:
            if not 1 <= cursor <= len(sales):
                cursor = 1
            i = sales[cursor-1]
            if mask & 1 << (i-1):
                phases[i] = 19 if 1+i%3 >= 2 else 1
                sales[cursor-1] = sales[-1]
                sales.pop()
            else:
                cursor += 1
            handled += 1
    if cursor > len(sales):
        cursor = 1
    rows = [[sales.index(i)+1 if i in sales else 0, phases[i], 1+i%3, 15] for i in range(1, n+1)]
    return [cursor, handled, len(sales), *sales, *itertools.chain.from_iterable(rows)]


class Lifecycle(unittest.TestCase):
    def test_scans(self):
        rows = evaluate("""
#eval (List.range 6).flatMap fun n =>
  (List.range (n+2)).flatMap fun cursor =>
    [1,3,64].flatMap fun limit =>
      (List.range (2^n)).map (sample n cursor limit)
""")
        grid = ((n, c, k, mask) for n in range(6) for c in range(n+2)
                for k in [1, 3, 64] for mask in range(1 << n))
        for args, row in zip(grid, rows, strict=True):
            self.assertEqual(row, expected(*args), args)

    def test_repeated_visits_and_second_tick(self):
        first, second = evaluate("""
def pair : List (List Nat) :=
  let c := terms (2^31 - 1)
  let (b, k) := tick c 10 64 (initBook 64 32)
  let (t, m) := tick c 11 64 b
  [dump 64 b k, dump 64 t m]
#eval pair
""")
        self.assertEqual(first, expected(64, 32, 64, 2**31-1))
        self.assertTrue(set(first[3:3+first[2]]) & set(range(1, 32)))
        self.assertEqual(sorted(second[3:3+second[2]]), list(range(32, 65)))
        for i in range(1, 32):
            row = 3 + second[2] + 4*(i-1)
            self.assertEqual(second[row], 0)
            self.assertEqual(second[row+1], (19 if i <= 16 else 20) if i % 3 else 1)

    def test_release_and_trigger_guards(self):
        rows = evaluate("""
def gates : List Bool :=
  let b := initBook 2 1
  let c := terms 3
  let done := (request c 9 8 1 true b).getD b
  [(request c 9 7 1 true b).isSome, (request c 9 8 1 true b).isSome,
   (request c 9 8 1 false b).isSome, (request c 10 99 1 false b).isSome,
   (request c 10 99 1 false done).isSome,
   (run c 10 1 2 0 true true b).isSome, (run c 10 1 2 11 true true b).isSome,
   (run c 10 1 2 10 true true b).isSome, (run c 10 1 2 10 false true b).isSome,
   (run c 10 1 2 10 true false b).isSome]
#eval gates
""")
        self.assertEqual(rows, [False, True, False, True, False, True, False, True, False, False])

    def test_full_book_releases_and_reuses_only_the_slot(self):
        closed, reused, replay = evaluate("""
def tableView (b : Book) : List Nat :=
  [b.table.count] ++ (List.range' 1 64).map b.table.slot ++ (List.range' 1 65).map b.table.index
def reuse : List (List Nat) :=
  let b := initBook 64 17
  let c := terms 0
  let done := (request c 9 24 17 true b).getD b
  let next := addSale done 65 (Launchpad.initial 10 2)
  [tableView done, tableView next,
   [(request c 10 24 17 true next).isSome.toNat, Launchpad.cash (next.sale 17),
    Launchpad.stock (next.sale 17), Launchpad.cash (next.sale 65), Launchpad.stock (next.sale 65)]]
#eval reuse
""")
        slots = list(range(1, 65))
        slots[16] = slots.pop()

        def view():
            indices = [slots.index(i) + 1 if i in slots else 0 for i in range(1, 66)]
            return [len(slots), *slots, *([0] * (64 - len(slots))), *indices]

        self.assertEqual(closed, view())
        slots.append(65)
        self.assertEqual(reused, view())
        self.assertEqual(replay, [0, 3, 15, 0, 12])

    def test_drift_controls(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for old, new in (
            ("NextSaleIndex <= 64", "NextSaleIndex >= 64"),
            ("next_raised <= HardCap", "next_raised >= HardCap"),
            ("block_height() < ClaimStartSlot", "block_height() <= ClaimStartSlot"),
            ("DEFAULT_SEED_GRACE_SLOTS = 3600", "DEFAULT_SEED_GRACE_SLOTS = 0"),
            ("MAX_SEED_GRACE_SLOTS = 1000000", "MAX_SEED_GRACE_SLOTS = 1000001"),
            ("int cadence_slots,\n        int max_items_per_tick,",
             "int max_items_per_tick,\n        int cadence_slots,"),
            ("native_lifecycle_tick() authorize", "native_lifecycle_tick(int extra) authorize"),
            ("sale_due(Name sale) -> bool", "sale_due(Name sale) -> int"),
            ("quantity claim_inventory_amount,", "quantity claim_inventory_amount, int extra,"),
            ("close_sale(Name sale) authorize(Entry)", "close_sale(Name sale) authorize(anyone)"),
            ("close_due_sale(Name sale) authorize(anyone)", "close_due_sale(Name sale) authorize(Admin)"),
            ("require(sale_due(sale: sale)", "require(!sale_due(sale: sale)"),
            ("block_height() >= ClaimStartSlot", "block_height() > ClaimStartSlot"),
            ("block_height() > SeedDeadlineSlot", "block_height() >= SeedDeadlineSlot"),
            ("sale).unwrap_or(0) == 0, SaleFactoryError::SaleClosed", "sale).unwrap_or(0) == 1, SaleFactoryError::SaleClosed"),
            (">= SoftCap.get", "> SoftCap.get"),
            ("Successful[sale] = 1", "Successful[sale] = 0"),
            ("+ SeedGraceSlots", "- SeedGraceSlots"),
            ("SaleIndex.remove(sale)", "SaleIndex.get(sale)"),
            ("SaleByIndex.remove(last)", "SaleByIndex.remove(slot)"),
            ("if slot != last", "if slot == last"),
            ("SaleIndex[moved] = slot", "SaleIndex[moved] = last"),
            ("NextSaleIndex = last", "NextSaleIndex = last + 1"),
            ("max_items_per_tick <= 16", "max_items_per_tick <= 17"),
            ("current_slot < LaunchLifecycleNextSlot", "current_slot <= LaunchLifecycleNextSlot"),
            ("for _step in range(64)", "for _step in range(63)"),
            ("processed < LaunchLifecycleMaxItems", "processed <= LaunchLifecycleMaxItems"),
            ("cursor < 1 || cursor >= NextSaleIndex", "cursor < 1 || cursor > NextSaleIndex"),
            ("SaleByIndex.get(cursor)", "SaleByIndex.get(1)"),
            ("if sale_due(sale: sale)", "if !sale_due(sale: sale)"),
            ("cursor = cursor + 1", "cursor = cursor + 2"),
            ("processed = processed + 1", "processed = processed + 2"),
            ("LaunchLifecycleLastProcessed = processed", "LaunchLifecycleLastProcessed = 0"),
            ("current_slot + LaunchLifecycleCadenceSlots", "current_slot - LaunchLifecycleCadenceSlots"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new), model)
        for term in ("min 64 limit", "if x = id then next", "erase b.table i", "c.start id ≤ now", "now+cadence",
                     "c.soft id ≤", "active &&", "b.cursor", "b.table.index id ≠ 0"):
            with self.subTest(term=term):
                self.assertIn(term, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(term, "changed", 1))
