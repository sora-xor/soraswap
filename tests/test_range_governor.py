"""Compare the bounded link walk with independent whole-set interval checks."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_range_governor as proof
from lean_test_support import build_lean_modules


class RangeGovernor(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.RangeGovernor")

    def test_both_directions(self):
        # Every bin has less than one tick above the minimum except the
        # marked bin. Base and quote use deliberately different scales.
        program = """
import SoraSwap.RangeGovernor
open SoraSwap.RangeGovernor
def nextKey (keys : List Int) (x : Int) : Int :=
  keys.foldl (fun y k => if x < k then min y k else y) 200001
def sample (keys : List Int) (a t base quote : Int) (fee due drift cadence : Nat)
    (enabled : Bool) : List Int :=
  let b : Book := ⟨keys, nextKey keys, nextKey (keys.map (-·)),
    ⟨fun k => if k = base then 103 else 102, 3, some 26⟩,
    ⟨fun k => if k = quote then 8 else 7, 7, none⟩⟩
  let out := Projection.run ⟨enabled, cadence, 9, t, drift⟩ 50 ⟨b, a, fee, due, 12, 5⟩
  [out.active, out.fee, out.due, out.lastSlot, out.action]
#eval ["""
        cases, answers = [], []
        for keys, a, t in (([-4, 0, 2, 5], 2, -4), ([-4, 0, 2, 5], -4, 5),
                           ([-4, 0, 5], 1, -4), ([-4, 0, 5], 0, 4),
                           (list(range(64)), 0, 63), (list(range(64)), 63, 0)):
            for base, quote, fee, due, drift, cadence, enabled in (
                    (a, a, 12, 50, 1, 4, True), (t, t, 9, 0, 1, 0, True),
                    (a, t, 8, 2, 1, 1, True), (t, a, 12, 0, 1, 3, True),
                    (t, t, 11, 0, abs(a-t), 4, True), (a, a, 12, 51, 1, 1, True),
                    (t, a, 11, 0, 0, 2, True), (t, t, 11, 49, 1, 1, False)):
                cases.append(f"sample {keys} ({a}) ({t}) ({base}) ({quote}) {fee} {due} "
                             f"{drift} {cadence} {str(enabled).lower()}")
                if not enabled or due > 50:
                    answers.append([a, fee, due, 12, 5])
                    continue
                attempt = 0 < drift < abs(a-t)
                blocked = t not in keys or any((t < k <= a and k == quote) or
                                               (a <= k < t and k == base) for k in keys)
                move = attempt and not blocked
                action = int(fee > 9) + 2 * int(move) + 4 * int(attempt and blocked)
                answers.append([t if move else a, min(fee, 9), 50 + cadence, 50, action])
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                             cwd=ROOT / "formal", input=program + ",\n".join(cases) + "]\n",
                             text=True, capture_output=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertEqual(json.loads(run.stdout), answers)

    def test_corrupt_link_is_rejected_before_reserve_or_boundary(self):
        program = """
import SoraSwap.RangeGovernor
open SoraSwap.RangeGovernor.Projection
example : checkedScan (fun x => x) (fun _ => true) 4 64 1 = none := by decide
example : checkedScan (fun x => x - 1) (fun _ => false) 0 64 5 = none := by decide
example : checkedScan (fun x => min (x + 1) 4) (fun _ => false) 4 64 0 = none := by decide
example : checkedScan (fun x => min (x + 1) 4) (fun k => k == 4) 4 64 0 = some false := by decide
example : checkedScan (fun x => x + 1) (fun _ => false) 4 64 0 = some true := by decide
"""
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                             cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    def test_source_correspondence(self):
        source, model = proof.POOL.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for name, old, new in (
                ("governor_move_allowed", "!BinPrice.contains", "BinPrice.contains"),
                ("governor_move_allowed", "range(64)", "range(63)"),
                ("governor_move_allowed", "1 - down", "down"),
                ("governor_move_allowed", "cursor > ActiveBin", "cursor >= ActiveBin"),
                ("governor_move_allowed", "cursor < ActiveBin", "cursor <= ActiveBin"),
                ("governor_move_allowed", "MinReserveQuote", "MinReserveBase"),
                ("governor_move_allowed", "QuoteAsset", "BaseAsset"),
                ("governor_move_allowed", "bin_reserve_base_value", "bin_reserve_quote_value"),
                ("adjacent_bin", "NextIndexedBin", "PreviousIndexedBin"),
                ("available_output", "reserve - minimum", "reserve + minimum"),
                ("native_range_governor_tick", "authorize(Admin)", "authorize(anyone)"),
                ("native_range_governor_tick", "authorize(Admin)", "authorize(Admin) requires(false)"),
                ("native_range_governor_tick", "current_slot <", "current_slot <="),
                ("native_range_governor_tick", "action + 4", "action + 2"),
                ("native_range_governor_tick", "action = 1", "action = 0"),
                ("native_range_governor_tick", "drift >", "drift >="),
                ("native_range_governor_tick", "current_slot +", "current_slot -")):
            with self.subTest(name=name, old=old):
                start = source.index("fn " + name + "(")
                changed = source[:start] + source[start:].replace(old, new, 1)
                self.assertNotEqual(changed, source)
                with self.assertRaises(ValueError):
                    proof.check(changed, model)

    def test_model_correspondence(self):
        source, model = proof.POOL.read_text(), proof.MODEL.read_text()
        for old, new in (("next ≤ x", "next < x"), ("a 64 t", "a 63 t"), ("pays b.base", "pays b.quote"),
                         ("move then 2", "move then 4"), ("now + c.cadence", "now")):
            with self.subTest(old=old), self.assertRaises(ValueError):
                proof.check(source, model.replace(old, new, 1))
