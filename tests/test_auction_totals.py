"""Exercise the bounded row and physical price scans over synthetic tables."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_auction_totals as proof
from lean_test_support import build_lean_modules
from test_auction_close import outcome, samples, to_lean


def lean(program):
    build_lean_modules("SoraSwap.AuctionTotals")
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=ROOT / "formal", text=True, capture_output=True, input="""
import SoraSwap.AuctionTotals
open SoraSwap SoraSwap.AuctionSettlement SoraSwap.AuctionScan
open SoraSwap.AuctionClose.Projection SoraSwap.AuctionTotals.Projection
""" + program)
    if run.returncode:
        raise AssertionError(run.stdout + run.stderr)
    return run.stdout


class AuctionTotals(unittest.TestCase):
    def test_physical_nested_scan_against_exact_fraction_oracle(self):
        cases = list(samples())
        # Two noncontiguous winners, a tied midpoint with different totals,
        # mixed scales, no orders, cancellations and the full 64 by 64 bounds.
        observed = json.loads(lean("""
def inputTable (xs : List Slot) : Table where
  first := some 31
  name i := if 31 ≤ i ∧ i < 31 + xs.length then some (53 + (i-31)*7) else none
  hasOwner k := k ≥ 53
  storedEpoch k := if k ≥ 53 then some 5 else none
  slot k := (xs[(k-53)/7]?).getD ⟨false,0,0,0⟩

def fields (e : Epoch) := [e.status, e.tick, e.matched, e.bids, e.asks]

def observe (g : Grid) (xs : List Slot) (native : Bool) (status now : Nat) : List Nat :=
  let t := inputTable xs
  let stop := 31 + xs.length
  let direct := ((clearing t 5 stop g).map fields).getD []
  let live := xs.countP (fun o => o.status == 1)
  let event := match invoke t 5 stop live g native status 12 now with
    | none => [0]
    | some a => [1, a.disable.toNat] ++ match a.write with
      | none => [0]
      | some (w, time) => [1, time] ++ fields w
  direct ++ event
#eval [""" + ",\n".join(to_lean(*case) for case in cases) + "]\n"))
        for case, actual in zip(cases, observed, strict=True):
            with self.subTest(case=case):
                reference = outcome(*case)
                # The existing oracle returns two copies of the winning
                # fields followed by the action and aggregate/order payments.
                action_end = len(reference) - 4 - 2 * len(case[1])
                self.assertEqual(actual, reference[5:action_end])

    def test_guards_read_order_midpoint_recheck_and_tombstones(self):
        lean("""
deriving instance DecidableEq for Totals, Epoch, Action
def g : Grid := ⟨300000,500000,100000,none,none⟩
def sample : Table where
  first := some 7
  name j := if j = 7 then some 10 else if j = 8 then some 20 else none
  hasOwner _ := true
  storedEpoch _ := some 9
  slot k := if k = 10 then ⟨true,2,500000,1⟩ else ⟨false,4,300000,1⟩
def gap := {sample with name := fun j => if j = 8 then none else sample.name j}
def ownerMissing := {sample with hasOwner := fun k => k != 10}
def epochMissing := {sample with storedEpoch := fun k => if k = 10 then none else some 9}
def otherEpoch := {sample with storedEpoch := fun k => some (if k = 10 then 11 else 9)}
def inactive := {ownerMissing with slot := fun k =>
  if k = 10 then {(sample.slot k) with status := 2} else sample.slot k}
def noFirst := {sample with first := none}
def atLow := blank g 300000
def due (t : Table) (active : Nat) := invoke t 9 9 active g true 1 12 12

-- Agreement only on the three grid prices suffices even for a malformed table.
def boundedRead (t : Table) (x : Nat) :=
  if 300000 ≤ x ∧ x ≤ 500000 then totals t 9 9 (blank g x) else none
example (t : Table) :
    (sweep (boundedRead t) g 64 g.lower ⟨0,0,0,0,0,0⟩).bind (finish (boundedRead t) g) =
      clearing t 9 9 g := by
  apply AuctionTotals.substitute_totals (by unfold legal; decide)
  intro k h
  change k < 3 at h
  unfold boundedRead
  rw [ite_eq_left (by simp only [Clearing.price,g]; omega)]

example : totals sample 9 9 atLow = some ⟨4,4,4⟩ := by decide +kernel
example : totals sample 9 9 (blank g 400000) = some ⟨3,3,3⟩ := by decide +kernel
example : totals gap 9 9 atLow = none := by decide +kernel
example : totals gap 9 8 atLow = some ⟨4,0,0⟩ := by decide +kernel
example : totals ownerMissing 9 9 atLow = none := by decide +kernel
example : totals epochMissing 9 9 atLow = none := by decide +kernel
example : totals otherEpoch 9 9 atLow = some ⟨0,4,0⟩ := by decide +kernel
example : totals inactive 9 9 atLow = some ⟨0,4,0⟩ := by decide +kernel
example : due sample 2 = some ⟨some (⟨2,300000,4,4,4,none,none⟩,12),true⟩ := by decide +kernel
example : due gap 2 = none := by decide +kernel
example : due noFirst 2 = none := by decide +kernel
example : due noFirst 0 = some ⟨some (blank g 0,12),true⟩ := by decide +kernel
example : invoke gap 9 9 2 g true 1 12 11 = some ⟨none,false⟩ := by decide +kernel
example : invoke gap 9 9 2 g true 2 12 12 = some ⟨none,true⟩ := by decide +kernel
example : invoke gap 9 9 2 g false 1 12 11 = none := by decide +kernel

-- A positive midpoint distance requires an actual recomputation.
def w : Record := ⟨300000,500000,4,1,5,4⟩
example : finish (fun _ => none) g w = none := by decide +kernel
example : finish (fun _ => some ⟨4,6,4⟩) g w =
    some ⟨2,300000,4,5,4,none,none⟩ := by decide +kernel
example : finish (fun _ => some ⟨4,5,4⟩) g w =
    some ⟨2,400000,4,4,5,none,none⟩ := by decide +kernel
example : finish (fun _ => none) g {w with last := 400000} =
    some ⟨2,300000,4,5,4,none,none⟩ := by decide +kernel
""")

    def test_slot_63_required_slot_64_excluded(self):
        observed = json.loads(lean("""
def probe (bad : Nat) : List Nat :=
  let t : Table := ⟨some 37, fun j => if j = 37 + bad then none else some j,
    fun _ => true, fun _ => some 1, fun _ => ⟨true,1,1000000,1⟩⟩
  match totals t 1 102 ⟨2,1000000,0,0,0,none,none⟩ with
  | none => []
  | some v => [v.bid,v.ask,v.volume]
#eval [probe 0,probe 63,probe 64]
"""))
        self.assertEqual(observed, [[], [], [64, 0, 0]])

    def test_source_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for name, old, new in (
            ("totals_at_tick", "first + offset", "first + offset + 1"),
            ("totals_at_tick", "index >= NextOrderIndex", "index > NextOrderIndex"),
            ("totals_at_tick", "OrderByIndex.get(index)", "OrderByIndex.get(first)"),
            ("totals_at_tick", "OrderEpoch.get(order_id).unwrap_or(0) == EpochId", "true"),
            ("totals_at_tick", "bid_base + capacity", "ask_base + capacity"),
            ("totals_at_tick", "range(64)", "range(63)"),
            ("advance_clearing", "range(2)", "range(3)"),
            ("advance_clearing", "tick > EpochUpperTick", "tick >= EpochUpperTick"),
            ("advance_clearing", "best_imbalance = imbalance", "best_imbalance = best_base"),
            ("advance_clearing", "last_best_tick = tick", "first_best_tick = tick"),
            ("advance_clearing", "EpochSweepTick <= EpochUpperTick", "EpochSweepTick < EpochUpperTick"),
            ("advance_clearing", "tick: midpoint", "tick: EpochSweepLastBest"),
            ("advance_clearing", "clearing_tick = EpochSweepFirstBest", "clearing_tick = EpochSweepLastBest"),
            ("close_epoch_impl", "EpochOrderCount == 0", "EpochOrderCount == 1"),
            ("native_epoch_auction_close", "close_epoch_impl(0)", "close_epoch_impl(1)"),
            ("close_epoch", "close_epoch_impl(1)", "close_epoch_impl(0)"),
        ):
            with self.subTest(function=name, mutation=old):
                before, header, rest = source.partition(f"fn {name}(")
                self.assertTrue(header)
                self.assertIn(old, rest.partition("fn ")[0])
                with self.assertRaises(ValueError):
                    proof.check(before + header + rest.replace(old, new, 1), model)

    def test_model_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        for old in ("x.status ≠ 1", "stored ≠ key", "acc.2 + v", "j ≥ stop", "64 first",
                    "v.volume > w.matched", "tick + g.spacing", "w.last - w.first", "read mid",
                    "w.bids, w.asks", "active = 0", "native then return", "t.hasOwner id"):
            with self.subTest(mutation=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, "changed", 1))
        for old in ("if t.hasOwner k", "j-c.first", "b.lookup k).isSome", "t.epoch o.id = some c.epoch"):
            with self.subTest(mutation=old):
                scan = proof.SCAN.read_text()
                self.assertIn(old, scan)
                with self.assertRaises(ValueError):
                    proof.check(source, model, scan=scan.replace(old, "changed", 1))
        with self.assertRaises(ValueError):
            proof.check(source, model, epoch=proof.EPOCH.read_text().replace("o.id ∈ paid", "False"))


if __name__ == "__main__":
    unittest.main()
