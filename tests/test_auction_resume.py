# SPDX-License-Identifier: Apache-2.0
"""Compare the resumable epoch close with an exhaustive search and mutate its source."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_auction_resume as proof
from lean_test_support import build_lean_modules
from test_auction_close import outcome, samples, to_lean

PRELUDE = """
import SoraSwap.AuctionResume
open SoraSwap SoraSwap.AuctionSettlement SoraSwap.AuctionScan
open SoraSwap.AuctionClose.Projection SoraSwap.AuctionErrors.Projection
open SoraSwap.AuctionResume.Projection
"""


def lean(program):
    build_lean_modules("SoraSwap.AuctionResume")
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=ROOT / "formal", text=True, capture_output=True, input=PRELUDE + program)
    if run.returncode:
        raise AssertionError(run.stdout + run.stderr)
    return run.stdout


def expected_calls(grid, orders):
    """One or two prices a call by the documented budget, then the closing call."""
    low, high, spacing, *_ = grid
    if not any(code == 1 for *_, code in orders):
        return 1
    prices = (high - low) // spacing + 1
    return -(-prices // (2 if len(orders) <= 32 else 1)) + 1


class AuctionResume(unittest.TestCase):
    def test_repeated_calls_match_the_exhaustive_oracle(self):
        cases = list(samples())
        # A wide grid with 32 and with 33 rows: the first budget allows two prices.
        for rows in (32, 33):
            orders = [(i % 2 == 0, 3 + i, 1_000_000 + 7 * (i % 5), 1) for i in range(rows)]
            cases.append(((1_000_000, 1_000_008, 1, 0, 0), orders, True, 1, 12))
        observed = json.loads(lean("""
def inputTable (xs : List Slot) : Table where
  first := some 31
  name i := if 31 ≤ i ∧ i < 31 + xs.length then some (53 + (i-31)*7) else none
  hasOwner k := k ≥ 53
  storedEpoch k := if k ≥ 53 then some 5 else none
  slot k := (xs[(k-53)/7]?).getD ⟨false,0,0,0⟩

def fields (e : Epoch) := [e.status, e.tick, e.matched, e.bids, e.asks]

/-- Repeat the call while the epoch stays active. Count the calls. -/
def drive (g : Grid) (xs : List Slot) (native : Bool) (status now : Nat) :
    Nat → Nat → Progress → List Nat
  | 0, _, _ => [99]
  | n+1, k, p =>
    let t := inputTable xs
    let side := fun id => if (t.slot id).bid then (1 : Int) else 2
    let live := xs.countP (fun o => o.status == 1)
    match invoke t side 5 (31 + xs.length) live g p native status 12 now true true with
    | .error _ => [0]
    | .ok ⟨some q,⟨none,false⟩⟩ => drive g xs native status now n (k+1) q
    | .ok ⟨_,a⟩ => [k, 1, a.disable.toNat] ++ match a.write with
      | none => [0]
      | some (w, time) => [1, time] ++ fields w

def observe (g : Grid) (xs : List Slot) (native : Bool) (status now : Nat) : List Nat :=
  drive g xs native status now 65 1 (start g)
#eval [""" + ",\n".join(to_lean(*case) for case in cases) + "]\n"))
        counts = set()
        for case, actual in zip(cases, observed, strict=True):
            with self.subTest(case=case):
                grid, orders, native, status, now = case
                reference = outcome(*case)
                action = reference[10:len(reference) - 4 - 2 * len(orders)]
                if action == [0]:
                    self.assertEqual(actual, [0])
                    continue
                calls = expected_calls(grid, orders) if action[2:3] == [1] else 1
                counts.add(calls)
                self.assertEqual(actual, [calls, *action])
        self.assertLessEqual({1, 2, 6, 10}, counts)

    def test_first_error_and_kept_progress(self):
        lean("""
deriving instance DecidableEq for AuctionTotals.Projection.Record, Epoch,
  AuctionClose.Projection.Action, Progress, Outcome, Except
def g : Grid := ⟨1,64,1,none,none⟩
def full : Table where
  first := some 1
  name j := if j ≤ 64 then some j else none
  hasOwner _ := true
  storedEpoch _ := some 9
  slot k := ⟨k % 2 == 0,1,32,1⟩
def side (k : Nat) : Int := if k % 2 = 0 then 1 else 2
def at_ (stop : Nat) (p : Progress) (t : Table) (now : Nat) (base quote : Bool) :=
  invoke t side 9 stop 64 g p false 1 12 now base quote
def run := at_ 65 (start g)
def tick : Except Cause Outcome → Nat
  | .ok ⟨some p,⟨none,false⟩⟩ => p.tick
  | _ => 0
/-- Every price is evaluated. Prices 3 and 9 are the first and last best. -/
def done (last amount : Nat) : Progress := ⟨65,⟨3,last,amount,0,amount,amount⟩⟩
def hole : Table := {full with name := fun j => if j = 40 then none else full.name j}

-- One price for 33 rows and more, two up to 32. The epoch stays open.
example : tick (run full 12 true true) = 2 := by decide +kernel
example : tick (at_ 34 (start g) full 12 true true) = 2 := by decide +kernel
example : tick (at_ 33 (start g) full 12 true true) = 3 := by decide +kernel
example : tick (at_ 33 ⟨64,(start g).best⟩ full 12 true true) = 65 := by decide +kernel
example : run full 11 true true = .error .early := by decide +kernel
example : run {full with first := none} 12 true true = .error .first := by decide +kernel
example : run {full with first := none} 12 false false = .error .base := by decide +kernel
example : run full 12 true false = .error .quote := by decide +kernel
example : run hole 12 true true = .error (.index 40) := by decide +kernel
-- An order without a stored owner still counts. The settlement needs the owner.
example : run {full with hasOwner := fun _ => false} 12 true true = run full 12 true true := by
  decide +kernel
-- The closing call reads the rows only to test a midpoint.
example : at_ 65 (done 9 5) hole 12 true true = .error (.index 40) := by decide +kernel
example : at_ 65 (done 4 5) hole 12 true true =
    .ok ⟨none,some (⟨2,3,5,5,5,none,none⟩,12),false⟩ := by decide +kernel
example : at_ 65 ⟨65,⟨0,64,0,0,0,0⟩⟩ hole 12 true true =
    .ok ⟨none,some (blank g 0,12),false⟩ := by decide +kernel
example : invoke full side 9 65 0 g (start g) true 1 12 12 false false =
    .ok ⟨none,some (blank g 0,12),true⟩ := by decide +kernel
""")

    def test_changed_sources_and_equations_are_rejected(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        reset = "EpochLastCloseSlot = 0;\n        EpochSweepTick = lower_tick;"
        for old, new in (
            ("(step + 1) * slots > 64", "(step + 1) * slots > 128"),
            ("step > 0 && ", ""),
            ("range(2)", "range(1)"),
            ("if EpochSweepTick <= EpochUpperTick {", "if EpochSweepTick < EpochUpperTick {"),
            ("EpochSweepBase = best_base;", "EpochSweepBase = best_bid;"),
            ("EpochSweepAsk = best_ask;\n            return;", "EpochSweepAsk = best_ask;"),
            (reset, reset.replace("lower_tick", "0")),
            (reset + "\n        EpochSweepFirstBest = 0;", reset),
            ("side == 1 && limit >= tick", "side == 1 && limit > tick"),
            ("if side == 2 && limit <= tick {\n            return 2;", "if side == 2 && limit <= tick {\n            return 1;"),
            ("midpoint_steps > 0 && EpochSweepBase > zero_quantity()", "midpoint_steps > 0"),
            ("clearing_base: EpochSweepBase,", "clearing_base: bid_base,"),
            ("fn assert_not_paused() {", "fn assert_not_paused() {\n        EpochSweepTick = 1;"),
        ):
            with self.subTest(old=old):
                self.assertEqual(source.count(old), 1)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new), model)
        for old, new in (
            ("(step + 1) * size > 64", "(step + 1) * size > 65"),
            ("else if p.tick ≤ g.upper then", "else if p.tick < g.upper then"),
            ("def start (g : Grid) : Progress := ⟨g.lower,", "def start (g : Grid) : Progress := ⟨0,"),
            ("(t.storedEpoch id).getD 0 = key then", "true then"),
        ):
            with self.subTest(old=old):
                self.assertEqual(model.count(old), 1)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new))


if __name__ == "__main__":
    unittest.main()
