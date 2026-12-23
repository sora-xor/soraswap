# SPDX-License-Identifier: Apache-2.0
"""Whole-scan liquidation tests with synthetic positions and host policies."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_active_positions as proof
from lean_test_support import build_lean_modules


PROGRAM = """
import SoraSwap.LiquidationPass
open SoraSwap SoraSwap.LiquidationPass SoraSwap.LiquidationPass.Projection

def examplePass (scenario : Nat) (native : Bool) (rejectAt : Nat) (limit : Nat) :=
  let pos := fun (i : Nat) =>
    let owed := if scenario = 2 then 10 else 0
    let index : Int := if scenario = 2 then 90 else 0
    let entry : Int := if scenario = 3 && i = 1 then 10200 else
      if scenario = 3 && i = 2 then 9400 else 10000
    (⟨10000, entry, index, 100, owed⟩ : PerpsFunding.Position)
  let m : Terms 4 := {
    asset := 9, vault := 0, keeper := if native then 0 else 1
    owner := fun i => if i = 2 then 1 else if i = 4 then 3 else 2
    position := pos, status := fun i => if scenario = 1 && i = 3 then 1 else 3
    queued := fun i => if scenario = 1 && i = 4 then 8 else 7
    now := 8, mark := 10000, bps := 500, index := 0, native, fee := 300 }
  let ledger : Ledger.State 4 := ⟨fun _ => .closed, fun _ => 460 * 10^28,
    fun _ i => if i = 0 then 460 * 10^28 else 0⟩
  let book : ActivePositions.Projection.Table :=
    ⟨4, fun j => j + 1, fun i => if 1 ≤ i && i ≤ 4 then (i : Int) - 1 else -1, 1⟩
  let owed := if scenario = 2 then 40 else 0
  let v : View 4 := ⟨book, ⟨⟨460,400,40,25⟩,40000,owed,owed + 55⟩,ledger⟩
  let auth := fun (s : Ledger.State 4) (_ : Ledger.Op 4) =>
    decide (s.balance 9 0 ≠ rejectAt * 10^28)
  let final := execute m v limit auth
  let rows := (selected m book limit v.funds).rows
  let ops := (operations m v limit).flatMap fun op => match op.action with
    | .transfer x y q => [op.asset,x.val,y.val,q / 10^28]
    | _ => [999]
  let f := final.funds
  let summary := [f.pool.cash, f.pool.reserved, f.pool.earmarked, f.pool.selected,
    f.interest, f.owed, f.totalOwed, final.book.count, final.book.cursor.toNat]
  let balances := (List.finRange 4).map fun i => final.ledger.balance 9 i / 10^28
  [rows.map Receipt.id, rows.map fun row => row.result.owed, ops,
    summary, balances, (List.range final.book.count).map final.book.slot]
"""


def transfers(payouts):
    return [x for owner, amount in payouts for x in (9, 0, owner, amount)]


class LiquidationPass(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.LiquidationPass")
        # The cursor starts at slot one. ID 2 is the keeper's position.
        # The final ID belongs to the same account as ID 3.
        cases = [(0, False, 0, 4), (0, True, 0, 4), (1, False, 0, 4),
                 (2, False, 0, 4), (0, False, 0, 2), (3, True, 0, 4)]
        cases += [(0, False, cash, 4) for cash in (460, 457, 360, 357, 260, 257, 160, 157)]
        calls = [f"examplePass {s} {str(native).lower()} {q} {limit}" for s, native, q, limit in cases]
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                             cwd=ROOT / "formal", input=PROGRAM + "#eval [" + ", ".join(calls) + "]\n",
                             capture_output=True, text=True)
        if run.returncode:
            raise AssertionError(run.stdout + run.stderr)
        cls.results = json.loads(run.stdout)

    def test_manual_and_native_order_and_idle_release(self):
        owners = [1, 2, 3, 2]
        manual = [leg for owner in owners for leg in ((1, 3), (owner, 97))]
        native = [(owner, 100) for owner in owners]
        for case, journal, balances in ((0, manual, [60, 109, 194, 97]),
                                        (1, native, [60, 100, 200, 100])):
            self.assertEqual(self.results[case], [
                [2, 3, 4, 1], [0] * 4, transfers(journal),
                [60, 0, 15, 0, 0, 0, 55, 0, 0], balances, []])

    def test_skip_and_partial_scans(self):
        pairs = transfers([(1, 3), (1, 97), (1, 3), (2, 97)])
        self.assertEqual(self.results[2], [[2, 1], [0, 0], pairs,
                         [260, 200, 40, 25, 20000, 0, 55, 2, 0], [260, 103, 97, 0], [3, 4]])
        self.assertEqual(self.results[4], [[2, 3], [0, 0], pairs,
                         [260, 200, 40, 25, 20000, 0, 55, 2, 1], [260, 103, 97, 0], [1, 4]])

    def test_funding_only_spent_once(self):
        # Only 25 earmarked units and 20 surplus units are available to
        # pay the four 100-unit funding claims. The first candidate consumes both.
        self.assertEqual(self.results[3], [
            [2, 3, 4, 1], [55, 100, 100, 100],
            transfers([(1, 4), (1, 141), (1, 3), (2, 97), (1, 3), (3, 97), (1, 3), (2, 97)]),
            [15, 0, 15, 0, 0, 355, 410, 0, 0], [15, 154, 194, 97], []])

    def test_recovery_and_zero_cash_native_close(self):
        # ID 2 recovers. ID 1 closes with negative equity and no transfer.
        self.assertEqual(self.results[5], [
            [3, 4, 1], [0, 0, 0], transfers([(2, 100), (3, 100)]),
            [260, 100, 40, 25, 10000, 0, 55, 1, 0], [260, 0, 100, 100], [2]])

    def test_failure_at_each_leg_discards_all_prior_changes(self):
        self.assertEqual(len(self.results[6:]), 8)
        for i, outcome in enumerate(self.results[6:]):
            with self.subTest(leg=i + 1):
                self.assertEqual(outcome[:3], self.results[0][:3])
                self.assertEqual(outcome[3:], [[460, 400, 40, 25, 40000, 0, 55, 4, 1],
                                               [460, 0, 0, 0], [1, 2, 3, 4]])

    def test_composition_and_contract_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.PASS_MODEL.read_text()
        proof.check_pass(source, model)
        swapped = (model.replace("native_lifecycle_tick", "placeholder")
                   .replace("run_liquidation_pass", "native_lifecycle_tick")
                   .replace("placeholder", "run_liquidation_pass"))
        with self.assertRaises(ValueError):
            proof.check_pass(source, swapped)
        for old, new in (("plan m (advance s (m.position i) r) ids", "plan m s ids"),
                         ("s.totalOwed - p.owed", "s.totalOwed + p.owed"),
                         ("interest == 0", "interest == 1"),
                         ("m.owner row.id", "m.keeper"),
                         ("(scan b limit).ids", "(scan b limit).ids.reverse")):
            with self.subTest(model=old), self.assertRaises(ValueError):
                proof.check_pass(source, model.replace(old, new, 1))
        for old, new in (("PerpsFundingOwedTotal - previous", "PerpsFundingOwedTotal + previous"),
                         ("for position_id in candidates", "for position_id in ids"),
                         ("market_id: market_id, limit: max_positions", "market_id: market_id, limit: 4")):
            self.assertIn(old, source)
            with self.subTest(contract=old), self.assertRaises(ValueError):
                proof.check_pass(source.replace(old, new), model)


if __name__ == "__main__":
    unittest.main()
