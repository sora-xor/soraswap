"""Compare cursor arithmetic to a live list with an explicit set of visits."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_cover_scan as proof
from lean_test_support import build_lean_modules


def simulate(n, mask, cursor, limit, *, original=False):
    live = list(range(1, n+1))
    visits = []
    for _ in range(min(n, limit)):
        if not 1 <= cursor <= len(live):
            cursor = 1
        member = live[cursor-1]
        visits.append(member)
        if mask & (1 << (member - 1)):
            live[cursor-1] = live[-1]
            live.pop()
            # The reference checks the ID itself instead of predicting
            # which positions have already been visited.
            if not original and cursor <= len(live) and live[cursor-1] in visits:
                cursor += 1
        else:
            cursor += 1
    if not 1 <= cursor <= len(live):
        cursor = 1
    index = [live.index(i)+1 if i in live else 0 for i in range(1, n+1)]
    return [[cursor, len(live)], visits, live, index]


def scenarios():
    for n in range(7):
        yield from product([n], range(2**n), range(n+2), range(1, n+2))
    yield from product([64], [0, 1, 2**64 - 1, 2**63, 2**63 - 1, 0x5555555555555555],
                       [0, 1, 2, 32, 63, 64, 65], [1, 32, 63, 64])


PROGRAM = """import SoraSwap.CoverScan
open SoraSwap.CoverScan SoraSwap.CoverScan.Projection
def check (n mask cursor limit : Nat) : List (List Nat) :=
  let entry := fun i => if 0 < i ∧ i ≤ n then i else 0
  let r := tick (fun id => mask.testBit (id - 1)) limit cursor ⟨n, entry, entry⟩
  [[r.cursor, r.table.count], r.visits,
    (List.range r.table.count).map (fun i => r.table.slot (i+1)),
    (List.range n).map (fun i => r.table.index (i+1))]
def small := (List.range 7).flatMap fun n =>
  (List.range (2^n)).flatMap fun mask =>
    (List.range (n+2)).flatMap fun cursor =>
      (List.range (n+1)).map fun k => check n mask cursor (k+1)
def large := [0, 1, 2^64 - 1, 2^63, 2^63 - 1, 0x5555555555555555].flatMap fun mask =>
  [0,1,2,32,63,64,65].flatMap fun cursor =>
    [1,32,63,64].map fun limit => check 64 mask cursor limit
#eval small ++ large
"""


class CoverScanTests(unittest.TestCase):
    def test_crossing_start_after_removal(self):
        self.assertEqual(simulate(3, 1, 3, 3, original=True)[1], [3, 1, 3])
        self.assertEqual(simulate(3, 1, 3, 3), [[1, 2], [3, 1, 2], [3, 2], [0, 2, 1]])
        # If the whole tail expired, a moved member is still unvisited.
        self.assertEqual(simulate(4, 0b1101, 3, 4)[1], [3, 4, 1, 2])

    def test_index_and_visits(self):
        build_lean_modules("SoraSwap.CoverScan")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=PROGRAM, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout[:1200] + result.stderr)
        for case, actual in zip(scenarios(), json.loads(result.stdout), strict=True):
            with self.subTest(case=case):
                self.assertEqual(actual, simulate(*case))
                self.assertEqual(len(set(actual[1])), min(case[0], case[3]))

    def test_drift(self):
        source, model = proof.cover.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for fragment in ["cursor < first", "CoverLivePolicyCount >= first", "if tail_seen",
                         "let first = cursor", "cursor = cursor + 1", "CoverLivePolicyAt[index] = moved",
                         "CoverPolicyLiveIndex[moved] = index", "CoverLivePolicyAt[last] = 0",
                         "CoverLivePolicyCount = last - 1", "processed < budget", "range(64)"]:
            with self.subTest(source=fragment):
                self.assertIn(fragment, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(fragment, "0"), model)
        for fragment in ["cursor < first", "last ≥ first", "cursor + 1", "b.count - 1", "b.slot b.count",
                         "b.index id", "scan expire first fuel next", "min 64", "expirable k now x",
                         "(.expire id)"]:
            with self.subTest(model=fragment):
                self.assertIn(fragment, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(fragment, "0"))


if __name__ == "__main__":
    unittest.main()
