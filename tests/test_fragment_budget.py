# SPDX-License-Identifier: Apache-2.0
"""Compare Lean fragment checks with exhaustive enumeration on synthetic bytes."""
from itertools import product
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules


VIEWS = [
    [], [[]], [[11]], [[11, 22, 11]], [[22, 11], [22]], [[22], [11]],
    [[11, 22], [22, 11]], [[11, 11, 22, 22, 11]],
]
TARGETS = [list(t) for size in range(6) for t in product((11, 22), repeat=size)]


def substrings(data):
    for start in range(len(data)):
        for end in range(start + 1, len(data) + 1):
            yield tuple(data[start:end])


def assemblies(views):
    """Try every next piece, including repeats and overlapping slices."""
    pieces = {piece for view in views for piece in substrings(view)}
    reachable = [{()}]
    for _ in range(4):
        previous = reachable[-1]
        # Longer strings cannot be parts of any target in the test.
        reachable.append(previous | {
            head + piece for head in previous for piece in pieces if len(head + piece) <= 5
        })
    return reachable


def safe(target, reachable, budget, threshold):
    if not target or not budget or not threshold:
        return False
    # Check every qualifying length independently of Lean's fixed-width search.
    return not any(part in reachable for part in substrings(target)
                   if len(part) >= min(threshold, len(target)))


class FragmentBudget(unittest.TestCase):
    def test_assembly_and_windows(self):
        build_lean_modules("SoraSwap.FragmentWindows")
        program = f"""import SoraSwap.FragmentWindows
open SoraSwap
open SoraSwap.FragmentBudget
def targets : List Bytes := {TARGETS}
def views : List (List Bytes) := {VIEWS}
#eval IO.println (String.ofList (views.flatMap fun vs => targets.flatMap fun t =>
  (List.range 5).flatMap fun k =>
    let windows := (List.range 7).map (fun n => FragmentWindows.check vs k n t)
    (assemble vs k t :: windows).map fun ok => if ok then '1' else '0'))
"""
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", "--stdin"],
            cwd=Path(__file__).resolve().parents[1] / "formal",
            input=program, text=True, capture_output=True,
        )
        self.assertEqual(result.returncode, 0, "Lean failed to evaluate fragment checks")
        observed = result.stdout.strip()
        self.assertEqual(len(observed), 20160)
        offset = 0
        for group, views in enumerate(VIEWS):
            by_budget = assemblies(views)
            for case, target in enumerate(TARGETS):
                for budget, reachable in enumerate(by_budget):
                    expected = [tuple(target) in reachable]
                    expected.extend(safe(target, reachable, budget, n) for n in range(7))
                    with self.subTest(group=group, case=case, budget=budget):
                        self.assertEqual(observed[offset:offset + len(expected)],
                                         "".join("1" if ok else "0" for ok in expected))
                    offset += len(expected)
        self.assertEqual(offset, len(observed))


if __name__ == "__main__":
    unittest.main()
