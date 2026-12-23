# SPDX-License-Identifier: Apache-2.0
"""Compare Lean payment recovery, boundaries and ranks with synthetic histories."""
from itertools import product
import json
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules


# A repeated choice, different choices with equal output, an empty output,
# and a two-event batch that can also be parsed as two one-event batches.
ROWS = [[], [0], [1, 1], [1, 2], [3], [4, 1], [3, 1, 0], [4, 3, 1, 0]]
EVENTS = [(), (0,), (0,), (0, 1), (1,)]
FLATS = [list(trace) for size in range(5) for trace in product(range(2), repeat=size)]


def histories(rows):
    """Enumerate whole histories directly and collect their cumulative lengths."""
    matches = {}
    for choices in product(*rows):
        trace = ()
        ends = [0]
        for x in choices:
            trace += EVENTS[x]
            ends.append(len(trace))
        matches.setdefault(trace, {})[choices] = ends
    return matches


def reference(matches, count):
    unique = list(next(iter(matches))) if len(matches) == 1 else None
    positions = [sorted({ends[i] for ends in matches.values()}) for i in range(count + 1)]
    positions.append([])  # The first out-of-bounds index must have no offsets.
    return [bool(matches), len(matches) > 1, unique, positions]


def evaluate(module, program):
    build_lean_modules(module)
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", "--stdin"],
        cwd=Path(__file__).resolve().parents[1] / "formal",
        input=program, text=True, capture_output=True,
    )
    if result.returncode:
        raise AssertionError(f"Lean failed to evaluate {module}")
    return result.stdout.splitlines()


PROGRAM = f"""import Lean
import SoraSwap.PaymentBoundaries
open SoraSwap.PaymentPartition
open SoraSwap.PaymentBoundaries (offsets)

def choices : List (List Nat) := {ROWS}
def traces : List (List Nat) := {FLATS}
def render : Nat → List Nat
  | 0 => []
  | 1 | 2 => [0]
  | 3 => [0,1]
  | _ => [1]

def combinations : Nat → List (List (List Nat))
  | 0 => [[]]
  | n+1 => choices.flatMap fun row => (combinations n).map (row :: ·)

def probe (rows : List (List Nat)) (flat : List Nat) :=
  Lean.Json.arr #[Lean.toJson (possible render rows flat),
    Lean.toJson (ambiguous render rows flat), Lean.toJson (recover render rows flat),
    Lean.toJson ((List.range (rows.length + 2)).map (offsets render rows flat))]

#eval do
  for rows in (List.range 4).flatMap combinations do
    IO.println (Lean.toJson (traces.map (probe rows))).compress

-- Histories too large to enumerate. The first has 2^500 distinct explanations.
#eval IO.println (Lean.toJson [
  ambiguous render (List.replicate 500 [1,2]) (List.replicate 500 0),
  !possible render (List.replicate 500 [1,3,0]) (List.replicate 501 0),
  recover render (List.replicate 500 [0,1]) (List.replicate 500 0) == some (List.replicate 500 1),
  offsets render (List.replicate 500 [0,1]) (List.replicate 250 0) 250 == List.range 251
]).compress
"""


# Each choice is its own event chunk. Rows have distinct choices in a
# deliberately non-sorted order, including a choice that emits no events.
CHUNKS = ((), (0,), (1,), (0, 1))
RANK_ROWS = ((), ((),), ((1,), (0,)), ((0, 1), (), (0,), (1,)))


def rank_codes(rows, matches):
    """Derive ranks by comparing complete groupings with a common prefix."""
    codes = {}
    for groups in matches:
        code = []
        for i, chosen in enumerate(groups):
            viable = {other[i] for other in matches if other[:i] == groups[:i]}
            if len(viable) > 1:
                ordered = [chunk for chunk in rows[i] if chunk in viable]
                code.append(ordered.index(chosen))
        codes[groups] = tuple(code)
    return codes


RANK_PROGRAM = f"""import Lean
import SoraSwap.PaymentRanks
open SoraSwap.PaymentRanks (read pack)

def chunks : List (List Nat) := {json.dumps(CHUNKS)}
def menus : List (List (List Nat)) := {json.dumps(RANK_ROWS)}

def combinations {{α : Type}} : List (List α) → List (List α)
  | [] => [[]]
  | row :: rows =>
    let rest := combinations rows
    row.flatMap fun choice => rest.map (choice :: ·)

#eval do
  for n in List.range 4 do
    let groups := combinations (List.replicate n chunks) ++ [List.replicate (n+1) []] ++
      (if n = 0 then [] else [List.replicate (n-1) []])
    let codes := (List.range (max 1 n + 1)).flatMap fun width =>
      combinations (List.replicate width (List.range 5))
    for rows in combinations (List.replicate n menus) do
      let traces := ((combinations rows).map List.flatten).eraseDups ++ [[2]]
      for flat in traces do
        let encoded := groups.map (pack id rows flat)
        let decoded := codes.map (read id rows flat)
        IO.println (Lean.Json.arr #[Lean.toJson encoded, Lean.toJson decoded]).compress
"""


class PaymentPartition(unittest.TestCase):
    def test_recovery_and_boundaries(self):
        output = evaluate("SoraSwap.PaymentBoundaries", PROGRAM)
        self.assertEqual(json.loads(output.pop()), [True] * 4)
        groups = (rows for count in range(4) for rows in product(ROWS, repeat=count))
        checked = 0
        for group, (rows, line) in enumerate(zip(groups, output, strict=True)):
            by_trace = histories(rows)
            for case, (flat, actual) in enumerate(zip(FLATS, json.loads(line), strict=True)):
                expected = reference(by_trace.get(tuple(flat), {}), len(rows))
                with self.subTest(group=group, case=case):
                    self.assertEqual(actual, expected)
                checked += 1
        self.assertEqual(checked, 18135)

    def test_viable_ranks(self):
        output = iter(evaluate("SoraSwap.PaymentRanks", RANK_PROGRAM))
        packed = decoded = valid = 0
        for n in range(4):
            # Test every same-size grouping, plus too many and too few groups.
            groups = list(product(CHUNKS, repeat=n)) + [((),) * (n + 1)]
            if n:
                groups.append(((),) * (n - 1))
            # Injectivity forces the last choice. Width n tests surplus tapes,
            # and rank 4 is outside even the largest row.
            tapes = [code for width in range(max(1, n) + 1)
                     for code in product(range(5), repeat=width)]
            for group, rows in enumerate(product(RANK_ROWS, repeat=n)):
                by_trace = {}
                for choices in product(*rows):
                    by_trace.setdefault(sum(choices, ()), []).append(choices)
                by_trace[(2,)] = []  # Impossible even when there are no rows.
                for case, matches in enumerate(by_trace.values()):
                    codes = rank_codes(rows, matches)
                    inverse = {code: [list(x) for x in parts] for parts, code in codes.items()}
                    encoded, observed = json.loads(next(output))
                    with self.subTest(size=n, group=group, case=case):
                        self.assertEqual(len(inverse), len(matches))
                        self.assertEqual(sum(item is not None for item in observed), len(matches))
                        self.assertEqual(observed[0] is not None, len(matches) == 1)
                        self.assertEqual(encoded, [list(codes[g]) if g in codes else None
                                                   for g in groups])
                        self.assertEqual(observed, [inverse.get(tape) for tape in tapes])
                    packed += len(encoded)
                    decoded += len(observed)
                    valid += len(matches)
        self.assertIsNone(next(output, None))
        self.assertEqual((packed, decoded, valid), (23542, 54853, 400))


if __name__ == "__main__":
    unittest.main()
