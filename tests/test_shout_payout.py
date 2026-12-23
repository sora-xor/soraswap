# SPDX-License-Identifier: Apache-2.0
"""Compare both shout helpers against an exact rational quote at every asset scale."""
from fractions import Fraction
import json
from pathlib import Path
import subprocess
from typing import NamedTuple
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
UNIT = 10**28
LIMIT = 2**511


class Case(NamedTuple):
    scale: int
    notional: int
    multiplier: int
    strike: int
    floor: int
    mark: int


def stored(ticks, scale):
    """Reduce decimal zeros before checking the signed mantissa."""
    while scale and ticks % 10 == 0:
        ticks //= 10
        scale -= 1
    return ticks * 10**(28 - scale) if ticks < LIMIT else -1


def reference(case):
    tick = 10**(28 - case.scale)
    quantity = Fraction(case.notional, tick)
    lock = int(quantity * Fraction(case.multiplier, 10_000))
    intrinsic = max(case.floor, case.mark) - case.strike
    desired = int(quantity * Fraction(max(0, intrinsic), 10_000))
    paid = min(lock, desired)
    # The helper checks the signed difference before taking either shortcut.
    if not -LIMIT <= intrinsic < LIMIT:
        old = new = -1
    else:
        old = stored(desired, case.scale)
        new = stored(paid, case.scale)
    return [stored(lock, case.scale), paid * tick, old, new]


def cases():
    for scale in range(29):
        tick = 10**(28 - scale)
        # Cross the strike and the cap from each side, with either input higher.
        for floor, mark in ((0, 9999), (10_000, 0), (0, 10_001), (13_981, 12_000),
                            (12_000, 13_981), (25_436, 0), (0, 25_437), (25_438, 25_437)):
            yield Case(scale, 11 * UNIT + tick, 15_437, 10_000, floor, mark)
        yield Case(scale, tick, 19_999, 1, 0, 2)
        yield Case(scale, 20_000 * UNIT, 10_000, LIMIT - 1, 0, 0)
        # Cross the uncapped mantissa limit by one basis point and also test
        # the highest signed mark. Either the current or previous mark can win.
        boundary = 2**510 + 10_000
        for mark in (boundary - 1, boundary, boundary + 1, LIMIT - 1):
            yield Case(scale, 20_000 * UNIT, 10_000, 10_000, 0, mark)
            yield Case(scale, 20_000 * UNIT, 10_000, 10_000, mark, 0)
        # The highest rate still fits when the lock is exactly LIMIT - 1 ticks.
        yield Case(scale, 10_000 * tick, LIMIT - 1, 1, 0, LIMIT - 1)
        # Half the lock normalizes to whole units. At positive scales the
        # 99.99% payment retains a fraction and its mantissa exceeds the bound.
        for mark in (15_000, 19_999):
            yield Case(scale, 2**510 * UNIT, 10_000, 10_000, 0, mark)
    # Arithmetic-only probes outside admitted terms, including both signed edges.
    for strike, mark in ((LIMIT, 0), (LIMIT + 1, 0), (1, LIMIT), (1, LIMIT + 1)):
        yield Case(0, 10_000 * UNIT, 10_000, strike, 0, mark)


PROGRAM = """import SoraSwap.ShoutPayout
open SoraSwap ShoutPayout.Projection
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def value (v : Option Nat) : Int := (v.map Int.ofNat).getD (-1)
def run (scale q multiplier strike floor : Nat) (mark : Int) : List Int :=
  let tick := 10 ^ (28 - scale)
  let t : OptionsExercise.Projection.Terms := ⟨.shout, 10, strike, multiplier, tick⟩
  let lock := OptionsPurchase.Projection.amount q multiplier tick
  [Int.ofNat lock, Int.ofNat (payout t q lock floor mark),
   value (uncapped t q floor mark), value (checked t q lock floor mark)]
"""


class ShoutPayout(unittest.TestCase):
    def test_checked_payout_boundaries(self):
        build_lean_modules("SoraSwap.ShoutPayout")
        inputs = list(cases())
        rows = ["run " + " ".join(map(str, case)) for case in inputs]
        code = PROGRAM + "#eval [\n" + ",\n".join(rows) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", "--stdin"],
                                cwd=ROOT / "formal", input=code, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        recovered, partial_failure = set(), set()
        for case, actual in zip(inputs, json.loads(result.stdout), strict=True):
            with self.subTest(case=case):
                self.assertEqual(actual, reference(case))
                lock, paid, old, new = actual
                self.assertGreaterEqual(lock, case.notional)
                if old >= 0:
                    self.assertEqual(new, min(old, lock))
                elif new >= 0:
                    self.assertEqual(new, lock)
                    recovered.add(case.scale)
                elif 0 < paid < lock:
                    partial_failure.add(case.scale)
        self.assertEqual(recovered, set(range(29)))
        self.assertEqual(partial_failure, set(range(1, 29)))
