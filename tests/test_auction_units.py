# SPDX-License-Identifier: Apache-2.0
"""Check the auction's scaled operands against exact fractional amounts."""
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import subprocess
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_auction_settlement as proof

PROGRAM = """
import SoraSwap.AuctionUnits
open SoraSwap.AuctionSettlement SoraSwap.AuctionUnits

def scale (i : Nat) : Option (Fin 29) := if h : i < 29 then some ⟨i,h⟩ else none

def sample (b q t : Nat) (bid : Bool) : List Nat :=
  let e : Epoch := ⟨2,t,19,53,71,scale b,scale q⟩
  let a := 10^36 + 307
  let x : Slot := ⟨bid,a,t,1⟩
  let pre : List Slot := [⟨bid,47,t,2⟩,⟨bid,a/3,t,3⟩,⟨!bid,a,t,1⟩]
  let f := delta e x pre
  [size e,cap e x,earlier e bid pre,f.1,f.2]

#eval (List.range 30).flatMap fun b => (List.range 30).flatMap fun q =>
  [1,999999,1000000,3123456].flatMap fun t => [false,true].map (sample b q t)
"""


def reference(b, q, tick, bid):
    # Physical units. Neither the intermediate ledger mantissas nor integer
    # cancellations in the Lean representation are used in this calculation.
    bu = Fraction(1, 10**min(b, 28))
    qu = Fraction(1, 10**min(q, 28))
    price = Fraction(tick, 1_000_000)
    lot = math.ceil(qu / price / bu) * bu
    amount = 10**36 + 307

    def whole(x):
        return (x // lot) * lot

    def capacity(a):
        return whole(a * qu / price if bid else a * bu)

    prior = capacity(amount // 3)
    current = capacity(amount)
    ratio = Fraction(19, 53 if bid else 71)
    before = whole(prior * ratio)
    after = whole((prior + current) * ratio)
    charge = (after * price // qu - before * price // qu) * qu
    return [int(value * 10**28) for value in
            (lot if lot > bu else 0, current, prior, after - before, charge)]


class AuctionUnits(unittest.TestCase):
    def test_all_scales(self):
        build_lean_modules("SoraSwap.AuctionUnits")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=PROGRAM, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout[:500])
        samples = itertools.product(range(30), range(30), (1, 999999, 1000000, 3123456), (False, True))
        for args, row in zip(samples, json.loads(result.stdout), strict=True):
            self.assertEqual(row, reference(*args), args)

    def test_operand_drift(self):
        model = proof.UNITS.read_text()
        proof.check_units(model)
        for old, new in [("10^22", "10^23"), ("smallest (quote e)", "smallest (base e)"),
                         ("one) size one", "one) size 1"), ("(count * size)", "(count * x)"),
                         ("e.matched * base e", "e.matched * quote e"), ("x.status ≠ 2", "x.status = 1"),
                         ("value e after - value e before", "value e (after - before)")]:
            self.assertIn(old, model)
            with self.subTest(expression=old), self.assertRaises(ValueError):
                proof.check_units(model.replace(old, new))


if __name__ == "__main__":
    unittest.main()
