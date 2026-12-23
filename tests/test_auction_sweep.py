# SPDX-License-Identifier: Apache-2.0
"""Exercise the compiled auction sweep projection with synthetic per-price totals."""
from pathlib import Path
from struct import pack_into, unpack_from
import subprocess
import sys
import unittest
import json

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_auction_sweep as proof

# Lower, upper, spacing, order read error (0 means none), price-indexed bid/ask.
CASES = [
    (1, 5, 1, 0, [(6, 9), (8, 6), (6, 8), (12, 6), (5, 5)]),
    (2, 12, 2, 0, [(100, 3), (3, 4), (100, 4), (5, 4), (4, 5), (5, 5)]),
    (1, 8, 3, 10, [(0, 0), (0, 1), (0, 0)]),
    (4, 4, 1, 5, [(16, 12)]),
    (6, 5, 1, 6, []),
    (1, 9, 2, 7, [(31, 17), (17, 31), (32, 32)]),
    (1, 64, 1, 64, [(1, 1)] * 64),
    (1, 65, 1, 65, [(7, 7)] * 64 + [(123, 123)]),
    (1, 65, 1, 0, [(1, 1)] * 63 + [(2, 2), (3, 3)]),
]


def reference(lo, hi, inc, fault, prices):
    points = []
    for i, tick in enumerate(range(lo, hi + 1, inc)):
        if i == 64:
            break
        if tick == fault:
            return [tick]
        bid, ask = prices[i]
        points.append(((min(bid, ask), -abs(bid - ask)), tick, bid, ask))
    target = max((score for score, *_ in points), default=(0, 0))
    if target[0] == 0:
        # The zero-initialized gap cannot be improved by a nonnegative distance.
        target = (0, 0)
        points.insert(0, (target, 0, 0, 0))
    winners = [p for p in points if p[0] == target]
    _, first, bid, ask = winners[0]
    return [first, winners[-1][1], target[0], -target[1], bid, ask]


PROGRAM = """
import SoraSwap.AuctionSweep
open SoraSwap SoraSwap.AuctionSweep
def report (lo hi inc fault : Nat) (xs : List (Nat × Nat)) : List Nat :=
  let read : Read := fun tick =>
    if tick = fault then .error (.index tick) else
    let (b,a) := xs[(tick-lo)/inc]?.getD (0,0)
    .ok ⟨b,a,min b a⟩
  match run read ⟨lo,hi,inc,none,none⟩ with
  | some (.ok w) => [w.first, w.last, w.matched, w.gap, w.bids, w.asks]
  | some (.error (.index i)) => [i]
  | _ => []
"""


class SweepTests(unittest.TestCase):
    def test_bid_ask_ranking_and_stop(self):
        build_lean_modules("SoraSwap.AuctionSweep")
        terms = [f"report {lo} {hi} {step} {fault} {prices}" for lo, hi, step, fault, prices in CASES]
        runner = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, capture_output=True,
                                input=PROGRAM + "#eval [" + ",\n".join(terms) + "]\n")
        self.assertEqual(runner.returncode, 0, runner.stdout[:900] + runner.stderr[:250])
        self.assertEqual(json.loads(runner.stdout), [reference(*case) for case in CASES])

    def test_words_and_equations(self):
        model = proof.MODEL.read_text()
        code = bytearray(4*proof.loop.LENGTH)
        import re
        for name, (pc, count) in proof.BLOCKS.items():
            literal = model.split(f"def {name} : List Nat :=", 1)[1].split("]", 1)[0]
            words = [int(w, 16) for w in re.findall(r"0x[0-9a-f]{8}", literal)]
            self.assertEqual(len(words), count)
            pack_into(f"<{count}I", code, pc*4, *words)
        proof.fragments(code, model)
        for pc, count in proof.BLOCKS.values():
            for i in range(pc, pc + count):
                changed = bytearray(code)
                changed[4*i] ^= 1
                with self.subTest(word=i), self.assertRaises(ValueError):
                    proof.fragments(changed, model)
        for old, new in [("index < 64", "index < 65"), ("score == .closer", "score == .wider"),
                         ("w.gap then .tied", "w.gap then .less"), ("tick+g.spacing", "tick+1"),
                         ("advance (decide (tick = g.upper))", "advance false"),
                         ("get s 23,get s 24", "get s 24,get s 23")]:
            self.assertIn(old, model)
            with self.subTest(old=old), self.assertRaises(ValueError):
                proof.fragments(code, model.replace(old, new))

    @unittest.skipUnless(proof.loop.ARTIFACT.is_file(), "local compiler image needed")
    def test_compiled_binding(self):
        proof.check()
        data = proof.loop.ARTIFACT.read_bytes()
        for i in proof.PATHS.keys() | proof.WORDS.keys():
            ptr, = unpack_from("<Q", data, proof.loop.DIRECTORY + 16 + 8*i)
            altered = bytearray(data)
            altered[proof.loop.DIRECTORY + ptr % (1 << 56)] ^= 1
            with self.subTest(slot=i), self.assertRaises(ValueError):
                proof.literals(altered)
        for pc in [6197, 7079, 7315]:
            altered = bytearray(data)
            altered[pc+11] ^= 8
            with self.assertRaises(ValueError):
                proof.callables(altered)
        budget, mapping = proof.sidecars(proof.loop.ARTIFACT, data)
        source = proof.loop.RETAINED.read_bytes()
        span = next(r for r in mapping if r["pc_start"] <= 1172*4 < r["pc_end"])
        span["byte_end"] += 1
        with self.assertRaises(ValueError):
            proof.locations(budget, mapping, source)


if __name__ == "__main__":
    unittest.main()
