# SPDX-License-Identifier: Apache-2.0
"""Synthetic signed boundary controls for the two auction scans and price grid."""
import json
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
MAX = (1 << 511) - 1


def lean(program):
    build_lean_modules("SoraSwap.AuctionInt")
    prelude = """
import SoraSwap.AuctionInt
open SoraSwap SoraSwap.AuctionInt
open SoraSwap.AuctionBook.Projection
open SoraSwap.AuctionClose.Projection
open SoraSwap.AuctionTotals.Projection (Record Totals)
open SoraSwap.AuctionFinish (steps midpoint)
set_option exponentiation.threshold 1024
"""
    run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                         input=prelude + program, text=True, capture_output=True,
                         cwd=ROOT / "formal", timeout=60)
    if run.returncode:
        raise AssertionError(run.stdout + run.stderr)
    return run.stdout


class AuctionIntTest(unittest.TestCase):
    def test_signed_edges_and_midpoint(self):
        # Misaligned and zero-step rows test the operation checks outside
        # the legal-grid hypothesis. The checked division must fail on zero.
        cases = [(1, MAX, MAX), (1, MAX, (MAX - 1) // 2), (1, MAX, 1),
                 (MAX - 63, MAX, 1), (MAX - 5, MAX, 2), (MAX, MAX, MAX),
                 (MAX - 1, MAX, 0), (MAX - 1, MAX + 1, 1)]
        observed = json.loads(lean("""
example : narrow (-2^511) = some (-2^511) := by decide +kernel
example : narrow (-2^511 - 1) = none := by decide +kernel
example : narrow (2^511 - 1) = some (2^511 - 1) := by decide +kernel
example : narrow (2^511) = none := by decide +kernel
example : count ⟨1,limit,1,none,none⟩ = limit := by decide +kernel
def probe (first last spacing : Nat) : List Int :=
  let g : Grid := ⟨first,last,spacing,none,none⟩
  let w : Record := ⟨first,last,2,0,2,2⟩
  match price g w steps, price g w midpoint with
  | some k, some m => [k,m]
  | _, _ => []
#eval [""" + ", ".join(f"probe {a} {b} {s}" for a, b, s in cases) + "]\n"))
        expected = []
        for lo, hi, spacing in cases:
            if not spacing or hi > MAX:
                expected.append([])
            else:
                half = (hi - lo) // spacing // 2
                expected.append([half, lo + half * spacing])
        self.assertEqual(observed, expected)

    def test_final_tick_and_index_before_break(self):
        observed = json.loads(lean("""
def grid : Grid := ⟨limit-63,limit,1,none,none⟩
def endpoint (g : Grid) : List Nat := Id.run do
  let read : Reader := fun _ => some (.ok ⟨10,10,10⟩)
  let some (.ok w) := checkedSweep read g 64 0 g.lower ⟨0,0,0,0,0,0⟩ | return []
  let some (.ok e) := checkedFinish read g w | return []
  return [w.first,w.last,e.tick]
def sample (first : Nat) (bad : Option Nat) : AuctionScan.Table :=
  ⟨some first, fun j => if bad = some j then none else some j,
    fun _ => true,fun _ => some 1,fun _ => ⟨false,0,1,2⟩⟩
def close (first stop : Nat) (bad : Option Nat) : List Nat :=
  match checkedGrid (sample first bad) (fun _ => 2) 1 stop ⟨1,1,1,none,none⟩ with
  | some (.ok e) => [e.tick]
  | some (.error (.index j)) => [28,j]
  | _ => []
def prefixAt (target : Nat) : List Nat :=
  (checkedScan (sample (limit-63) none) 1 target (blank grid 1) false (limit-63) 64 0 0).toList
#eval [endpoint grid,
       endpoint ⟨limit,limit,limit,none,none⟩,
       endpoint ⟨limit-1,limit,2,none,none⟩,
       close limit limit (some limit),
       close (limit-1) limit (some limit),
       close (limit-64) limit (some (limit-1)),
       close (limit-64) limit (some limit),
       close limit (limit+1) none,
       prefixAt limit, prefixAt (limit+1)]
"""))
        self.assertEqual(observed, [
            [MAX - 63, MAX, MAX - 32], [MAX, MAX, MAX], [],
            [0], [0], [28, MAX - 1], [0], [], [0], [],
        ])

    def test_reuse_and_exhaustion(self):
        # The unbounded book allows one more fresh slot. The signed history
        # distinguishes such an append from a valid reuse at the same address.
        lean("""
def p : AuctionClose.Pool 2 := ⟨0,1,2,by decide⟩
def init : Ledger.State 2 := ⟨fun _ => .closed,fun _ => 16,fun _ _ => 8⟩
def auth : Ledger.Admit 2 := fun _ _ => true
def c : Config := ⟨2,limit-1,10,20,2,⟨1,1,1,none,none⟩,fun _ => false⟩
def b : Book 2 := ⟨[],fun _ => none,[],0⟩
theorem start : AuctionBook.Reachable p c init b init :=
  .openEpoch (owner := 1) (caller := 1) (paused := false) (previous := 1)
    (status := 2) (now := 10) rfl
def a := (submit p c auth init b 1 false 10 1 2 2 1).getD (b,init)
theorem first : AuctionBook.Reachable p c init a.1 a.2 :=
  .place (auth := auth) (caller := 1) (paused := false) (now := 10)
    (id := 1) (side := 2) (amount := 2) (limit := 1) start rfl
def z := (cancel p c auth a.2 a.1 1 11 1).getD (b,init)
theorem free : AuctionBook.Reachable p c init z.1 z.2 :=
  .revoke (auth := auth) (caller := 1) (now := 11) (id := 1) first rfl
def r := (submit p c auth z.2 z.1 1 false 12 2 2 2 1).getD (b,init)
theorem reused : AuctionBook.Reachable p c init r.1 r.2 :=
  .place (auth := auth) (caller := 1) (paused := false) (now := 12)
    (id := 2) (side := 2) (amount := 2) (limit := 1) free rfl
example : nextIndex c r.1 = limit := by decide +kernel
example : Checked p c init r.1 r.2 :=
  checked reused (by decide +kernel) (by decide +kernel) (by decide +kernel)
def x := (submit p c auth r.2 r.1 1 false 13 3 2 2 1).getD (b,init)
example : AuctionBook.Reachable p c init x.1 x.2 :=
  .place (auth := auth) (caller := 1) (paused := false) (now := 13)
    (id := 3) (side := 2) (amount := 2) (limit := 1) reused rfl
example : ¬ Checked p c init x.1 x.2 := by
  rw [checked_iff (by decide +kernel) (by decide +kernel)]
  exact fun h => (show ¬ nextIndex c x.1 ≤ limit by decide +kernel) h.2
""")


if __name__ == "__main__":
    unittest.main()
