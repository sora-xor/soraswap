# SPDX-License-Identifier: Apache-2.0
"""Check both compiled transfer paths, custody rejection and late rollback."""

import json
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
PROBE = r"""
import Lean
import SoraSwap.FillSettlement
open SoraSwap FillPayments
def pair : Parties 3 := ⟨10,11,0,1,2⟩
def start : Ledger.State 3 := ⟨fun _ => .unlimited,fun _ => 300,fun _ _ => 100⟩
def granted : Ledger.Admit 3 := fun _ _ => true
def firstOnly : Ledger.Admit 3 := fun _ op => op.asset == 10

example : proposal pair true 19 12 =
    some (12,IndexedSwap.transfers 10 11 0 1 2 19 12) := by rw [legs pair _ (by decide) (by decide)]; rfl
example : proposal pair false 19 12 =
    some (12,IndexedSwap.transfers 11 10 0 1 2 19 12) := by rw [legs pair _ (by decide) (by decide)]; rfl
example : settle pair true 19 12 firstOnly start = start :=
  denied pair true (by decide) (by decide) rfl
example : settle pair true 19 101 granted start = start :=
  denied pair true (by decide) (by decide) rfl
example : settle {pair with recipient := 1} true 19 12 granted start = start :=
  (second_refusal _ _ (by decide) (by decide) (by decide) rfl granted start).2

def balances (s : Ledger.State 3) :=
  [s.balance 10 0,s.balance 10 1,s.balance 11 1,s.balance 11 2,s.supply 10,s.supply 11]

def flags (i : Nat) : Conditions :=
  ⟨i.testBit 0,i.testBit 1,i.testBit 2,i.testBit 3,i.testBit 4⟩

def outcome (o : Option Outcome) : List Nat :=
  match o with
  | some (.refused prior) => [0,prior.length]
  | some (.returned legs .paid) =>
    1 :: legs.map fun l =>
      (if l.asset = .base then 1 else 2) + if l.units = .used then 0 else 10
  | _ => []

def changed (i w : Nat) := run (flags 7) (fun j => if j = i then some w else program j) initial 256
-- Replace amount_used with amount_out, move the call target, change the transfer flag,
-- return the debit amount, pop the wrong frame length or corrupt a literal's reserved bits.
def checks := [(changed 6913 0x30dfc038 != some (expected (flags 7))),
  (changed 6919 0x460ff59b).isNone, (changed 4294 0x20700001).isNone,
  (changed 6938 0x30dfc030 != some (expected (flags 7))), (changed 6953 0x20ffc0d8).isNone,
  (changed 6916 0x35590011).isNone]

#eval IO.println (Lean.toJson
  [balances (settle pair true 19 12 granted start),balances (settle pair true 19 12 firstOnly start),
   checks.map Bool.toNat]).compress
#eval IO.println (Lean.toJson ((List.range 32).map fun i =>
  outcome (run (flags i) program initial 256))).compress
"""


class FillPaymentsTests(unittest.TestCase):
    def test_calls_and_ledger(self):
        build_lean_modules("SoraSwap.FillSettlement")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT / "formal",
            input=PROBE, text=True, capture_output=True, timeout=180,
        )
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1400])
        results, paths = map(json.loads, result.stdout.splitlines())
        self.assertEqual(results, [[81, 119, 88, 112, 300, 300],
                                   [100, 100, 100, 100, 300, 300], [1] * 6])
        self.assertEqual(len(paths), 32)
        for i, path in enumerate(paths):
            if i & 2 and i & 8:
                expected = [0, 0]
            elif i & 4 and i & 16:
                expected = [0, int(bool(i & 2))]
            else:
                expected = [1]
                if i & 2:
                    expected.append(1 if i & 1 else 2)
                if i & 4:
                    expected.append(12 if i & 1 else 11)
            self.assertEqual(path, expected, i)


if __name__ == "__main__":
    unittest.main()
