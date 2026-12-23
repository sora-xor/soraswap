# SPDX-License-Identifier: Apache-2.0
"""Compare the executable principal scale check with exact integer tick accounting."""

import json
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules


FORMAL = Path(__file__).resolve().parents[1] / "formal"
LIMIT = 2**511

PROGRAM = """
import SoraSwap.LedgerScale
open SoraSwap.Ledger SoraSwap.LedgerScale

def observe (digits initial : Nat) (ops : List (Op 2)) : List Nat :=
  let start : State 2 :=
    ⟨fun a => if a = 0 then .unlimited else .absent,
     fun a => if a = 0 then initial else 0,
     fun a i => if a = 0 ∧ i = 0 then initial else 0⟩
  let sc := fun a : Nat => if a = 0 then digits else 28
  let allow : Admit 2 := fun _ _ => true
  let result := run (checked sc allow) start ops
  let done := result.getD start
  [(run allow start ops).isSome.toNat, result.isSome.toNat,
    done.supply 0, done.balance 0 0, done.balance 0 1,
    done.supply 1, done.balance 1 1, (done.policy 1 == .closed).toNat]
"""


def samples(tick):
    maximum = (LIMIT - 1) * tick
    pay = (0, "transfer", 0, 1, tick)
    burn = (0, "burn", 0, tick)
    mint = (0, "mint", 1, tick)
    register = (1, "registerOnce")
    issue = (1, "mint", 1, LIMIT - 1)
    yield maximum, [burn, mint]  # freed capacity
    yield maximum, [mint, burn]  # intermediate overflow, despite equal final supply
    yield maximum, [pay, (0, "transfer", 1, 0, tick)]
    yield maximum, [(0, "transfer", 0, 0, maximum)]
    yield maximum, [(0, "burn", 0, maximum), (0, "mint", 1, maximum)]
    yield maximum, [register, issue, pay]
    yield maximum, [register, issue, pay, issue]  # consumed mint policy
    yield maximum, [pay, register, (1, "mint", 1, LIMIT)]
    yield 0, [register, issue, (1, "burn", 1, LIMIT - 1)]
    yield 0, [mint, pay]  # unfunded sender, rollback
    yield 2 * tick, [pay, (0, "transfer", 0, 1, 1)]
    yield tick, [(0, "transfer", 0, 0, 1)]  # alignment matters even with zero net change
    yield tick, [(0, "burn", 0, 1)]
    yield tick, [(0, "mint", 0, 1)]
    yield tick, [(0, "mint", 0, 0)]
    yield 0, []


def reference(initial, tick, operations, checked):
    wallets = [[initial, 0], [0, 0]]
    policy = ["unlimited", "absent"]
    for asset, op, *args in operations:
        if op == "registerOnce":
            if policy[asset] != "absent":
                return None
            policy[asset] = "once"
            continue
        balances = wallets[asset]
        unit = [tick, 1][asset]
        qty = args[-1]
        if qty <= 0 or policy[asset] == "absent" or (checked and qty % unit):
            return None
        if op == "mint":
            if policy[asset] == "closed":
                return None
            if policy[asset] == "once":
                policy[asset] = "closed"
        else:
            if balances[args[0]] < qty:
                return None
            balances[args[0]] -= qty
        if op != "burn":
            balances[args[-2]] += qty
        if checked and sum(balances) // unit >= LIMIT:
            return None
    return [sum(wallets[0]), *wallets[0], sum(wallets[1]), wallets[1][1], int(policy[1] == "closed")]


class LedgerScale(unittest.TestCase):
    def test_all_scales(self):
        build_lean_modules("SoraSwap.LedgerScale")
        rows = []
        cases = []
        for scale in range(29):
            tick = 10 ** (28 - scale)
            for initial, operations in samples(tick):
                args = ", ".join(f"⟨{a}, .{op} {' '.join(map(str, rest))}⟩" for a, op, *rest in operations)
                rows.append(f"observe {scale} {initial} [{args}]")
                cases.append((scale, initial, tick, operations))
        code = PROGRAM + "\nset_option maxRecDepth 4096\n#eval [\n" + ",\n".join(rows) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=FORMAL, input=code, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout[:1500] + result.stderr[:1500])
        for case, actual in zip(cases, json.loads(result.stdout), strict=True):
            scale, initial, tick, operations = case
            with self.subTest(scale=scale, ops=operations):
                plain = reference(initial, tick, operations, False)
                checked = reference(initial, tick, operations, True)
                self.assertEqual(actual, [int(plain is not None), int(checked is not None),
                                          *(checked or [initial, initial, 0, 0, 0, 0])])
