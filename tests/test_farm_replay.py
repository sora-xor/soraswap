# SPDX-License-Identifier: Apache-2.0
"""Compare the compiled Lean farm functions with a rational index and exhaustive prefix scan."""
import copy
from dataclasses import dataclass, field
from fractions import Fraction
import json
from math import floor
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory
import unittest

from lean_test_support import build_lean_modules

FORMAL = Path(__file__).resolve().parents[1] / "formal"
SCALE = 10**9
METHODS = ("sync", "fund", "stake", "unstake", "claim")


@dataclass
class Farm:
    reward: int
    tick: int
    rate: int
    slot: int = 2
    index: Fraction = Fraction(0)
    basis: int = 0
    budget: int = 0
    total: int = 0
    distributed: int = 0
    funded: int = 0
    deposited: int = 0
    returned: int = 0
    resizes: int = 0
    payments: int = 0
    balances: list = field(default_factory=lambda: [[7, 500, 500, 500, 500] for _ in range(2)])
    positions: dict = field(default_factory=dict)

    def earned(self, stake, checkpoint):
        # Floor the cumulative product separately at the two endpoints.
        return (floor(stake * self.index) - floor(stake * checkpoint)) // SCALE

    def attempt(self, height, user, op, key, amount, authorized):
        if height < self.slot:
            return False
        if op == "fund" and (not amount or amount % self.tick):
            return False
        if op in ("stake", "unstake") and not amount:
            return False
        if op in ("claim", "unstake") and key not in self.positions:
            return False
        if op in ("stake", "unstake", "claim") and key in self.positions and user != self.positions[key][0]:
            return False

        emission = min(self.rate * (height - self.slot), self.budget)
        if self.total and emission:
            carried = floor(self.index * self.total)
            self.index = Fraction(carried + emission * SCALE, self.total)
            self.basis = self.total
            self.budget -= emission
        self.slot = height
        if op == "sync":
            return True

        asset = self.reward
        if op == "fund":
            self.funded += amount
            self.budget += amount
        else:
            owner, stake, checkpoint, accrued, claimed = self.positions.get(key, (user, 0, self.index, 0, 0))
            if op == "unstake" and amount > stake:
                return False
            accrued += self.earned(stake, checkpoint)
            if stake and stake == self.total and (self.index % 1 or floor(stake * (checkpoint % 1))):
                self.index = Fraction(floor(self.index))
                self.basis = 0
            if op == "claim":
                amount = accrued // self.tick * self.tick
                if not amount:
                    return False
                claimed += amount
                accrued -= amount
                self.distributed += amount
            else:
                asset = 0
                delta = amount if op == "stake" else -amount
                self.total += delta
                stake += delta
                self.deposited += max(delta, 0)
                self.returned += max(-delta, 0)
                self.resizes += 1
            self.positions[key] = (owner, stake, self.index, accrued, claimed)

        source, destination = (user, 0) if op in ("fund", "stake") else (0, user)
        if source == destination or not authorized or self.balances[asset][source] < amount:
            return False
        self.balances[asset][source] -= amount
        self.balances[asset][destination] += amount
        self.payments += 1
        return True

    def snapshot(self):
        values = [self.slot, self.budget, self.total, self.distributed, self.funded, self.deposited,
                  self.returned, self.resizes, self.payments, floor(self.index),
                  floor((self.index % 1) * self.basis), self.basis, *self.balances[0], *self.balances[1]]
        unpaid = 0
        for key in range(6):
            if key not in self.positions:
                values.extend([-1] * 6)
                continue
            owner, stake, checkpoint, accrued, claimed = self.positions[key]
            values.extend([owner, stake, floor(checkpoint), floor(stake * (checkpoint % 1)), accrued, claimed])
            unpaid += accrued + self.earned(stake, checkpoint)
        margin = self.balances[self.reward][0] - 7 - unpaid - self.budget
        return values + [margin - (self.total if self.reward == 0 else 0)]


def histories():
    rng = Random(80281)
    setup = [(2, 4, "fund", 0, 200, True), (2, 1, "stake", 0, 3, True), (3, 2, "stake", 1, 8, True),
             (4, 1, "claim", 0, 1, True), (6, 2, "unstake", 1, 8, True)]
    for case in range(32):
        config = [case % 2, (1, 2, 5, 10)[case // 2 % 4], (0, 1, 7, 19)[case // 8]]
        farm = Farm(*config)
        inputs, rows = [config], []
        for j in range(80):
            op = rng.choice(("sync", "fund", "stake", "stake", "stake", "unstake", "unstake", "claim", "claim"))
            key = rng.randrange(6)
            amount = rng.randrange(1, 26)
            if op == "fund" and rng.random() < .85:
                amount *= farm.tick
            owner = farm.positions[key][0] if key in farm.positions else key % 4 + 1
            user = owner if rng.random() < .8 else rng.randrange(5)
            auth = rng.random() < .88
            height = max(0, farm.slot + rng.choice((-1, 0, 0, 0, 1, 1, 2, 5)))
            if j < len(setup):
                height, user, op, key, amount, auth = setup[j]
            if j == 6:
                amount = 0
            staged = copy.deepcopy(farm)
            if staged.attempt(height, user, op, key, amount, auth):
                farm = staged
            inputs.append([height, user, METHODS.index(op), key, amount, int(auth)])
            rows.append(farm.snapshot())
        # Include the opening state of each interval in the oracle minimum.
        yield inputs, [rows, min([0] + [r[-1] for r in rows]), min(r[-1] for r in rows[19:])]


PROGRAM = r"""
import SoraSwap.FarmRefinement
import Lean
open Lean SoraSwap FarmCalls

def opening : Ledger.State 5 where
  policy _ := .closed
  supply _ := 2007
  balance _ user := if user = 0 then 7 else 500

def req : List Nat → Request 5
  | [height,user,op,key,q,auth] =>
    let name := toString key
    let cmd := match op with
      | 1 => Action.fundRewards q
      | 2 => Action.stake name q
      | 3 => Action.unstake name q
      | 4 => Action.claim name
      | _ => Action.syncSlot
    ⟨height,Fin.ofNat 5 user,fun _ _ => auth == 1,cmd⟩
  | _ => ⟨0,0,fun _ _ => false,.syncSlot⟩

def row (v : FarmCustody.Venue 5) (s : Snapshot 5) : List Int :=
  let t := s.totals
  let i := s.farm.index
  let nums := [s.farm.slot,s.farm.budget,t.stake,t.distributed,t.funded,t.deposited,t.returned,
               t.resizes,s.payments.length,i.value,i.remainder,i.basis] ++
    ([0,1].flatMap fun a => (List.finRange 5).map (s.ledger.balance a))
  let ps : List Int := (List.range 6).flatMap fun k =>
    match find (toString k) s.positions with
    | none => List.replicate 6 (-1)
    | some (x,c) =>
      let p := c.position
      [x.val,p.stake,p.debt,p.carryDebt,p.accrued,p.claimed].map Int.ofNat
  nums.map Int.ofNat ++ ps ++ [FarmMargin.margin v opening s]

def evaluate : List (List Nat) → Json
  | [coin,tick,rate] :: rs =>
    if ht : 0 < tick then
      let v : FarmCustody.Venue 5 := ⟨0,0,coin,tick,ht,rate⟩
      let xs := rs.map req
      let start := initial opening 2
      let rows := (xs.foldl (fun (s,ys) r =>
          let t := FarmProgram.commit v s r
          (t,row v t :: ys)) (start,[])).2.reverse
      let a := FarmMonitor.audit v opening 2 xs
      let b := FarmMonitor.minimum v opening (FarmProgram.run v start (xs.take 20)) (xs.drop 20)
      Json.arr #[toJson rows,toJson a,toJson b]
    else Json.null
  | _ => Json.null

def main (args : List String) : IO Unit := do
  let inp ← IO.FS.readFile args.head!
  let parsed : List (List (List Nat)) ← IO.ofExcept ((Json.parse inp).bind fromJson?)
  IO.println (toJson (parsed.map evaluate)).compress
"""


class FarmReplay(unittest.TestCase):
    def test_rational_index(self):
        build_lean_modules("SoraSwap.FarmRefinement")
        cases, expected = zip(*histories())
        with TemporaryDirectory() as directory:
            program = Path(directory) / "Replay.lean"
            program.write_text(PROGRAM)
            data = Path(directory) / "inputs.json"
            data.write_text(json.dumps(cases))
            result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", program, data],
                                    cwd=FORMAL, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout[:1000] + result.stderr)
        for case, (actual, wanted) in enumerate(zip(json.loads(result.stdout), expected, strict=True)):
            for j, (row, reference) in enumerate(zip(actual[0], wanted[0], strict=True)):
                self.assertEqual(row, reference, (case, j, cases[case][j + 1]))
            self.assertEqual(actual[1:], wanted[1:], case)


if __name__ == "__main__":
    unittest.main()
