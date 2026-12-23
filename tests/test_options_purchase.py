"""Compare entry premiums, guards and the resulting writer and buyer balances."""
from fractions import Fraction
from itertools import product
import json
from math import ceil
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_options_purchase as proof
from lean_test_support import build_lean_modules


# Current open notional, requested amount, capacity, tick, premium,
# collateral multiplier, activation, deactivation, pause, surcharge.
CASES = [
    [0, 7999, 10000, 1, 300, 10000, 8000, 6000, 9500, 1500],
    [0, 8000, 10000, 1, 300, 10000, 8000, 6000, 9500, 1500],
    [0, 6000, 10000, 1, 300, 10000, 8000, 6000, 9500, 1500],
    [0, 6001, 10000, 1, 300, 10000, 8000, 6000, 9500, 1500],
    [50, 350, 500, 10, 10000, 10500, 8000, 8000, 10000, 10000],
    [0, 100, 100, 1, 10000, 10000, 0, 0, 10000, 0],
    [0, 101, 200, 10, 5000, 10000, 0, 0, 10000, 100],
    [0, 101, 200, 10, 5000, 11000, 0, 0, 10000, 100],
    [0, 1, 10000, 1, 9999, 15000, 1, 0, 10000, 10000],
    [0, 0, 10000, 1, 10000, 10000, 10, 10, 10000, 1],
    [1, 10**28, 10**28, 1, 10000, 20000, 5000, 1000, 10000, 3333],
    *[[1, 95 * 10**27 + delta, 100 * 10**27, 1, 967, 17000, 8000, 6000, 9500, 300]
      for delta in (-2, -1, 0, 1)],
    [0, 9500, 10000, 100, 333, 10000, 8000, 6000, 9500, 9999],
    [0, 9501, 10000, 100, 333, 12000, 8000, 6000, 9500, 9999],
]
BANK = 10**33


def reference(row, active, mode):
    current, q, maximum, tick, rate, mult, on, off, pause, bump = row
    used = ceil(Fraction((current + q) * 10000, maximum))

    def charge(value, bps):
        return int(Fraction(value * bps, 10000 * tick)) * tick

    base = charge(q, rate)
    premium = base + (charge(base, bump) if active else 0)
    locked = charge(q, mult)
    accept = (mode in (0, 1, 2) and q > 0 and premium > 0 and q <= locked
              and current + q <= maximum and (current + q) * 10000 <= maximum * pause)
    if not accept:
        return [used, premium, locked, 0]
    next_active = on > 0 and (used >= on or (used > off and active))
    return [used, premium, locked, 1, int(next_active), BANK - premium, BANK + current + premium,
            current + locked, BANK + premium - locked, current + q]


PROGRAM = """import SoraSwap.OptionsPurchase
open SoraSwap OptionsCustody.Projection OptionsPurchase.Projection
def bank : Nat := 10^33
def runPurchase (args : List Nat) (active : Bool) (mode : Nat) : List Nat :=
  match args with
  | [total,q,maximum,tick,rate,mult,start,stop,pause,bump] =>
    let kind := if mode = 1 then 2 else if mode = 13 then 3 else 1
    let ctx : Context := ⟨mode != 3, mode != 4, mode == 5, mode == 6,
      if mode = 7 then 3 else 2, 2, if mode = 8 then 9 else 8,
      if mode = 9 then 0 else if mode = 10 then 1000000000 else if mode = 2 then 999999999 else 1⟩
    let s : Series := ⟨kind, if mode = 11 then 0 else 1, 9, maximum, rate, mult, tick,
                        ⟨start,stop,pause,bump⟩, active⟩
    let ledger : Ledger.State 3 := ⟨fun _ => .unlimited, fun a => if a = 0 then 2*bank+total else 0,
      fun a w => if a != 0 then 0 else if w = 0 then bank+total else if w = 2 then bank else 0⟩
    let rows : Fin 2 → Option (Ticket 3 1) := fun k =>
      if total > 0 ∧ k = 1 then some ⟨2,0,total,total,1,0,false⟩ else none
    let f : Factory 3 1 2 :=
      ⟨ledger, ⟨fun _ => ⟨some 1, bank, total⟩, rows, total, bank, if total > 0 then 1 else 0, 0⟩⟩
    let out := purchase ⟨0,1,0⟩ (fun _ _ => mode != 14) f 2 0 0 ctx s
      (if mode = 12 then 2 else kind) q
    [utilisation (total+q) maximum, premium s q, collateral s q] ++
      match out with
      | none => [0]
      | some (next, enabled) =>
        [1, enabled.toNat, next.ledger.balance 0 2, next.ledger.balance 0 0, next.book.reserved,
         next.book.free, (next.book.seats 0).notional]
  | _ => []
"""


ROUND_TRIP = """import SoraSwap.OptionsLifecycle
open SoraSwap OptionsCustody.Projection OptionsPurchase.Projection OptionsExercise.Projection
def roundTrip (kind : Nat) (mark : Int) : Option (List Nat) := do
  let c : Config 5 := ⟨0,1,0⟩
  let a : Ledger.Admit 5 := fun _ _ => true
  let f : Factory 5 1 1 := empty
    ⟨fun _ => .unlimited, fun coin => if coin = 0 then 3000 else 0,
      fun coin w => if coin != 0 then 0 else if w = 3 then 2000 else if w = 2 then 1000 else 0⟩ 1 1
  let ready ← execute c a f 3 (.fund 0 1500)
  let s : Series := ⟨kind,1,10,2000,500,12000,10,⟨8000,6000,9500,1500⟩,false⟩
  let (bought,_) ← purchase c a ready 2 0 0 ⟨true,true,false,false,0,0,8,1⟩ s kind 1000
  let beforeClose ← execute c a bought 3 (.withdraw 0 100)
  let t := OptionsLifecycle.terms s 10000
  let row ← if kind = 1 then
      post t ⟨4,4,true,false,9,1⟩ (start 0) (beforeClose.book.positions 0) ⟨9,1,.mark 13000⟩
    else some (start 0)
  let result := if kind = 1 then Final.shout mark else Final.outperformance 0 0 mark 0
  let mature ← post t ⟨4,4,true,false,10,1⟩ (visit t 10 row) (beforeClose.book.positions 0)
    ⟨10,2,.final result⟩
  let paid ← exercise c a beforeClose 0 t ⟨1,4,false,true,20,1⟩ mature .expired
  let released ← execute c a paid 1 (.refund 0 true)
  let replay := exercise c a released 0 t ⟨2,4,false,true,21,1⟩ mature .expired
  return [bought.book.premiums, beforeClose.book.reserved, paid.book.settled,
          paid.book.free, paid.book.reserved, released.ledger.balance 0 0,
          released.ledger.balance 0 2, released.ledger.balance 0 3, replay.isSome.toNat]
#eval [roundTrip 1 11000, roundTrip 1 40000, roundTrip 2 5000, roundTrip 2 (-1), roundTrip 2 20000
  ].map fun x => x.getD []
"""


class PurchaseTests(unittest.TestCase):
    def test_round_trip(self):
        build_lean_modules("SoraSwap.OptionsLifecycle")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=ROUND_TRIP, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout[:900] + result.stderr)
        self.assertEqual(json.loads(result.stdout), [
            [50, 1200, paid, 1450 - paid, 0, 0, 950 + paid, 2050 - paid, 0]
            for paid in (300, 1200, 600, 0, 1200)
        ])

    def test_purchase(self):
        build_lean_modules("SoraSwap.OptionsPurchase")
        program = PROGRAM + f"""#eval ({CASES} : List (List Nat)).flatMap fun row =>
  [false,true].flatMap fun active => (List.range 15).map (runPurchase row active)
"""
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=program, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout[:900] + result.stderr)
        rows = product(CASES, (False, True), range(15))
        for (row, active, mode), observed in zip(rows, json.loads(result.stdout), strict=True):
            with self.subTest(row=row, active=active, mode=mode):
                self.assertEqual(observed, reference(row, active, mode))
        self.assertEqual(reference(CASES[6], False, 0)[3], 0)
        self.assertEqual(reference(CASES[7], False, 0)[3], 1)

    def test_guards_and_binding(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for old, new in [
            ("OptFactoryWithdrawalOnly == 0", "true"), ("OptFactoryAutomationSafeMode == 0", "true"),
            ("OptFactoryAutomationBacklog <=", "OptFactoryAutomationBacklog <"),
            ("OptFactorySeriesKind.contains(series_id)", "true"),
            ("context::block_height() < OptFactorySeriesExpirySlot", "0 < OptFactorySeriesExpirySlot"),
            ("scale: 12", "scale: 11"), ("Rounding::ceil", "Rounding::floor"),
            ("ratio * 10_000", "ratio * 1_000"), ("utilisation >= activate", "utilisation > activate"),
            ("utilisation <= deactivate", "utilisation < deactivate"),
            ("activate == 0", "activate != 0"), ("amount: base,", "amount: notional,"),
            ("OptFactorySeriesBumpActive[series_id] = 1", "OptFactorySeriesBumpActive[series_id] = 0"),
            ("bump_percent_bps <= 10_000", "bump_percent_bps <= 20_000"),
            ("next_utilisation <= pause_threshold", "true"), ("expected_kind: 2", "expected_kind: 1"),
            ("next_open <= OptFactorySeriesMaxNotional", "next_open < OptFactorySeriesMaxNotional"),
            ("OptFactoryNextPositionId < 1_000_000_000", "true"),
            ("Rounding::floor", "Rounding::ceil"), ("OptFactoryWithdrawalOnly = 0", "OptFactoryWithdrawalOnly = 1"),
            ("current_backlog <= OptFactoryAutomationBacklogCap", "true"),
            ("OptFactorySeriesUtilisationBps[series_id] = utilisation", "OptFactorySeriesUtilisationBps[series_id] = 0"),
        ]:
            with self.subTest(contract=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new), model)
        for token in ("ctx.assetOps", "ctx.registered", "ctx.backlog ≤", "expected = 2", "ctx.now <",
                      "q ≤ collateral", "amount base", "g.activate > 0", "1000000000000", "u ≤ g.deactivate",
                      "current + q", "s.active then", "guard (allowed", "auth f who (.buy", "return (result, update"):
            with self.subTest(model=token):
                self.assertIn(token, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(token, "false"))


if __name__ == "__main__":
    unittest.main()
