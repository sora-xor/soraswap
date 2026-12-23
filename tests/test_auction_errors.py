"""Synthetic first-failure, side, entrypoint and source-drift controls."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_auction_errors as proof
from lean_test_support import build_lean_modules


def lean(program):
    build_lean_modules("SoraSwap.AuctionErrors")
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=ROOT / "formal", text=True, capture_output=True, input="""
import SoraSwap.AuctionErrors
open SoraSwap SoraSwap.AuctionSettlement SoraSwap.AuctionScan
open SoraSwap.AuctionClose.Projection SoraSwap.AuctionErrors.Projection

def g : Grid := ⟨1000000,1000000,1,none,none⟩
def sample : Table where
  first := some 7
  name j := some (100 + j)
  hasOwner _ := true
  storedEpoch _ := some 9
  slot id := ⟨false,if id = 107 then 7 else 3,1000000,1⟩
def sides : Side := fun id => if id = 107 then 1 else 2
def missing := {sample with first := none}
def showResult (r : Except Cause Action) : List Nat :=
  match report r with
  | .ok a => [0, a.disable.toNat] ++ match a.write with
    | none => []
    | some (w,time) => [time,w.tick,w.matched,w.bids,w.asks]
  | .error label => code label :: match r with
    | .error (.index j) => [j]
    | .error (.owner j id) => [j,id,1]
    | .error (.epoch j id) => [j,id,2]
    | _ => []
""" + program)
    if run.returncode:
        raise AssertionError(run.stdout + run.stderr)
    return run.stdout


class AuctionErrors(unittest.TestCase):
    def test_guards_before_scan_and_raw_sides(self):
        lean("""
-- Missing definitions and index must not be inspected on any early exit.
def call := invoke missing sides 9 9 2 g
example : call false 0 12 11 false false = .error .inactive := by rfl
example : call true 2 12 11 false false = .ok ⟨none,true⟩ := by rfl
example : call false 1 12 11 false false = .error .early := by rfl
example : call true 1 12 11 false false = .ok ⟨none,false⟩ := by rfl
example : invoke missing sides 9 9 0 g true 1 12 12 false false =
    .ok ⟨some (blank g 0,12),true⟩ := by rfl
example : call false 1 12 12 false false = .error .base := by rfl
example : call true 1 12 12 true false = .error .quote := by rfl
example : call true 1 12 12 true true = .error .first := by rfl
example : showResult (call false 0 12 11 false false) = [7] := by decide +kernel
example : showResult (call false 1 12 11 false false) = [8] := by decide +kernel
example : showResult (call false 1 12 12 false false) = [35] := by decide +kernel
example : showResult (call true 1 12 12 true false) = [35] := by decide +kernel
example : showResult (call true 1 12 12 true true) = [28] := by decide +kernel

def mixed (s : Int) (native : Bool) :=
  showResult (invoke sample (fun id => if id = 109 then s else sides id)
    9 10 3 g native 1 12 12 true true)
example : mixed 2 true = [0,1,12,1000000,6,7,6] := by decide +kernel
example : mixed 1 false = [0,0,12,1000000,3,10,3] := by decide +kernel
example : mixed 0 false = [0,0,12,1000000,3,7,3] := by decide +kernel
example : mixed (-1) true = [0,1,12,1000000,3,7,3] := by decide +kernel
example : mixed 3 true = [0,1,12,1000000,3,7,3] := by decide +kernel
""")

    def test_first_error_across_mixed_rows_and_prices(self):
        # Distinct storage defects can share a nominal code. Compare the
        # location and failed field as well as the public label.
        observed = json.loads(lean("""
def probe (mode x y : Nat) : List Nat :=
  let tag := fun j => if j = 7 then x else y
  let t : Table := {sample with
    name := fun j => if tag j = 1 then none else some (100+j)
    hasOwner := fun id => !(tag (id-100) ∈ [2,4,5])
    storedEpoch := fun id => match tag (id-100) with
      | 2 | 3 | 5 => none
      | 6 => some 42
      | _ => some 9
    slot := fun id => if tag (id-100) = 5 then ⟨false,3,1,2⟩ else sample.slot id}
  let price := if mode = 0 then 500000 else 2000000
  let grid := {g with lower := price, upper := price + 2}
  let side := if mode = 0 then sides else fun _ => -3
  let r := invoke t side 9 9 2 grid (mode == 1) 1 12 13 true true
  match r with
  | .ok _ => []
  | .error _ => showResult r
#eval [0,1].flatMap fun mode => (List.range 7).flatMap fun x =>
  (List.range 7).map fun y => probe mode x y
"""))
        # From the source read order, 5 is inactive with no owner or
        # epoch and 6 has a different epoch. Neither can block a later read.
        for (_, x, y), actual in zip(product(range(2), range(7), range(7)), observed, strict=True):
            expected = []
            for index, tag in enumerate((x, y), 7):
                if tag == 1:
                    expected = [28, index]
                elif tag in (2, 4):
                    expected = [24, index, index + 100, 1]
                elif tag == 3:
                    expected = [24, index, index + 100, 2]
                if expected:
                    break
            self.assertEqual(expected, actual, (x, y))

    def test_exclusive_stop_and_budget(self):
        observed = json.loads(lean("""
def probe (stop bad : Nat) :=
  let t := {sample with name := fun j => if j = bad then none else some j}
  let r := invoke t sides 9 stop 2 g true 1 12 13 true true
  match r with
  | .ok _ => []
  | .error _ => showResult r
#eval [probe 7 7, probe 8 7, probe 70 70, probe 71 70, probe 72 71]
"""))
        self.assertEqual(observed, [[], [28, 7], [], [28, 70], []])

    def test_contract_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check("// reviewed\n" + source, model)
        owner = "require(OrderOwner.contains(order_id), EpochAuctionError::OrderMissing);"
        epoch = "require(OrderEpoch.contains(order_id), EpochAuctionError::OrderMissing);"
        first = "let scale = asset_scale(AuctionBaseAsset);"
        second = "let quote_scale = asset_scale(AuctionQuoteAsset);"
        key = "OrderEpoch.get(order_id).unwrap_or(0) == EpochId"
        live = "OrderStatus.get(order_id).unwrap_or(0) == 1"
        for old, new in (
            ("OrderMissing = 24", "OrderMissing = 28"),
            ("EpochNotActive = 7", "EpochNotActive = 30"),
            ("AssetDefinitionMissing = 35", "AssetDefinitionMissing = 40"),
            ("error enum EpochAuctionError", "error enum Other"),
            (owner + "\n        " + epoch, epoch + "\n        " + owner),
            (first + "\n        " + second, second + "\n        " + first),
            (live + "\n                && " + key, key + " && " + live),
            ("OrderOwner.contains(order_id)", "OrderEpoch.contains(order_id)"),
            ("OrderEpoch.contains(order_id)", "true"),
            ("EpochId).expect(EpochAuctionError::OrderIndexCorrupt",
             "EpochId).expect(EpochAuctionError::OrderMissing"),
            ("OrderByIndex.get(index).expect(EpochAuctionError::OrderIndexCorrupt",
             "OrderByIndex.get(index).expect(EpochAuctionError::OrderMissing"),
            ("OrderStatus.get(order_id).unwrap_or(0) == 1", "true"),
            ("OrderEpoch.get(order_id).unwrap_or(0) == EpochId", "true"),
            ("side == 2 && limit", "side != 1 && limit"),
            ("OrderSide.get(order_id).unwrap_or(0)", "OrderSide.get(order_id).unwrap_or(2)"),
            ("reject_before_deadline == 0", "reject_before_deadline == 1"),
            ("EpochStatus == 1, EpochAuctionError::EpochNotActive",
             "EpochStatus == 1, EpochAuctionError::EpochNotClosed"),
            ("asset_scale(AuctionBaseAsset)", "asset_scale(AuctionQuoteAsset)"),
            ("close_epoch_impl(0)", "close_epoch_impl(1)"),
            ("native_epoch_auction_close() authorize(Admin)", "native_epoch_auction_close() authorize(Entry)"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new, 1), model)

    def test_model_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        for old in ("OrderMissing => 24", ".base | .quote", ".index _ => .OrderIndexCorrupt",
                    ".owner j id", ".epoch j id", "if x.status ≠ 1", "side id = 2 ∧",
                    "then x.amount else 0", "j ≥ stop", "64 first", "read mid", "if native",
                    "else .error .early", "if base = false", "report :", "i < u → Readable",
                    "t.first = none ∧ f", "f = .epoch j id"):
            with self.subTest(old=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, "changed", 1))


if __name__ == "__main__":
    unittest.main()
