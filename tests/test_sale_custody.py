# SPDX-License-Identifier: Apache-2.0
"""Stress shared token and payment balances through closed-slot reuse.

The synthetic pair=true inputs allow incompatible pairs and an asset alias
to stress accounting. test_sale_pair.py enforces the fixed executor pair.
"""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_sale_lifecycle as proof
from lean_test_support import build_lean_modules


TRACE = """import SoraSwap.SaleCustody
open SoraSwap SoraSwap.SaleCustody SoraSwap.SaleCustody.Projection
open SoraSwap.SaleLifecycle.Projection SoraSwap.SaleIssuance.Projection

def f : Factory 3 :=
  ⟨0, fun i => ⟨1,0,2,6+i,7,50,20,5,unit,10,20,10+i,80⟩, 7⟩
def origin : Ledger.State 3 := ⟨fun _ => .absent, fun _ => 0, fun _ _ => 0⟩
def auth : Ledger.Admit 3 := fun _ _ => true
def supplied : SaleIssuance.Status 3 := ⟨1,true,false,1,90,99⟩

-- A witness for the inductive statement, including the initial ledger.
def first := (create (f.terms 1) (status supplied [] empty 1) auth origin).getD
  (row f origin empty 1)
def b1 := addSale empty 1 first.sale
def paid := (contribute (f.terms 1) auth (row f first.ledger b1 1) 2 true true true 3 10).getD first
def b2 := record b1 1 paid.sale
def closed := (request (config f) 11 2 1 false b2).getD b2

example : Safe f origin paid.ledger [1] closed := by
  have issued : History f origin first.ledger [1] b1 :=
    .create (a := supplied) (id := 1) (s := first) (auth := auth) .init rfl rfl
  have receipt : History f origin paid.ledger [1] b2 :=
    .pay (id := 1) (s := paid) (auth := auth) (buyer := 2)
      (height := 3) (paid := 10) (active := true) (fresh := true) (pair := true)
      issued (by simp) rfl
  apply History.safe (History.close (now := 11) (caller := 2) (id := 1)
    (byOwner := false) receipt (t := closed) rfl)
  intro a
  rfl

def exampleRun : Option (List Nat) := do
  let second ← create (f.terms 2) (status supplied [1] b1 2) auth first.ledger
  let two := addSale b1 2 second.sale
  let x ← contribute (f.terms 1) auth (row f second.ledger two 1) 2 true true true 3 10
  let xBook := record two 1 x.sale
  let y ← contribute (f.terms 2) auth (row f x.ledger xBook 2) 2 true true true 4 7
  let yBook := record xBook 2 y.sale
  let deny := contribute (f.terms 2) (fun _ _ => false) (row f y.ledger yBook 2)
    2 true true true 5 1
  let c ← request (config f) 11 2 1 false yBook
  let used := status supplied [2,1] c 1
  let tryClosed := contribute (f.terms 1) auth (row f y.ledger c 1) 2 true true true 6 1
  let admitThird := status supplied [2,1] c 3
  let third ← create (f.terms 3) admitThird auth y.ledger
  let (endBook,k) := tick (config f) 12 2 (addSale c 3 third.sale)
  let names := [3,2,1]
  let amount := fun a => [third.ledger.balance a 0, total f endBook a names]
  let phase := fun id => match (endBook.sale id).phase with
    | .collecting => 0 | .refundable => 1 | .ready d => d | .seeded => 2
  return [deny.isSome.toNat, used.fresh.toNat, tryClosed.isSome.toNat, admitThird.index,
    c.table.index 2, k, endBook.table.count, endBook.table.index 3, phase 1, phase 2, phase 3,
    third.ledger.balance 7 2] ++ amount 7 ++ amount 8 ++ amount 9
#eval exampleRun.getD []
"""


class SharedCustody(unittest.TestCase):
    def test_interleaved(self):
        build_lean_modules("SoraSwap.SaleCustody")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                input=TRACE, capture_output=True, text=True, cwd=ROOT / "formal")
        self.assertEqual(result.returncode, 0, result.stdout[:2000] + result.stderr)
        # The first issuance transfers 25 to the buyer, who spends 10 and 7.
        # Asset 7 backs both sales' payments as well as its own 25 held tokens.
        self.assertEqual(json.loads(result.stdout), [
            0, 0, 0, 2, 1, 2, 1, 1, 18, 1, 0, 25-10-7, 25+10+7, 42, 25, 25, 25, 25,
        ])

    def test_projection(self):
        model = proof.MODEL.with_name("SaleCustody.lean").read_text()
        proof.check_custody(model)
        for part in ("(f.terms i).owner.val", "(f.terms i).start", "(f.terms i).soft",
                     "(f.terms i).hard", "id ∉ names", "index := b.table.count + 1",
                     "b.sale id", "if x = id then s", "s.inventory + s.seed",
                     "then s.raised", "names.map"):
            with self.subTest(part=part):
                self.assertIn(part, model)
                with self.assertRaises(ValueError):
                    proof.check_custody(model.replace(part, "changed", 1))
