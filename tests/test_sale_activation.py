# SPDX-License-Identifier: Apache-2.0
"""Independent checks for launchpad activation, including last-leg rollback."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_sale_activation as proof
from lean_test_support import build_lean_modules

HEADER = """import SoraSwap.SaleInventory
open SoraSwap SoraSwap.SaleActivation.Projection

def side : Liquidity.Side := ⟨0,0,0,0,[],⟨0,0,0⟩,[]⟩
def initial : Ledger.State 5 :=
  ⟨fun _ => .closed, fun a => if a == 7 then 100 else 70,
    fun a i => if i != 0 then 0 else if a == 7 then 100 else 70⟩

"""

PROGRAM = HEADER + """def sample (k : Nat) : List Nat :=
  let c : SaleIssuance.Terms 5 := ⟨4,0,if k == 1 then 2 else 3,8,7,70,50,20,2*10^28,50,100,10,70⟩
  let phase := match k with
    | 3 => Launchpad.Phase.collecting | 4 => .seeded | 5 => .refundable | _ => .ready 20
  let s : Launchpad.Sale := ⟨phase,[⟨100,50,0,0⟩],100,50,0,0,if k == 6 then 49 else 50,20⟩
  let e : Route 5 :=
    ⟨if k == 7 then 3 else 4, 1, if k == 8 then 3 else 0, if k == 9 then 0 else 1,
     2, if k == 10 then 5 else 7, if k == 11 then 5 else 8, 12,
     if k == 12 then 21 else 20, k != 13, k == 14⟩
  let amount := match k with | 2 => 100 | 15 => 0 | 16 => 101 | _ => 30
  let quote := match k with | 17 => 0 | 18 => 21 | _ => 20
  let r : Liquidity.Request :=
    ⟨amount,quote,if k == 19 then 4 else 1,1,10^28,0,if k == 20 then 25 else 0,
     if k == 21 then 1 else 0,if k == 22 then 13 else 12,if k == 23 then 11 else 12⟩
  let issuer : Ledger.Admit 5 := fun _ o => k != (if o.asset == 7 then 24 else 25)
  let pool : Ledger.Admit 5 := fun _ o => k != (if o.asset == 7 then 26 else 27)
  let treasury : Ledger.Admit 5 := fun _ _ => k != 28 && k != 2
  let result := activate c s e r side side initial issuer pool treasury
  let (t,l,shares) := commit s initial r result
  let balances := fun a => (List.finRange 5).map (l.balance a)
  [result.isSome.toNat,shares,t.inventory,t.seed,t.raised,l.supply 7,l.supply 8] ++
    balances 7 ++ balances 8
#eval (List.range 29).map sample
"""


class Activation(unittest.TestCase):
    def test_commit_and_rollback(self):
        build_lean_modules("SoraSwap.SaleActivation")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                input=PROGRAM, cwd=ROOT / "formal", text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout[:1500] + result.stderr)
        rows = json.loads(result.stdout)
        self.assertEqual(len(rows), 29)
        for kind, row in enumerate(rows):
            if kind <= 2:
                paid = 100 if kind == 2 else 30
                base = [0, 0, paid, 0, 0]
                base[2 if kind == 1 else 3] += 100 - paid
                expected = [1, paid+20, 50, 0, 100, 100, 70, *base, 50, 0, 20, 0, 0]
            else:
                expected = [0, 0, 49 if kind == 6 else 50, 20, 100, 100, 70,
                            100, 0, 0, 0, 0, 70, 0, 0, 0, 0]
            self.assertEqual(row, expected, kind)

    def test_drift(self):
        args = [proof.FACTORY.read_text(), proof.EXECUTOR.read_text(), proof.MODEL.read_text(),
                proof.liquidity.POOL.read_text()]
        proof.check(*args)
        for i, original, replacement in (
            (0, "SeedPaymentAmount[sale] = payment_amount", "SeedPaymentAmount[sale] = sale_amount"),
            (0, "min_out: quote_amount", "min_out: base_amount"),
            (0, "seed_liquidity(Name sale) authorize(AssetOps)", "seed_liquidity(Name sale) authorize(anyone)"),
            (0, "amount: proceeds", "amount: base_amount"),
            (1, "assert_sale_factory();", ""),
            (1, "assert_not_paused();", ""),
            (1, "asset: QuoteAsset", "asset: BaseAsset"),
            (1, "amount: min_out", "amount: amount_in"),
            (1, "min_out: min_out", "min_out: amount_in"),
            (1, "source: SaleFactoryContractAccount", "source: ExecutorOwner"),
            (2, "e.now ≤ deadline", "e.now < deadline"),
            (2, "c.token = e.quote", "c.token = e.base"),
            (2, "s.inventory ≥ s.sold", "True"),
            (2, "Ledger.run poolAuth funded", "Ledger.run poolAuth l"),
            (2, "Ledger.run saleAuth added", "Ledger.run saleAuth l"),
            (3, "provider: LaunchpadExecutorAccount", "provider: VaultAccount"),
        ):
            with self.subTest(original=original):
                self.assertIn(original, args[i])
                modified = args.copy()
                modified[i] = modified[i].replace(original, replacement)
                with self.assertRaises(ValueError):
                    proof.check(*modified)

    def test_complete_sale(self):
        build_lean_modules("SoraSwap.SaleInventory")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                input=COMBINED, cwd=ROOT / "formal", text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout[:1300] + result.stderr)
        scenarios, (inventory,) = json.loads(result.stdout)
        self.assertEqual(len(scenarios), 8)
        for kind, row in enumerate(scenarios):
            if kind not in (0, 1):
                # Failure even after a successful top-up must retain the open
                # index and all initial inventory, both balances and the plan.
                self.assertEqual(row, [0, 1, 1, 50, 20, 100, 70, 5], kind)
            else:
                self.assertEqual(row, [50, 0, 0, 55 if kind == 0 else 50, 0,
                                       0, 55 if kind == 0 else 50, 0 if kind == 0 else 5,
                                       50, 5 if kind == 0 else 0, 50, 0, 5], kind)
        self.assertEqual(inventory, [1, 1, 1, 0, 0, 0, 0, 0])

    def test_deposit_drift(self):
        source = proof.FACTORY.read_text()
        model = proof.MODEL.read_text()
        executor = proof.EXECUTOR.read_text()
        for old, new in (
            ("SeedInventory.get(sale).unwrap_or(zero_quantity()) + amount",
             "SeedInventory.get(sale).unwrap_or(zero_quantity()) - amount"),
            ("ClaimInventory.get(sale).unwrap_or(zero_quantity()) + amount",
             "ClaimInventory.get(sale).unwrap_or(zero_quantity()) - amount"),
            ("if claim_inventory_amount > zero_quantity()", "if claim_inventory_amount >= zero_quantity()"),
            ("deposit_seed_inventory(Name sale, quantity amount) authorize(AssetOps)",
             "deposit_seed_inventory(Name sale, quantity amount) authorize(anyone)"),
        ):
            self.assertIn(old, source)
            with self.assertRaises(ValueError):
                proof.check(source.replace(old, new), executor, model)
        inventory = proof.MODEL.with_name("SaleInventory.lean").read_text()
        for part in ("seed = false", "caller = c.owner", "c.token", "then amount else 0",
                     "e.caller e.now", "closed id saleAuth", "posted execAuth"):
            self.assertIn(part, inventory)
            with self.assertRaises(ValueError):
                proof.check(source, executor, model, inventory=inventory.replace(part, "changed", 1))


COMBINED = HEADER + """
open SoraSwap.SaleCustody.Projection SoraSwap.SaleLifecycle.Projection
open SoraSwap.SaleInventory.Projection (deposit finalize)
open SoraSwap.SalePayout.Projection (Ticket payout)

def c : SaleIssuance.Terms 5 := ⟨4,0,4,8,7,75,50,20,2*10^28,50,100,10,70⟩
def f : Factory 5 := ⟨0,fun _ => c,10⟩
def s : Launchpad.Sale := ⟨.collecting,[⟨100,50,0,0⟩],100,50,0,0,50,20⟩
def sales := addSale empty 1 s
def l : Ledger.State 5 :=
  ⟨fun _ => .closed, fun a => if a == 7 then 100 else 75,
   fun a i => if a == 7 then (if i == 0 then 100 else 0)
     else if i == 0 then 70 else if i == 4 then 5 else 0⟩
def yes : Ledger.Admit 5 := fun _ _ => true
def full (k : Nat) : List Nat :=
  let e : Route 5 := ⟨if k == 2 then 3 else 4,1,0,1,2,7,8,12,10,k != 3,false⟩
  let r : Liquidity.Request := ⟨30,20,1,1,10^28,0,0,0,12,12⟩
  let size := if k == 1 then 0 else if k == 4 then 6 else 5
  let host : Ledger.Admit 5 := fun _ op => k != (if op.asset == 8 then 5 else 7)
  let result := finalize f l sales 1 e r side side size yes (fun _ _ => k != 6) host
  let (out,b,shares) := SaleInventory.Projection.commit l sales result
  let t := b.sale 1
  let view := [shares,b.table.count,b.table.index 1,t.inventory,t.seed,
    out.balance 7 0,out.balance 8 0,out.balance 8 4]
  if result.isNone then view else
    let (mid,u,w) := (payout c t out yes 4 10 1 .withdraw).getD (out,t,0)
    let a : Ticket 5 := ⟨3,[],⟨100,50,0,0⟩,[]⟩
    let (last,v,p) := (payout c u mid yes 3 70 1 (.claim a)).getD (mid,u,0)
    view ++ [u.inventory,w,p,v.inventory,last.balance 8 4]
def eligible : List Nat :=
  let seededSale := { s with phase := Launchpad.Phase.seeded }
  let check := fun row user seed q => (deposit c row l yes user seed q).isSome.toNat
  [check s 4 false 5, check s 4 true 5, check seededSale 4 false 5,
    check seededSale 4 true 5, check s 3 false 5, check s 4 false 0,
    check s 4 true 0, check s 4 false 6]
#eval [(List.range 8).map full, [eligible]]
"""
