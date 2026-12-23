# SPDX-License-Identifier: Apache-2.0
"""Differential cases for buyer payouts and the owner's remaining inventory.

These are synthetic settlement snapshots. The allocation price and token
scale can vary independently of the 28-place create_token_sale route.
"""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_sale_payout as proof
from lean_test_support import build_lean_modules


HEADER = """import SoraSwap.SalePayout
open SoraSwap SoraSwap.Launchpad SoraSwap.SalePayout SoraSwap.SalePayout.Projection

def terms (aliasAssets : Bool) : SaleIssuance.Terms 3 :=
  ⟨1,0,2,7,if aliasAssets then 7 else 8,120,110,6,10^28,10,15,10,40⟩

def book (phase claimed refunded : Nat) : Sale :=
  let state := match phase with
    | 0 => Phase.collecting | 1 => Phase.ready 20 | 2 => Phase.seeded | _ => Phase.refundable
  ⟨state, [⟨15,100,claimed,refunded⟩],15,100,claimed,refunded,110-claimed,6⟩

def initialLedger (small : Bool) : Ledger.State 3 :=
  ⟨fun _ => .closed, fun _ => if small then 17 else 215,
   fun _ i => if i = 0 then (if small then 2 else 200) else if i = 1 then 6 else 9⟩

def sample (kind phase now tick claimed refunded : Nat) (caller : Fin 3)
    (aliasAssets reject small : Bool) : List Nat :=
  let c := terms aliasAssets
  let l := initialLedger small
  let s := book phase claimed refunded
  let a : Ticket 3 := ⟨2,[],⟨15,100,claimed,refunded⟩,[]⟩
  let r := match kind with
    | 0 => Request.claim a | 1 => Request.refund a | _ => Request.withdraw
  let op := payout c s l (fun _ _ => !reject) caller now tick r
  let (out,t,q) := op.getD (l,s,0)
  let repeatCall := payout c t out (fun _ _ => true) caller now tick (reread q r)
  [op.isSome.toNat, q, t.inventory, t.seed, t.claimed, t.refunded,
   (t.book.headD a.item).claimed, (t.book.headD a.item).refunded,
   out.balance 7 0, out.balance 7 1, out.balance 7 2,
   out.balance 8 0, out.balance 8 1, out.balance 8 2,
   out.supply 7, out.supply 8, (op.isSome && repeatCall.isSome).toNat]
"""


def cases():
    for kind in range(3):
        for phase in range(4):
            for height in (9, 10, 19, 20, 21, 39, 40, 41):
                for tick in (1, 5):
                    for alias in (True, False):
                        yield kind, phase, height, tick, 0, 0, 1 if kind == 2 else 2, alias, False, False
    for kind, phase in ((0, 2), (1, 1), (1, 3), (2, 1), (2, 2), (2, 3)):
        for claimed, refunded in ((0, 0), (35, 0), (100, 0), (0, 15)):
            for caller in range(3):
                for reject, small in ((False, False), (True, False), (False, True)):
                    yield kind, phase, 26, 5, claimed, refunded, caller, False, reject, small


def reference(kind, phase, now, tick, claimed, refunded, caller, alias, reject, small):
    inventory, seed, q = 110 - claimed, 6, 0
    balances = [[2 if small else 200, 6, 9] for _ in range(2)]
    refundable = phase == 3 or (phase == 1 and now > 20)
    if kind == 0 and caller == 2 and phase == 2 and not refunded:
        vested = min(100, max(0, now - 10) * 100 // (30 * tick) * tick)
        q = max(0, vested - claimed)
    if kind == 1 and caller == 2 and refundable and not (claimed or refunded):
        q = 15
    if kind == 2 and caller == 1 and (phase == 2 or refundable):
        q = inventory + seed - (100 - claimed if phase == 2 else 0)
    balance = balances[int(kind == 1 and not alias)]
    if reject or balance[0] < q:
        q = 0
    if q:
        balance[0] -= q
        balance[caller] += q
        if kind == 0:
            inventory -= q
            claimed += q
        elif kind == 1:
            refunded += q
        else:
            inventory, seed = inventory + seed - q, 0
    return [int(q > 0), q, inventory, seed, claimed, refunded, claimed, refunded,
            *balances[0], *balances[1], *[17 if small else 215]*2, 0]


def evaluate(program):
    build_lean_modules("SoraSwap.SalePayout")
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            input=HEADER + program, capture_output=True, text=True, cwd=ROOT / "formal")
    if result.returncode:
        raise AssertionError(result.stdout[:1000] + result.stderr)
    return json.loads(result.stdout)


class Payouts(unittest.TestCase):
    def test_balances_and_rejections(self):
        # Evaluate a list of inputs, keeping its expression depth small.
        entries = list(cases())
        args = ["(" + ",".join(str(v).lower() for v in row) + ")" for row in entries]
        groups = [",".join(args[i:i+60]) for i in range(0, len(args), 60)]
        actual = evaluate("""
def rows : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Fin 3 × Bool × Bool × Bool)) :=
  [""" + ",".join("[" + g + "]" for g in groups) + """]
#eval rows.flatten.map fun (k,p,t,u,c,r,i,a,x,z) => sample k p t u c r i a x z
""")
        for values, result in zip(entries, actual, strict=True):
            self.assertEqual(result, reference(*values), values)

    def test_free_stock_then_all_buyer_claims(self):
        actual = evaluate("""
def trace : Option (List Nat) := do
  let c := terms true
  let auth : Ledger.Admit 3 := fun _ _ => true
  let a : Ticket 3 := ⟨2,[],⟨15,100,0,0⟩,[]⟩
  let (l,s,w) ← payout c (book 2 0 0) (initialLedger false) auth 1 15 5 .withdraw
  let (m,t,p) ← payout c s l auth 2 21 5 (.claim a)
  let (out,u,q) ← payout c t m auth 2 40 5 (reread p (.claim a))
  return [w,s.inventory,s.seed,p,q,u.claimed,u.inventory,out.balance 7 0,out.balance 7 1,out.balance 7 2]
#eval trace.getD []
""")
        self.assertEqual(actual, [16, 100, 0, 35, 65, 100, 0, 84, 22, 109])

    def test_drift(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for old, new in (
            ("claim_allocation(Name allocation) authorize(AssetOps)", "claim_allocation(Name allocation) authorize(anyone)"),
            ("vested > claimed", "vested >= claimed"),
            ("vested - claimed", "vested + claimed"),
            ("AllocationClaimed[allocation] = vested", "AllocationClaimed[allocation] = amount"),
            ("AllocationRefunded[allocation] = 1", "AllocationRefunded[allocation] = 0"),
            ("AllocationBuyer.get(allocation).unwrap_or(FactoryOwner) ==", "AllocationBuyer.get(allocation).unwrap_or(FactoryOwner) !="),
            ("claim_inventory - reserved + seed_inventory", "claim_inventory + reserved + seed_inventory"),
            ("ClaimInventory[sale] = reserved", "ClaimInventory[sale] = zero_quantity()"),
            ("amount > zero_quantity(), SaleFactoryError::NothingWithdrawable", "amount >= zero_quantity(), SaleFactoryError::NothingWithdrawable"),
            ("mode: Rounding::floor", "mode: Rounding::ceil"),
            ("destination: context::authority()", "destination: FactoryOwner"),
            ("!seed_deadline_passed(sale: sale)", "seed_deadline_passed(sale: sale)"),
            ("Seeded[sale] = 1", "Seeded[sale] = 0"),
            ("FactoryWithdrawalOnly = 1;", "FactoryWithdrawalOnly = 1; AllocationRefunded[missing_name()] = 0;"),
            ("block_height() > SeedDeadlineSlot", "block_height() >= SeedDeadlineSlot"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new), model)
        for part in ("deadline < now", "p.refunded = 0", "s.phase = .refundable",
                     "caller = beneficiary c r", "asset c r", "inventory - keep", "s.claimed + q"):
            with self.subTest(part=part):
                self.assertIn(part, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(part, "changed", 1))
