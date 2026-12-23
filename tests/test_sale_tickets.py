# SPDX-License-Identifier: Apache-2.0
"""Specialize the fixed-pair purchase witness to a named allocation."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_sale_payout as proof
from lean_test_support import build_lean_modules
from test_sale_pair import TRACE as FIXED_PAIR


TRACE = "import SoraSwap.SaleTickets\n" + FIXED_PAIR + """
open SaleTickets.Projection (Table issue put select)
open SalePayout.Projection (payout)

def ticket := issue (f.terms 1) 1 2 10
def table : Table 4 := put (fun _ => none) 42 ticket
def j : SaleTickets.Journal 4 := fun _ => []
theorem booked : SaleTickets.History f e table j :=
  .buy (k := 42) (id := 1) (buyer := 2) (paid := 10) (height := 3) (active := true)
    (s := row f first.ledger b1 1) (t := paid) (auth := auth) (pair := e.pair)
    .init issued.coherent rfl

def attempt (buyer : Fin 4) (now : Nat) :=
  payout (f.terms 1) (closed.sale 1) paid.ledger auth buyer now 1 (select ticket [] [] true)

example : attempt 1 19 = none := rfl
example : attempt 3 19 = none := rfl
example : attempt 2 18 = none := rfl

def returned := (attempt 2 19).getD (paid.ledger,closed.sale 1,0)
def receipt : SaleTickets.Credit 4 := ⟨true,2,7,10,paid.ledger,returned.1⟩
def next := SaleTickets.Projection.advance ticket true 10
def updated := put table 42 next
def entries := SaleTickets.append j 42 receipt

theorem refunded : SaleTickets.History f e updated entries :=
  .pay (k := 42) (now := 19) (tick := 1) (caller := 2) (auth := auth)
    (r := ticket) (q := 10) (refund := true) (s := closed.sale 1) (t := returned.2.1)
    (l := paid.ledger) (out := returned.1) (left := []) (right := []) booked rfl
    ((finished.safe initially).indexed.sound.backing 1) rfl (by decide) (by decide) trivial rfl

example : SaleTickets.Sound f next (entries 42) := SaleTickets.rights refunded rfl
example : returned.1.balance 7 2 = 25 := rfl
example : returned.1.balance 7 0 = 0 := rfl
example : updated 43 = none := rfl
example : SaleTickets.total false (entries 42) = 0 := rfl
example : SaleTickets.total true (entries 42) = 10 := rfl
example : SaleTickets.exactCredit f ticket.original receipt :=
  (SaleTickets.rights (key := 42) (r := next) refunded rfl).delivered receipt (by simp [entries,SaleTickets.append])
example : payout (f.terms 1) returned.2.1 returned.1 auth 2 100 1 (select next [] [] true) = none := rfl
example : purchase e none (f.terms 1) auth first 2 true (updated 42).isNone 3 10 = none :=
  SaleTickets.no_overwrite (m := updated) (key := 42) (r := next) rfl issued.coherent _ _ _ _ _ _ _
"""


class Tickets(unittest.TestCase):
    def test_match_buyer_and_refund_once(self):
        build_lean_modules("SoraSwap.SaleTickets")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=TRACE, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout[:1800] + result.stderr)

    def test_projection(self):
        model = proof.MODEL.with_name("SaleTickets.lean").read_text()
        proof.check_tickets(model)
        for part in ("k = key", "⟨id,buyer,paid", "a.buyer,left,item,right", "if refund then",
                     "if r.refunded then a.paid", "r.claimed + q", "refunded := true"):
            with self.subTest(part=part):
                self.assertIn(part, model)
                with self.assertRaises(ValueError):
                    proof.check_tickets(model.replace(part, "changed", 1))
