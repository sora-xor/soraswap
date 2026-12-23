# SPDX-License-Identifier: Apache-2.0
"""Fixed launchpad pair, committed history and cache drift controls."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_sale_pair as proof
from lean_test_support import build_lean_modules


TRACE = """import SoraSwap.SalePair
open SoraSwap SoraSwap.SalePair SoraSwap.SalePair.Projection
open SoraSwap.SaleCustody.Projection SoraSwap.SaleLifecycle.Projection
open SoraSwap.SaleIssuance.Projection

def e : Executor 4 := ⟨⟨7,8⟩,3,1,0,2⟩
def f : Factory 4 := ⟨0, fun i => ⟨1,0,2,7+i,7,50,20,5,unit,10,20,10+i,80⟩,7⟩
def origin : Ledger.State 4 := ⟨fun a => if a = 7 then .closed else .absent,
  fun a => if a = 7 then 25 else 0, fun a i => if a = 7 ∧ i = 2 then 25 else 0⟩
def supplied : SaleIssuance.Status 4 := ⟨1,true,false,1,90,99⟩
def auth : Ledger.Admit 4 := fun _ _ => true

theorem initially : Ledger.Backed origin := by
  intro a
  by_cases same : a = 7
  · subst a; rfl
  · simp only [origin, same, false_and, ite_false]; rfl

def first := (create (f.terms 1) (status supplied [] empty 1) auth origin).getD
  (row f origin empty 1)
def b1 := addSale empty 1 first.sale
def buy (cache : Option Pair) (terms : SaleIssuance.Terms 4) :=
  purchase e cache terms auth (row f first.ledger b1 1) 2 true true 3 10
def paid := ((buy none (f.terms 1)).getD (first, e.pair)).1
def b2 := record b1 1 paid.sale
def closed := (request (config f) 11 2 1 false b2).getD b2

theorem issued : History e f origin first.ledger [1] b1 none :=
  .create (a := supplied) (id := 1) (s := first) (auth := auth) (.init rfl) rfl rfl

theorem sold : History e f origin paid.ledger [1] b2 (some e.pair) :=
  .pay (id := 1) (s := paid) (auth := auth) (buyer := 2)
    (height := 3) (paid := 10) (active := true) (fresh := true) issued (by simp) rfl

theorem finished : History e f origin paid.ledger [1] closed (some e.pair) :=
  .close (now := 11) (caller := 2) (id := 1) (byOwner := false) sold rfl

example : SaleCustody.Safe f origin paid.ledger [1] closed := finished.safe initially
example : Compatible e.pair (f.terms 1) := (finished.funded initially 1 (by decide)).2
example : paid.ledger.balance 7 2 = 15 := rfl
example : paid.ledger.balance 7 0 = 10 := rfl
example : paid.ledger.balance 8 0 = 25 := rfl
example : (closed.sale 1).phase = .ready 18 := rfl
example : closed.table.count = 0 := rfl
example : request (config f) 10 2 1 false b2 = none := rfl

-- A committed plan can also populate the cache before the first payment.
example : History e f origin paid.ledger [1] closed (some e.pair) := by
  have warm : History e f origin first.ledger [1] b1 (some e.pair) :=
    .configure (id := 1) (caller := 1) (payment := 2) (tokens := 1) issued (by simp) rfl
  have bought : History e f origin paid.ledger [1] b2 (some e.pair) :=
    .pay (id := 1) (s := paid) (auth := auth) (buyer := 2)
      (height := 3) (paid := 10) (active := true) (fresh := true) warm (by simp) rfl
  exact .close (now := 11) (caller := 2) (id := 1) (byOwner := false) bought rfl

example : configure e none (f.terms 1) first.sale 2 2 1 = none := rfl
example : configure e none (f.terms 1) first.sale 1 0 1 = none := rfl
example : configure e none (f.terms 1) first.sale 1 2 0 = none := rfl
example : configure e none (f.terms 2) first.sale 1 2 1 = none := rfl
example : purchase e none (f.terms 1) (fun _ _ => false)
    (row f first.ledger b1 1) 2 true true 3 10 = none := rfl

-- A second issue is admissible with a different token. The ordinary
-- transfer would succeed but the pair check rejects both cache states.
def later := { supplied with height := 11 }
def second := (create (f.terms 2) (status later [1] closed 2) auth paid.ledger).getD first
def b3 := addSale closed 2 second.sale
example : History e f origin second.ledger [2,1] b3 (some e.pair) :=
  .create (a := later) (id := 2) (s := second) (auth := auth) finished rfl rfl
example : (contribute (f.terms 2) auth (row f second.ledger b3 2) 2 true true true 11 1).isSome
    = true := rfl
example : purchase e (some e.pair) (f.terms 2) auth (row f second.ledger b3 2)
    2 true true 11 1 = none := rfl
example : purchase e none (f.terms 2) auth (row f second.ledger b3 2)
    2 true true 11 1 = none := rfl
example : buy none { f.terms 1 with payment := 8, token := 7 } = none := rfl
example : buy (some e.pair) { f.terms 1 with payment := 8 } = none := rfl
example : buy none { f.terms 1 with token := 7 } = none := rfl
example : setup { e with pair := ⟨7,7⟩ } = none := rfl
example : setup { e with guardian := 0 } = none := rfl
example : setup { e with factory := 3 } = none := rfl
example : ¬Coherent e (some ⟨7,7⟩) := by
  intro h
  have bad := h.correct
  simp [e] at bad
"""


class FixedPair(unittest.TestCase):
    def test_trace(self):
        build_lean_modules("SoraSwap.SalePair")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                input=TRACE, capture_output=True, text=True, cwd=ROOT / "formal")
        self.assertEqual(result.returncode, 0, result.stdout[:2300] + result.stderr)

    def test_projection(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for part in ("e.pair.base ≠ e.pair.quote", "e.factory ≠ e.account", "cache.getD e.pair",
                     "c.payment = p.base", "c.token = p.quote", "caller ≠ c.owner", "0 < tokens",
                     "let p ← checkPair e cache c", "buyer active fresh true height paid",
                     "setup e = some e.pair", "purchase e cache (f.terms id)", "s.sale) (some p)"):
            with self.subTest(part=part):
                self.assertIn(part, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(part, "changed", 1))

    def test_factory(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        for old, new in (
            ("SeedExecutorContract = executor_contract", "SeedExecutorContract = bytes()"),
            ("if !ExecutorBaseAsset.contains", "if ExecutorBaseAsset.contains"),
            ("ExecutorQuoteAsset[SeedExecutorContract] = quote_asset",
             "ExecutorQuoteAsset[SeedExecutorContract] = base_asset"),
            ("PaymentAsset.get(sale) == ExecutorBaseAsset", "SaleAsset.get(sale) == ExecutorBaseAsset"),
            ("SaleAsset.get(sale) == ExecutorQuoteAsset", "SaleAsset.get(sale) != ExecutorQuoteAsset"),
            ("assert_seed_pair(sale: sale);\n        let next_raised", "let next_raised"),
            ("assert_seed_pair(sale: sale);\n        require(", "require("),
            ("SeedPaymentAmount[sale] = payment_amount", "SeedPaymentAmount[sale] = sale_amount"),
            ("payment_amount > zero_quantity() && sale_amount", "payment_amount >= zero_quantity() && sale_amount"),
        ):
            with self.subTest(part=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new, 1), model)

    def test_executor(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        executor = proof.EXECUTOR.read_text()
        for old, new in (
            ("base_asset != quote_asset", "base_asset == quote_asset"),
            ("guardian != sale_factory_account", "guardian != executor_account"),
            ("BaseAsset = base_asset", "BaseAsset = quote_asset"),
            ("QuoteAsset = quote_asset", "QuoteAsset = base_asset"),
            ("BaseAsset,\n            QuoteAsset,", "QuoteAsset, BaseAsset,"),
            ("SeedCount = SeedCount + 1", "BaseAsset = QuoteAsset; SeedCount = SeedCount + 1"),
        ):
            with self.subTest(part=old):
                self.assertIn(old, executor)
                with self.assertRaises(ValueError):
                    proof.check(source, model, executor.replace(old, new, 1))
