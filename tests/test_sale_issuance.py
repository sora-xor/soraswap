"""Independent rational quotes and ledger fixtures for newly issued sale tokens."""
from fractions import Fraction
import json
import math
from pathlib import Path
import subprocess
import sys
from typing import NamedTuple
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_sale_issuance as proof
from lean_test_support import build_lean_modules

U = 10**28


class Case(NamedTuple):
    supply: int = 10 * U
    claims: int = math.ceil(Fraction(20 * U, 3))
    seed: int = U
    price: int = 3 * U
    soft: int = 5 * U
    hard: int = 20 * U
    start: int = 70
    finish: int = 80
    index: int = 64
    caller: int = 1
    treasury: int = 2
    status: int = 0  # 1 withdrawal only, 2 existing sale
    reject: int = 0  # 1 register, 2 mint, 3 treasury, 4 payment, 5 existing token
    first: int = 4 * U
    second: int = 6 * U
    buyer: int = 2
    height: int = 69
    flag: int = 0  # 1 withdrawal only, 2 duplicate allocation, 3 wrong pair, 4 closed


def examples():
    c = Case()
    for field, values in (
        ("supply", (0, c.claims + U - 1, c.claims + U, c.claims + U + 1)),
        ("claims", (0, c.claims - 1, c.claims + 1)), ("seed", (0, c.supply)),
        ("soft", (0, c.hard, c.hard + 1)), ("price", (0,)),
        ("start", (49, 50, 51, 71)), ("finish", (69, 70, 71)),
        ("index", (0, 1, 65)), ("caller", (0, 2)), ("treasury", (0, 1)),
        ("status", (1, 2)), ("reject", range(1, 6)), ("buyer", (0, 1)),
        ("height", (70, 71)), ("flag", range(1, 5)),
        ("second", (0, 1, 2, 3, 4, 7 * U, 7 * U + 1)),
    ):
        for value in values:
            yield c._replace(**{field: value})
    # No residual transfer when inventory consumes the entire supply.
    yield c._replace(supply=c.claims + U, reject=3)
    for first in (0, 4 * U, 20 * U):
        for delta in (-1, 0, 1):
            yield c._replace(first=first, second=max(0, c.hard - first + delta), buyer=1)
    for price in (1, 2, 3, U - 1, U, U + 1, 2 * U, 7 * U + 1):
        hard = 9 if price < U // 2 else 20 * U
        need = math.ceil(Fraction(hard * U, price))
        for short in (0, 1):
            for payment in (1, hard // 2, hard - 1):
                yield c._replace(price=price, soft=1, hard=hard, claims=need-short, supply=need+U+1,
                                 first=payment, second=hard-payment, buyer=1)


def reference(c):
    # Factory, owner and third party. The factory holds unrelated payment funds.
    cash = [11 * U, 30 * U, 7 * U]
    retained = c.claims + c.seed
    approved = (c.caller == 1 and not c.status and c.treasury != 0 and 1 <= c.index <= 64
                and 50 < c.start <= 70 and c.start < c.finish and 0 < c.soft <= c.hard
                and c.price > 0 and c.claims >= math.ceil(Fraction(c.hard * U, c.price))
                and 0 < c.supply and retained <= c.supply)
    issued = approved and c.reject not in (1, 2, 5) and (c.reject != 3 or retained == c.supply)
    tokens = [0, 0, 0]
    if issued:
        tokens[0], tokens[c.treasury] = retained, c.supply - retained
    book = []

    def ledger():
        return [int(issued or c.reject == 5), sum(tokens), *tokens, sum(cash), *cash]

    def state():
        return [c.supply, c.claims, c.seed, sum(x[0] for x in book), sum(x[1] for x in book),
                0, 0, *[v for row in book for v in row]]

    before = [int(approved), int(issued)] + ledger()
    if not issued:
        return [before, [], []]
    before += state()

    def pay(buyer, amount, height, flags):
        bought = math.floor(Fraction(amount * U, c.price))
        accepted = (buyer != 0 and c.reject != 4 and not flags and height < c.start and bought > 0
                    and amount <= cash[buyer] and amount + sum(x[0] for x in book) <= c.hard)
        if accepted:
            cash[buyer] -= amount
            cash[0] += amount
            book.insert(0, [amount, bought, 0, 0])
        return [int(accepted)] + ledger() + state()

    return [before, pay(1, c.first, 50, 0), pay(c.buyer, c.second, c.height, c.flag)]


PROGRAM = """
import SoraSwap.SaleIssuance
open SoraSwap SoraSwap.SaleIssuance SoraSwap.SaleIssuance.Projection

def ledger (l : Ledger.State 3) : List Nat :=
  let policy := match l.policy 7 with
    | .absent => 0
    | .closed => 1
    | _ => 999
  [policy, l.supply 7, l.balance 7 0, l.balance 7 1, l.balance 7 2,
   l.supply 8, l.balance 8 0, l.balance 8 1, l.balance 8 2]

def fields (s : State 3) : List Nat :=
  [s.initialSupply, s.sale.inventory, s.sale.seed, s.sale.raised, s.sale.sold,
    s.sale.claimed, s.sale.refunded] ++ s.sale.book.flatMap fun a => [a.paid, a.bought, a.claimed, a.refunded]

def evaluate (supply claims seed price soft hard start finish index : Nat) (caller treasury : Fin 3)
    (status reject first second : Nat) (buyer : Fin 3) (height flag : Nat) : List (List Nat) :=
  let c : Terms 3 := ⟨1,0,treasury,7,8,supply,claims,seed,price,soft,hard,start,finish⟩
  let a : Status 3 := ⟨caller, status != 1, status != 2, 50, 20, index⟩
  let auth : Ledger.Admit 3 := fun _ op => match op.action with
    | .registerOnce => reject != 1
    | .mint .. => reject != 2
    | .transfer .. => if op.asset == 7 then reject != 3 else reject != 4
    | _ => false
  let l : Ledger.State 3 := ⟨fun x => if x == 7 && reject != 5 then .absent else .closed,
    fun x => if x == 8 then 48 * 10^28 else 0,
    fun x i => if x == 8 then (if i == 0 then 11 else if i == 1 then 30 else 7) * 10^28 else 0⟩
  let valid := approved c a
  let issued := create c a auth l
  let out := if valid then Ledger.commit auth l (issue c) else l
  let before := [valid.toNat, issued.isSome.toNat] ++ ledger out
  match issued with
  | none => [before, [], []]
  | some s =>
    if ledger out != ledger s.ledger ||
        (Ledger.step (fun _ _ => true) s.ledger ⟨7, .mint 1 1⟩).isSome then [[999]] else
    let one := contribute c auth s 1 true true true 50 first
    let t := one.getD s
    let input := if flag == 4 then { t with sale := { t.sale with phase := .refundable } } else t
    let two := contribute c auth input buyer (flag != 1) (flag != 2) (flag != 3) height second
    let u := two.getD input
    [before ++ fields s, one.isSome.toNat :: (ledger t.ledger ++ fields t),
      two.isSome.toNat :: (ledger u.ledger ++ fields u)]
"""


class SaleIssuance(unittest.TestCase):
    def test_issuance_rollback_and_contributions(self):
        build_lean_modules("SoraSwap.SaleIssuance")
        cases = list(examples())
        program = PROGRAM + "#eval [\n" + ",\n".join(
            "evaluate " + " ".join(map(str, c)) for c in cases) + "]\n"
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                             cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        for case, actual in zip(cases, json.loads(run.stdout), strict=True):
            with self.subTest(case=case):
                self.assertEqual(actual, reference(case))

    def test_contract_mutations(self):
        source, model, executor = proof.CONTRACT.read_text(), proof.MODEL.read_text(), proof.EXECUTOR.read_text()
        proof.check(source, model, executor)
        for old, new in (("BaseAsset,\n            QuoteAsset,", "QuoteAsset, BaseAsset,"),
                         ("executor_config() authorize(anyone)", "executor_config() authorize(Admin)")):
            with self.subTest(view=old):
                self.assertIn(old, executor)
                with self.assertRaises(ValueError):
                    proof.check(source, model, executor.replace(old, new, 1))
        changes = {
            "hajimari": [
                ("context::seiyaku_subject()", "context::authority()"),
                ("FactoryOwner = context::authority()", "FactoryOwner = guardian"),
                ("FactoryWithdrawalOnly = 1", "FactoryWithdrawalOnly = 0"),
            ],
            "assert_owner": [("FactoryOwner ==", "FactoryGuardian ==")],
            "exit_withdrawal_only": [("assert_owner();", "")],
            "set_max_sale_duration_slots": [("slots >= 1", "slots >= 0")],
            "assert_sale_exists": [("SaleAsset.contains", "PaymentAsset.contains")],
            "asset_scale": [("unwrap_or(28)", "unwrap_or(18)")],
            "assert_seed_pair": [
                ("address: SeedExecutorContract", "address: alternate"),
                ("= base_asset;", "= quote_asset;"),
                ("PaymentAsset.get(sale)", "SaleAsset.get(sale)"),
                ("&& SaleAsset.get", "|| SaleAsset.get"),
            ],
            "move_asset_if_needed": [
                ("amount > zero_quantity()", "amount >= zero_quantity()"),
                ("source != destination", "source == destination"),
                ("source: source", "source: destination"),
                ("amount: amount", "amount: zero_quantity()"),
            ],
            "initialize_sale": [
                ("FactoryWithdrawalOnly == 0", "FactoryWithdrawalOnly != 0"),
                ("!SaleAsset.contains", "SaleAsset.contains"),
                ("unit_price > zero_decimal()", "unit_price >= zero_decimal()"),
                ("soft_cap > zero_quantity()", "soft_cap >= zero_quantity()"),
                ("hard_cap >= soft_cap", "hard_cap > soft_cap"),
                ("claim_start_slot > context", "claim_start_slot >= context"),
                ("claim_end_slot > claim_start_slot", "claim_end_slot >= claim_start_slot"),
                ("<= MaxSaleDurationSlots", "< MaxSaleDurationSlots"),
                ("NextSaleIndex <= 64", "NextSaleIndex <= 65"),
                ("treasury != FactoryAccount", "treasury == FactoryAccount"),
                ("NextSaleIndex + 1", "NextSaleIndex - 1"),
                ("PaymentAsset[sale] = payment_asset", "PaymentAsset[sale] = sale_asset"),
                ("HardCap[sale] = hard_cap", "HardCap[sale] = soft_cap"),
                ("Sold[sale] = zero_quantity()", "Sold[sale] = hard_cap"),
            ],
            "create_token_sale": [
                ("authorize(AssetOps)", "authorize(Entry)"),
                ("assert_owner();", ""),
                ("initial_supply > zero_quantity()", "initial_supply >= zero_quantity()"),
                ("claim_inventory + seed_inventory", "claim_inventory - seed_inventory"),
                ("seed_inventory <= initial_supply", "seed_inventory < initial_supply"),
                ("soft_cap: soft_cap", "soft_cap: hard_cap"),
                (">= hard_cap.div_round", "> hard_cap.div_round"),
                ("divisor: unit_price", "divisor: initial_supply"),
                ("Rounding::ceil", "Rounding::floor"),
                ("scale: 28", "scale: 27"),
                ("NumericSpec::fractional(28)", "NumericSpec::fractional(18)"),
                ("Mintable::Once", "Mintable::Infinitely"),
                ("owning_domain: owning_domain", "owning_domain: target"),
                ("account: FactoryAccount", "account: treasury"),
                ("amount: initial_supply,", "amount: claim_inventory,"),
                ("destination: treasury", "destination: FactoryOwner"),
                ("initial_supply - claim_inventory", "initial_supply + claim_inventory"),
                ("ClaimInventory[sale] = claim_inventory", "ClaimInventory[sale] = seed_inventory"),
                ("SaleTokenCreated[sale] = 1", "SaleTokenCreated[sale] = 0"),
            ],
            "contribute_recorded": [
                ("authorize(AssetOps)", "authorize(anyone)"),
                ("FactoryWithdrawalOnly == 0", "FactoryWithdrawalOnly == 1"),
                ("!AllocationSale.contains", "AllocationSale.contains"),
                ("Closed.get(sale)", "Seeded.get(sale)"),
                ("< ClaimStartSlot", "<= ClaimStartSlot"),
                ("payment_amount > zero_quantity()", "payment_amount >= zero_quantity()"),
                ("assert_seed_pair(sale: sale);", ""),
                ("+ payment_amount;", "- payment_amount;"),
                ("next_raised <=", "next_raised <"),
                ("divisor: UnitPrice", "divisor: HardCap"),
                ("scale: asset_scale(SaleAsset", "scale: asset_scale(PaymentAsset"),
                ("Rounding::floor", "Rounding::ceil"),
                ("sale_amount > zero_quantity()", "sale_amount >= zero_quantity()"),
                ("source: context::authority()", "source: FactoryAccount"),
                ("destination: FactoryAccount", "destination: FactoryOwner"),
                ("asset: PaymentAsset", "asset: SaleAsset"),
                ("amount: payment_amount", "amount: sale_amount"),
                ("AllocationBuyer[allocation] = context::authority()", "AllocationBuyer[allocation] = FactoryOwner"),
                ("AllocationSaleAmount[allocation] = sale_amount", "AllocationSaleAmount[allocation] = payment_amount"),
                ("+ sale_amount;", "- sale_amount;"),
            ],
            "close_sale_impl": [("Closed[sale] = 1;", "Closed[sale] = 1; Raised[sale] = zero_quantity();")],
        }
        for name, edits in changes.items():
            marker = "hajimari(" if name == "hajimari" else "fn " + name + "("
            start, marker, tail = source.partition(marker)
            for old, new in edits:
                with self.subTest(function=name, fragment=old):
                    self.assertIn(old, tail.partition("fn ")[0])
                    with self.assertRaises(ValueError):
                        proof.check(start + marker + tail.replace(old, new, 1), model, executor)

    def test_lean_mutations(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        self.assertIn("next < c.hard", proof.project(source.replace("next_raised <=", "next_raised <")))
        for old, new in (
            ("10 ^ 28", "10 ^ 18"),
            ("c.owner = a.caller", "c.owner ≠ a.caller"),
            ("c.claims + c.seed ≤ c.supply", "c.claims ≤ c.supply"),
            ("a.enabled ∧ a.fresh", "a.enabled"),
            ("c.soft ≤ c.hard", "c.soft < c.hard"),
            ("a.index ≤ 64", "a.index < 64"),
            ("c.start - a.height ≤", "c.start - a.height <"),
            ("Pricing.up (c.hard * unit)", "Pricing.up c.hard"),
            ("c.supply - c.claims - c.seed", "c.supply - c.claims"),
            ("if rest > 0", "if rest ≥ 0"),
            ("⟨c.token, .registerOnce⟩", "⟨c.payment, .registerOnce⟩"),
            (".mint c.factory", ".mint c.treasury"),
            ("transfer c.factory c.treasury", "transfer c.treasury c.factory"),
            ("if approved c a", "if true"),
            ("initial c.claims c.seed", "initial c.seed c.claims"),
            ("Pricing.down (paid * unit) c.price 1", "Pricing.down paid c.price 1"),
            ("enabled ∧ fresh ∧", "enabled ∧"),
            ("height < c.start", "height ≤ c.start"),
            ("pair ∧ next ≤ c.hard", "next ≤ c.hard"),
            ("buyer ≠ c.factory", "buyer = c.factory"),
            ("c.payment, .transfer buyer", "c.token, .transfer buyer"),
            ("⟨paid, bought, 0, 0⟩", "⟨bought, paid, 0, 0⟩"),
            ("s.sale.sold + bought", "s.sale.sold + paid"),
        ):
            with self.subTest(model=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
