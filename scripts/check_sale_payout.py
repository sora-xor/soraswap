# SPDX-License-Identifier: Apache-2.0
"""Check SaleFactory payout guards, stored counters and the exact transfer legs.

The projection assumes an authenticated caller, faithful sale and allocation
lookups (including the buyer and current counters for that same row),
canonical positive payment amounts, stable precision, monotone block
heights and transaction rollback. The stored refund flag is one exactly when
the corresponding positive payment has been returned in full.
"""
import re
from string import Template

import check_sale_lifecycle as lifecycle
from contract_projection import reviewed_tokens
from check_asset_access import declarations
from verify_contract_proofs import permission_tokens as tokens

CONTRACT = lifecycle.CONTRACT
MODEL = lifecycle.MODEL.with_name("SalePayout.lean")


def project(source):
    # Includes owner authentication, sale existence, scale, move_asset_if_needed,
    # slot membership, original contribution counters and deadline comparison.
    lifecycle.check(source, lifecycle.MODEL.read_text())
    words = reviewed_tokens(source)
    table = declarations(words)
    for field, count in {
        "Seeded": 11, "AllocationClaimed": 6, "AllocationRefunded": 9,
        "ClaimedSupply": 6, "RefundedPayment": 6, "AllocationBuyer": 4,
        "AllocationPaymentAmount": 4, "AllocationSaleAmount": 4,
        "ClaimInventory": 15, "SeedInventory": 12,
    }.items():
        if words.count(field) != count:
            raise ValueError(f"review payout use of {field}")
    operators = {">": ">", "<": "<", ">=": "≥", "<=": "≤", "+": "+", "-": "-"}
    found = {}

    def body(signature, code):
        name = signature.partition("(")[0]
        expected = ("kotoage", "assetOps") if "authorize" in signature else ("private", "initializer")
        positions = [i for i, word in enumerate(words[:-1]) if word == "fn" and words[i+1] == name]
        if len(positions) != 1 or table.get(name, ())[:2] != expected:
            raise ValueError(f"review payout access to {name}")
        pattern = tokens(("fn " + signature + "{" + code + "}").replace("E::", "SaleFactoryError::"))
        start = positions[0]
        for item, actual in zip(pattern, words[start:start+len(pattern)], strict=True):
            if item.startswith("OP_"):
                if actual not in operators or found.setdefault(item, operators[actual]) != operators[actual]:
                    raise ValueError(f"review arithmetic in {name}")
            elif item != actual:
                raise ValueError(f"review {name}, expected {item} and found {actual}")

    body("activate_seed(Name sale) -> quantity", """
        require(FactoryWithdrawalOnly == 0, E::WithdrawalOnly);
        assert_sale_owner(sale: sale);
        require(Closed.get(sale).unwrap_or(0) == 1, E::SaleOpen);
        require(Successful.get(sale).unwrap_or(0) == 1, E::SaleFailed);
        require(Seeded.get(sale).unwrap_or(0) == 0, E::SaleSeeded);
        require(!seed_deadline_passed(sale: sale), E::SeedDeadlinePassed);
        require(SeedPaymentAmount.contains(sale), E::SeedPlanMissing);
        assert_seed_pair(sale: sale);
        let base_amount = SeedPaymentAmount.get(sale).unwrap_or(zero_quantity());
        let quote_amount = SeedSaleAmount.get(sale).unwrap_or(zero_quantity());
        require(
            base_amount > zero_quantity() && quote_amount > zero_quantity(),
            E::InvalidAmount,
        );
        require(
            Raised.get(sale).unwrap_or(zero_quantity()) >= base_amount,
            E::InsufficientPaymentProceeds,
        );
        require(
            SeedInventory.get(sale).unwrap_or(zero_quantity()) >= quote_amount,
            E::InsufficientSeedInventory,
        );
        require(
            ClaimInventory.get(sale).unwrap_or(zero_quantity())
                >= Sold.get(sale).unwrap_or(zero_quantity()),
            E::InsufficientClaimInventory,
        );
        let shares = LiquidityExecutor::at(address: SeedExecutorContract).seed_liquidity(
            amount_in: base_amount,
            min_out: quote_amount,
        );
        require(shares > zero_quantity(), E::SeedActivationFailed);
        SeedInventory[sale] = SeedInventory.get(sale).unwrap_or(zero_quantity()) - quote_amount;
        SeedPaymentUsed[sale] = base_amount;
        SeedSaleUsed[sale] = quote_amount;
        SeedActivationShares[sale] = shares;
        Seeded[sale] = 1;
        let proceeds = Raised.get(sale).unwrap_or(zero_quantity()) - base_amount;
        move_asset_if_needed(
            source: FactoryAccount,
            destination: Treasury.get(sale).unwrap_or(FactoryOwner),
            asset: PaymentAsset
                .get(sale)
                .unwrap_or(SaleAsset.get(sale).unwrap_or(fallback_asset())),
            amount: proceeds,
        );
        TreasuryPaymentReleased[sale] = proceeds;
        return shares;""")
    body("assert_allocation_exists(Name allocation)", """
        require(AllocationSale.contains(allocation), E::AllocationMissing);""")
    body("vested_amount(Name allocation, int current_slot) -> quantity", """
        let sale = AllocationSale.get(allocation).unwrap_or(missing_name());
        let total = AllocationSaleAmount.get(allocation).unwrap_or(zero_quantity());
        let start = ClaimStartSlot.get(sale).unwrap_or(0);
        let end = ClaimEndSlot.get(sale).unwrap_or(0);
        if current_slot < start { return zero_quantity(); }
        if current_slot >= end { return total; }
        let elapsed = current_slot - start; let duration = end - start;
        let asset = SaleAsset.get(sale).expect(E::SaleMissing);
        return total.mul_div_round(multiplier: decimal::from_int(value: elapsed),
            divisor: decimal::from_int(value: duration),
            scale: asset_scale(asset), mode: Rounding::floor,);""")
    buyer = """
        assert_allocation_exists(allocation: allocation);
        require(AllocationBuyer.get(allocation).unwrap_or(FactoryOwner) == context::authority(),
            E::BuyerMismatch,);"""
    fresh = "require(AllocationRefunded.get(allocation).unwrap_or(0) == 0, E::AllocationRefunded,);"
    sale = "let sale = AllocationSale.get(allocation).unwrap_or(missing_name());"
    closed = "require(Closed.get(sale).unwrap_or(0) == 1, E::SaleOpen);"
    expired = "require(seed_deadline_passed(sale: sale), E::SaleSuccessful);"

    def pay(primary, fallback):
        return f"""
        move_asset_if_needed(source: FactoryAccount, destination: context::authority(),
            asset: {primary}.get(sale).unwrap_or({fallback}.get(sale).unwrap_or(fallback_asset())),
            amount: amount,);
        return amount;"""

    body("claim_allocation(Name allocation) authorize(AssetOps) -> quantity",
         buyer + fresh + sale + """
        require(Seeded.get(sale).unwrap_or(0) == 1, E::SaleNotSeeded);
        let vested = vested_amount(allocation: allocation, current_slot: context::block_height());
        let claimed = AllocationClaimed.get(allocation).unwrap_or(zero_quantity());
        require(vested OP_more claimed, E::NothingClaimable);
        let amount = vested OP_due claimed;
        require(ClaimInventory.get(sale).unwrap_or(zero_quantity()) OP_enough amount,
            E::InsufficientClaimInventory,);
        AllocationClaimed[allocation] = vested;
        ClaimInventory[sale] = ClaimInventory.get(sale).unwrap_or(zero_quantity()) OP_stock amount;
        ClaimedSupply[sale] = ClaimedSupply.get(sale).unwrap_or(zero_quantity()) OP_claimed amount;
        """ + pay("SaleAsset", "PaymentAsset"))
    body("""refund_allocation(Name allocation) authorize(AssetOps) -> quantity""",
         buyer + sale + closed + """
        if Successful.get(sale).unwrap_or(0) == 1 {
            require(Seeded.get(sale).unwrap_or(0) == 0, E::SaleSeeded);
        """ + expired + "}" + fresh + """
        require(AllocationClaimed.get(allocation).unwrap_or(zero_quantity()) == zero_quantity(),
            E::NothingRefundable,);
        let amount = AllocationPaymentAmount.get(allocation).unwrap_or(zero_quantity());
        require(amount OP_paid zero_quantity(), E::NothingRefundable);
        AllocationRefunded[allocation] = 1;
        RefundedPayment[sale] = RefundedPayment.get(sale).unwrap_or(zero_quantity()) OP_sum amount;
        """ + pay("PaymentAsset", "SaleAsset"))
    body("withdraw_inventory(Name sale) authorize(AssetOps) -> quantity",
         "assert_sale_owner(sale: sale);" + closed + """
        var reserved = zero_quantity();
        if Seeded.get(sale).unwrap_or(0) == 1 {
            reserved = Sold.get(sale).unwrap_or(zero_quantity())
                - ClaimedSupply.get(sale).unwrap_or(zero_quantity());
        } else if Successful.get(sale).unwrap_or(0) == 1 {
        """ + expired + """}
        let claim_inventory = ClaimInventory.get(sale).unwrap_or(zero_quantity());
        require(claim_inventory OP_reserved reserved, E::InsufficientClaimInventory);
        let seed_inventory = SeedInventory.get(sale).unwrap_or(zero_quantity());
        let amount = claim_inventory OP_keep reserved OP_seed seed_inventory;
        require(amount OP_free zero_quantity(), E::NothingWithdrawable);
        ClaimInventory[sale] = reserved;
        SeedInventory[sale] = zero_quantity();
        """ + pay("SaleAsset", "PaymentAsset"))
    return PROJECTION.substitute(found)


def check_tickets(model):
    code = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if (code.count("namespace Projection") != 1 or '"' in code or "/-" in code or "-/" in code
            or "\n" + TICKETS + "\n" not in code):
        raise ValueError("review allocation indexing, ownership or counter updates")


def check(source, model):
    check_tickets(MODEL.with_name("SaleTickets.lean").read_text())
    code = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if (code.count("namespace Projection") != 1 or '"' in code or "/-" in code or "-/" in code
            or "\n" + project(source) + "\n" not in code):
        raise ValueError("review sale payout projection")
    shared = re.sub(r"/-.*?-/|--[^\n]*", "", MODEL.with_name("Launchpad.lean").read_text(), flags=re.S)
    if VESTING not in shared or RESERVES not in shared:
        raise ValueError("review vesting or sale reserve rules")


TICKETS = """namespace Projection

structure Allocation (n : Nat) where
  sale : Nat
  buyer : Fin n
  paid : Nat
  bought : Nat

structure Row (n : Nat) where
  original : Allocation n
  claimed : Nat
  refunded : Bool

abbrev Table (n : Nat) := Nat → Option (Row n)

def put (m : Table n) (key : Nat) (r : Row n) : Table n :=
  fun k => if k = key then some r else m k

def issue (c : SaleIssuance.Terms n) (id : Nat) (buyer : Fin n) (paid : Nat) : Row n :=
  ⟨⟨id,buyer,paid,Pricing.down (paid * SaleIssuance.Projection.unit) c.price 1⟩,0,false⟩

def select (r : Row n) (left right : Launchpad.Book) (refund : Bool) : Request n :=
  let a := r.original
  let item : Launchpad.Allocation :=
    ⟨a.paid,a.bought,r.claimed,if r.refunded then a.paid else 0⟩
  let ticket : Ticket n := ⟨a.buyer,left,item,right⟩
  if refund then .refund ticket else .claim ticket

def advance (r : Row n) (refund : Bool) (q : Nat) :=
  if refund then { r with refunded := true } else { r with claimed := r.claimed + q }

end Projection"""


VESTING = """def vested (amount start finish now tick : Nat) : Nat :=
  if now < start then 0 else if now ≥ finish then amount
  else Pricing.down (amount * (now - start)) (finish - start) tick"""


RESERVES = """def cash (s : Sale) := if s.phase = .seeded then 0 else s.raised - s.refunded
def stock (s : Sale) := s.inventory + s.seed

def reserve (s : Sale) := if s.phase = .seeded then s.sold - s.claimed else 0"""


PROJECTION = Template("""namespace Projection

structure Ticket (n : Nat) where
  buyer : Fin n
  left : Launchpad.Book
  item : Allocation
  right : Launchpad.Book

inductive Request (n : Nat) where
  | claim (a : Ticket n)
  | refund (a : Ticket n)
  | withdraw

def lookup (s : Sale) : Request n → Prop
  | .claim a | .refund a => s.book = a.left ++ a.item :: a.right
  | .withdraw => True

def beneficiary (c : SaleIssuance.Terms n) : Request n → Fin n
  | .claim a | .refund a => a.buyer
  | .withdraw => c.owner

def asset (c : SaleIssuance.Terms n) : Request n → Ledger.Asset
  | .refund _ => c.payment
  | _ => c.token

def expire (s : Sale) (now : Nat) :=
  match s.phase with
  | .ready deadline => if deadline < now then { s with phase := .refundable } else s
  | _ => s

def amount (s : Sale) (start finish now tick : Nat) : Request n → Option (Sale × Nat)
  | .claim a =>
    let p := a.item
    let target := vested p.bought start finish now tick
    let q := target $OP_due p.claimed
    if p.refunded = 0 ∧ s.phase = .seeded ∧ target $OP_more p.claimed ∧ s.inventory $OP_enough q then
      some ({ s with
        book := a.left ++ { p with claimed := target } :: a.right
        inventory := s.inventory $OP_stock q, claimed := s.claimed $OP_claimed q }, q)
    else none
  | .refund a =>
    let p := a.item
    if s.phase = .refundable ∧ p.refunded = 0 ∧ p.claimed = 0 ∧ p.paid $OP_paid 0 then
      some ({ s with
        book := a.left ++ { p with refunded := p.paid } :: a.right
        refunded := s.refunded $OP_sum p.paid }, p.paid)
    else none
  | .withdraw =>
    let keep := reserve s
    let q := s.inventory $OP_keep keep $OP_seed s.seed
    if (s.phase = .seeded ∨ s.phase = .refundable) ∧ s.inventory $OP_reserved keep ∧ q $OP_free 0 then
      some ({ s with inventory := keep, seed := 0 }, q)
    else none

def payout (c : SaleIssuance.Terms n) (s : Sale) (l : Ledger.State n) (auth : Ledger.Admit n)
    (caller : Fin n) (now tick : Nat) (r : Request n) : Option (Ledger.State n × Sale × Nat) :=
  if caller = beneficiary c r ∧ caller ≠ c.factory then do
    let (next, q) ← amount (expire s now) c.start c.finish now tick r
    let out ← Ledger.step auth l ⟨asset c r, .transfer c.factory caller q⟩
    some (out, next, q)
  else none

end Projection""")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("SaleFactory refunds, vested claims and owner withdrawals match the Lean projection")
