"""Project SaleFactory token issuance and recorded contribution into Lean.

Use 10^-28 units for quantities and prices. Assume representable arithmetic,
correct storage, fresh-name projection, asset scales and authenticated callers,
a pinned executor with the cached pair, and atomic host policy enforcement.
Registration names and owning domains are host inputs. Seeding and payouts
are separate calls.
"""
from __future__ import annotations

import re
from string import Template

from contract_projection import reviewed_tokens
from check_asset_access import declarations
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = ROOT / "contracts/launchpad/sale_factory.ko"
EXECUTOR = ROOT / "contracts/launchpad/liquidity_executor.ko"
MODEL = ROOT / "formal/SoraSwap/SaleIssuance.lean"


def project(source: str, executor: str | None = None) -> str:
    words = reviewed_tokens(source)
    table = declarations(words)
    header = tokens('''seiyaku SaleFactory {
        import seiyaku "../../artifacts/compiled/launchpad/liquidity_executor.to" as LiquidityExecutor;''')
    if words[:len(header)] != header:
        raise ValueError("unexpected factory or executor import")
    values = {}
    checked = set()
    operators = {"==": "=", "!=": "≠", ">": ">", ">=": "≥", "<": "<", "<=": "≤", "+": "+", "-": "-"}

    def body(signature, code, role=None):
        name = signature.partition("(")[0]
        expected = ("kotoage", role[0].lower() + role[1:]) if role else ("private", "initializer")
        if name == "hajimari":
            expected = ("hajimari", "initializer")
            start = words.index("hajimari")
        else:
            signature = "fn " + signature
            start = next((i for i, w in enumerate(words) if w == "fn" and words[i+1] == name), None)
        if table.get(name, ())[:2] != expected or start is None:
            raise ValueError(f"unexpected access for {name}")
        checked.add(name)
        pattern = tokens((signature + "{" + code + "}").replace("E::", "SaleFactoryError::"))
        for slot, word in zip(pattern, words[start:start+len(pattern)], strict=True):
            if slot.startswith("SLOT_"):
                value = operators.get(word)
                if value is None or values.setdefault(slot[5:], value) != value:
                    raise ValueError(f"review {slot} in {name}")
            elif slot != word:
                raise ValueError(f"expected {slot} in {name}, found {word}")

    body("hajimari(bytes executor_contract, AccountId guardian)", """
        let factory_account = context::seiyaku_subject();
        require(factory_account != context::authority(), E::InvalidAuthoritySeparation,);
        require(guardian != context::authority() && guardian != factory_account, E::InvalidAuthoritySeparation,);
        FactoryInitialized = 1; FactoryOwner = context::authority(); FactoryGuardian = guardian;
        FactoryAccount = factory_account; SeedExecutorContract = executor_contract; FactoryWithdrawalOnly = 1;
        SeedGraceSlots = DEFAULT_SEED_GRACE_SLOTS; MaxSaleDurationSlots = DEFAULT_MAX_SALE_DURATION_SLOTS;
        LaunchLifecycleCadenceSlots = 1; LaunchLifecycleMaxItems = 1; LaunchLifecycleEnabled = 0;
        LaunchLifecycleNextSlot = 0; LaunchLifecycleCursor = 1; LaunchLifecycleLastSlot = 0;
        LaunchLifecycleLastProcessed = 0; NextSaleIndex = 1;""")
    body("assert_owner()", "require(FactoryOwner == context::authority(), E::OwnerMismatch);")
    body("assert_owner_or_guardian()", """
        if FactoryOwner == context::authority() { return; }
        require(FactoryGuardian == context::authority(), E::GuardianMismatch);""")
    body("enter_withdrawal_only() authorize(Admin)", "assert_owner_or_guardian(); FactoryWithdrawalOnly = 1;", "Admin")
    body("exit_withdrawal_only() authorize(Admin)", "assert_owner(); FactoryWithdrawalOnly = 0;", "Admin")
    body("set_max_sale_duration_slots(int slots) authorize(Admin)", """
        assert_owner(); require(slots >= 1 && slots <= MAX_SALE_DURATION_LIMIT_SLOTS, E::InvalidSaleDuration,);
        MaxSaleDurationSlots = slots;""", "Admin")
    constants = tokens("const int DEFAULT_MAX_SALE_DURATION_SLOTS = 100000; const int MAX_SALE_DURATION_LIMIT_SLOTS = 1000000;")
    if sum(words[i:i+len(constants)] == constants for i, w in enumerate(words) if w == "const") != 1:
        raise ValueError("review sale duration bounds")
    for kind in ("decimal", "quantity"):
        body(f"zero_{kind}() -> {kind}", f"let {kind} zero = 0; return zero;")
    body("assert_sale_exists(Name sale)", "require(SaleAsset.contains(sale), E::SaleMissing);")
    body("asset_scale(AssetDefinitionId _ asset) -> int", """
        let definition = ledger::query::asset_definition(asset).expect(E::AssetDefinitionMissing);
        return definition.numeric_scale.unwrap_or(28);""")
    body("assert_seed_pair(Name sale)", """
        if !ExecutorBaseAsset.contains(SeedExecutorContract) {
            let (_pool, base_asset, quote_asset, _owner, _guardian, _executor, _factory, _paused)
                = LiquidityExecutor::at(address: SeedExecutorContract).executor_config();
            ExecutorBaseAsset[SeedExecutorContract] = base_asset;
            ExecutorQuoteAsset[SeedExecutorContract] = quote_asset;
        }
        require(PaymentAsset.get(sale) == ExecutorBaseAsset.get(SeedExecutorContract)
            && SaleAsset.get(sale) == ExecutorQuoteAsset.get(SeedExecutorContract), E::SeedPairMismatch,);""")
    ex = tokens(EXECUTOR.read_text() if executor is None else executor)
    view = tokens("""view fn executor_config() authorize(anyone) -> (bytes, AssetDefinitionId, AssetDefinitionId,
        AccountId, AccountId, AccountId, AccountId, int) {
        return (PoolContract, BaseAsset, QuoteAsset, ExecutorOwner, ExecutorGuardian, ExecutorContractAccount,
            SaleFactoryContractAccount, ExecutorPaused); }""")
    if (ex[:3] != ["seiyaku", "LaunchpadLiquidityExecutor", "{"] or "executor_config" not in declarations(ex)
            or sum(ex[i:i+len(view)] == view for i, w in enumerate(ex) if w == "view") != 1):
        raise ValueError("review executor pair view")

    body("move_asset_if_needed(AccountId source, AccountId destination, AssetDefinitionId asset, quantity amount,)", """
        if amount > zero_quantity() {
            require(source != destination, E::SelfTransfer);
            ledger::asset::transfer(source: source, destination: destination, asset_definition: asset, amount: amount,);
        }""")
    terms = """decimal unit_price, quantity soft_cap, quantity hard_cap, int claim_start_slot, int claim_end_slot,"""
    assets = "AssetDefinitionId sale_asset, AssetDefinitionId payment_asset, AccountId treasury,"
    inputs = f"(Name sale, {assets} {terms})"
    initialize = """initialize_sale(sale: sale, sale_asset: sale_asset, payment_asset: payment_asset,
        treasury: treasury, unit_price: unit_price, soft_cap: soft_cap, hard_cap: hard_cap,
        claim_start_slot: claim_start_slot, claim_end_slot: claim_end_slot,);"""
    body("initialize_sale" + inputs, """
        require(FactoryWithdrawalOnly == 0, E::WithdrawalOnly); require(!SaleAsset.contains(sale), E::SaleExists);
        require(unit_price SLOT_price zero_decimal(), E::InvalidPrice);
        require(soft_cap SLOT_soft zero_quantity() && hard_cap SLOT_hard soft_cap, E::InvalidCap);
        require(claim_start_slot SLOT_start context::block_height() && claim_end_slot SLOT_end claim_start_slot,
            E::InvalidClaimWindow,);
        require(claim_start_slot - context::block_height() SLOT_duration MaxSaleDurationSlots, E::SaleTooLong,);
        require(NextSaleIndex SLOT_low 1 && NextSaleIndex SLOT_high 64, E::SaleLimit);
        require(treasury SLOT_treasury FactoryAccount, E::SelfTransfer);
        SaleByIndex[NextSaleIndex] = sale; SaleIndex[sale] = NextSaleIndex; NextSaleIndex = NextSaleIndex + 1;
        SaleOwner[sale] = context::authority(); SaleAsset[sale] = sale_asset; PaymentAsset[sale] = payment_asset;
        Treasury[sale] = treasury; UnitPrice[sale] = unit_price; SoftCap[sale] = soft_cap; HardCap[sale] = hard_cap;
        ClaimStartSlot[sale] = claim_start_slot; ClaimEndSlot[sale] = claim_end_slot;
        Raised[sale] = zero_quantity(); Sold[sale] = zero_quantity(); Closed[sale] = 0;
        Successful[sale] = 0; Seeded[sale] = 0;
        SeedInventory[sale] = zero_quantity(); ClaimInventory[sale] = zero_quantity();
        ClaimedSupply[sale] = zero_quantity(); RefundedPayment[sale] = zero_quantity();
        TreasuryPaymentReleased[sale] = zero_quantity(); SeedPaymentUsed[sale] = zero_quantity();
        SeedSaleUsed[sale] = zero_quantity(); SeedActivationShares[sale] = zero_quantity();
        SaleTokenCreated[sale] = 0; SaleTokenInitialSupply[sale] = zero_quantity();""")
    body("init_sale" + inputs + " authorize(Entry)", initialize, "Entry")
    body(f"""create_token_sale(Name sale, DomainId owning_domain, {assets}
        quantity initial_supply, quantity claim_inventory, quantity seed_inventory, {terms}) authorize(AssetOps)""", f"""
        assert_owner();
        require(initial_supply SLOT_supply zero_quantity() && claim_inventory >= zero_quantity()
            && seed_inventory >= zero_quantity() && claim_inventory + seed_inventory SLOT_limit initial_supply,
            E::InvalidTokenInventory,);
        {initialize}
        require(claim_inventory SLOT_coverage hard_cap.div_round(divisor: unit_price, scale: 28, mode: Rounding::ceil),
            E::TokenInventoryBelowHardCap,);
        ledger::asset::register(asset_definition: sale_asset, name: "SALE", spec: NumericSpec::fractional(28),
            mintable: Mintable::Once, owning_domain: owning_domain,);
        ledger::asset::mint(account: FactoryAccount, asset_definition: sale_asset, amount: initial_supply,);
        move_asset_if_needed(source: FactoryAccount, destination: treasury, asset: sale_asset,
            amount: initial_supply SLOT_claim claim_inventory SLOT_seed seed_inventory,);
        ClaimInventory[sale] = claim_inventory; SeedInventory[sale] = seed_inventory;
        SaleTokenCreated[sale] = 1; SaleTokenInitialSupply[sale] = initial_supply;""", "AssetOps")
    body("""contribute_recorded(Name sale, Name allocation, quantity payment_amount,) authorize(AssetOps) -> quantity""", """
        require(FactoryWithdrawalOnly == 0, E::WithdrawalOnly); assert_sale_exists(sale: sale);
        require(!AllocationSale.contains(allocation), E::AllocationExists);
        require(Closed.get(sale).unwrap_or(0) == 0, E::SaleClosed);
        require(context::block_height() SLOT_height ClaimStartSlot.get(sale).unwrap_or(0), E::SaleClosed,);
        require(payment_amount SLOT_paid zero_quantity(), E::InvalidAmount);
        assert_seed_pair(sale: sale);
        let next_raised = Raised.get(sale).unwrap_or(zero_quantity()) SLOT_raised payment_amount;
        require(next_raised SLOT_cap HardCap.get(sale).unwrap_or(zero_quantity()), E::HardCapExceeded,);
        let sale_amount = payment_amount.div_round(divisor: UnitPrice.get(sale).unwrap_or(zero_decimal()),
            scale: asset_scale(SaleAsset.get(sale).expect(E::SaleMissing)), mode: Rounding::floor,);
        require(sale_amount SLOT_bought zero_quantity(), E::ZeroSaleOutput);
        move_asset_if_needed(source: context::authority(), destination: FactoryAccount,
            asset: PaymentAsset.get(sale).unwrap_or(SaleAsset.get(sale).unwrap_or(fallback_asset())),
            amount: payment_amount,);
        AllocationSale[allocation] = sale; AllocationBuyer[allocation] = context::authority();
        AllocationPaymentAmount[allocation] = payment_amount; AllocationSaleAmount[allocation] = sale_amount;
        AllocationClaimed[allocation] = zero_quantity(); AllocationRefunded[allocation] = 0;
        Raised[sale] = next_raised; Sold[sale] = Sold.get(sale).unwrap_or(zero_quantity()) SLOT_sold sale_amount;
        return sale_amount;""", "AssetOps")

    # Issuance, quoted terms, and collected amounts have no other writers.
    fixed = {"FactoryOwner", "FactoryAccount", "SeedExecutorContract", "FactoryWithdrawalOnly", "MaxSaleDurationSlots"}
    maps = {"SaleOwner", "SaleAsset", "PaymentAsset", "Treasury", "UnitPrice", "SoftCap", "HardCap",
            "ClaimStartSlot", "ClaimEndSlot", "ExecutorBaseAsset", "ExecutorQuoteAsset", "Raised", "Sold",
            "SaleTokenCreated", "SaleTokenInitialSupply", "AllocationSale", "AllocationBuyer",
            "AllocationPaymentAmount", "AllocationSaleAmount"}
    for name, (_, _, other) in table.items():
        if name in checked:
            continue
        if {"initialize_sale", "create_token_sale", "contribute_recorded"}.intersection(other):
            raise ValueError(f"unreviewed issuance call in {name}")
        for i, word in enumerate(other):
            if word in maps and other[i+1:i+3] not in ([".", "get"], [".", "contains"]):
                raise ValueError(f"unreviewed {word} access in {name}")
            if word in fixed and other[i+1:i+2] == ["="]:
                raise ValueError(f"unreviewed {word} update in {name}")
            if other[i:i+4] == ["ledger", "::", "asset", "::"] and other[i+4] not in ("balance", "total_supply"):
                raise ValueError(f"unreviewed principal operation in {name}")

    # Lean orients these comparisons with the lower bound on the left.
    for field in ("supply", "price", "soft", "hard", "low"):
        values[field] = {">": "<", "≥": "≤", "<": ">", "≤": "≥"}.get(values[field], values[field])
    return PROJECTION.substitute(values)


PROJECTION = Template("""namespace Projection

def unit := 10 ^ 28

def approved (c : Terms n) (a : Status n) : Bool := decide (
  c.owner = a.caller ∧ 0 $supply c.supply ∧ c.claims + c.seed $limit c.supply ∧
  a.enabled ∧ a.fresh ∧ 0 $price c.price ∧ 0 $soft c.soft ∧ c.soft $hard c.hard ∧
  c.start $start a.height ∧ c.finish $end c.start ∧ c.start - a.height $duration a.duration ∧
  1 $low a.index ∧ a.index $high 64 ∧ c.treasury $treasury c.factory ∧
  c.claims $coverage Pricing.up (c.hard * unit) c.price)

def issue (c : Terms n) : List (Op n) :=
  let rest := c.supply $claim c.claims $seed c.seed
  [⟨c.token, .registerOnce⟩, ⟨c.token, .mint c.factory c.supply⟩] ++
    if rest > 0 then [⟨c.token, .transfer c.factory c.treasury rest⟩] else []

def create (c : Terms n) (a : Status n) (auth : Admit n) (l : Ledger.State n) :
    Option (State n) :=
  if approved c a then
    (run auth l (issue c)).map fun out => ⟨out, initial c.claims c.seed, c.supply⟩
  else none

def contribute (c : Terms n) (auth : Admit n) (s : State n) (buyer : Fin n)
    (enabled fresh pair : Bool) (height paid : Nat) : Option (State n) :=
  let next := s.sale.raised $raised paid
  let bought := Pricing.down (paid * unit) c.price 1
  if enabled ∧ fresh ∧ s.sale.phase = .collecting ∧ height $height c.start ∧
      paid $paid 0 ∧ pair ∧ next $cap c.hard ∧ bought $bought 0 ∧ buyer ≠ c.factory then
    (step auth s.ledger ⟨c.payment, .transfer buyer c.factory paid⟩).map fun out =>
      { s with ledger := out, sale := { s.sale with
        book := ⟨paid, bought, 0, 0⟩ :: s.sale.book
        raised := next
        sold := s.sale.sold $sold bought } }
  else none

end Projection""")


def check(source: str, model: str, executor: str | None = None):
    def code(lean):
        lean = re.sub(r"/-.*?-/|--[^\n]*", "", lean, flags=re.S)
        if any(marker in lean for marker in ('"', '/-', '-/')):
            raise ValueError("unexpected literal or comment in sale model")
        return re.sub(r"\n\n+", "\n\n", lean)

    lean = code(model)
    if lean.count("namespace Projection") != 1 or "\n" + project(source, executor) + "\n" not in lean:
        raise ValueError("review issuance and contributions against SaleIssuance.Projection")
    prices = code(MODEL.with_name("Pricing.lean").read_text())
    if ("\ndef up (x d : Nat) := (x + d - 1) / d\n\n" not in prices or
            "\ndef down (x d tick : Nat) := x / (tick * d) * tick\n\n" not in prices):
        raise ValueError("review quote and coverage rounding in Pricing.lean")
    if """
def initial (claims seed : Nat) : Sale :=
  ⟨.collecting, [], 0, 0, 0, 0, claims, seed⟩

def cash """ not in code(MODEL.with_name("Launchpad.lean").read_text()):
        raise ValueError("review sale initialization in Launchpad.lean")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Sale issuance and 28-place contributions match the Lean projection")
