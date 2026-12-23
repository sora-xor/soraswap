"""Bind PortfolioMargin guards, arithmetic, collateral moves and account updates.

Assume a registered market, accurate asset definition and account/market
lookup, globally fresh new keys, authenticated actors and host permission and
precision checks. The Lean model uses exact 10^-28 units and atomic effects.
"""
from __future__ import annotations

import re
from string import Template

from check_asset_access import declarations
from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = ROOT / "contracts/margin/portfolio_margin.ko"
MODEL = ROOT / "formal/SoraSwap/MarginExecution.lean"


def project(source: str) -> str:
    # Bind the proof clauses and their positions before matching the
    # executable functions, including the inlined collateral helper.
    words = reviewed_tokens(source)
    table = declarations(words)
    if words[:3] != ["seiyaku", "PortfolioMargin", "{"]:
        raise ValueError("unexpected margin contract")
    values = {}
    checked = set()
    ops = {"+": "+", "-": "-", "==": "=", "!=": "≠", ">=": "≥", "<=": "≤", "<": "<", ">": ">"}

    def read(match):
        name = match[1]
        key = "market_id" if name.startswith("Market") else "account_key"
        default = {"AccountHealthBps": "10_000", "MarketRiskWeightBps": "10_000",
                   "MarketLiquidationThresholdBps": "10_000", "MarketCollateralVault": "context::authority()"}.get(name, "0")
        return f"{name}.get(key: {key}).unwrap_or(default: {default})"

    def body(signature, code, role=None, returns=""):
        name = signature.partition("(")[0]
        kind = ("kotoage", role[0].lower() + role[1:]) if role else ("private", "initializer")
        if table.get(name, ())[:2] != kind:
            raise ValueError(f"unexpected margin authority for {name}")
        checked.add(name)
        header = "fn " + signature + (f" authorize({role})" if role else "") + returns
        pattern = tokens(re.sub(r"@(\w+)", read, header + "{" + code + "}").replace("E::", "MarginError::"))
        start = next(i for i, w in enumerate(words) if w == "fn" and words[i+1] == name)
        for slot, word in zip(pattern, words[start:start+len(pattern)], strict=True):
            if slot.startswith("SLOT_"):
                value = ops.get(word)
                if value is None or values.setdefault(slot[5:], value) != value:
                    raise ValueError(f"inconsistent {slot} in {name}")
            elif word != slot:
                raise ValueError(f"expected {slot} in {name}, got {word}")

    storage = {
        "AccountId": "MarketOwner MarketCollateralVault AccountOwner",
        "AssetDefinitionId": "MarketCollateralAsset",
        "decimal": "MarketRiskWeightBps MarketLiquidationThresholdBps MarketLiquidationPenaltyBps AccountHealthBps",
        "Name": "AccountMarket",
        "quantity": "AccountCollateral AccountExposure AccountExposureApproval",
        "int": "LiquidationCount",
    }
    fields = [tokens(f"state StateMap<Name, {kind}> {name};")
              for kind, names in storage.items() for name in names.split()]
    limits = tokens("""const decimal DEFAULT_LIQUIDATION_PENALTY_BPS = 500;
        const decimal MAX_LIQUIDATION_PENALTY_BPS = 2_000;""")
    if (words.count("const") != 2 or words.count("state") != len(fields) or
            any(sum(words[i:i+len(row)] == row for i, w in enumerate(words) if w == row[0]) != 1
                for row in [limits, *fields])):
        raise ValueError("review margin penalty limits and state maps")
    body("assert_market_exists(Name market_id)", "require(MarketOwner.contains(key: market_id), E::MarketMissing);")
    body("market_owner(Name market_id) -> AccountId", """
        assert_market_exists(market_id: market_id);
        return MarketOwner.get(key: market_id).unwrap_or(default: context::authority());""")
    body("assert_market_owner(Name market_id)", """
        require(market_owner(market_id: market_id) SLOT_controller context::authority(), E::MarketOwnerMismatch,);""")
    body("assert_account_exists(Name account_key)", """
        require(AccountOwner.contains(key: account_key), E::AccountMissing);
        require(AccountMarket.contains(key: account_key), E::AccountMissing);""")
    body("account_market(Name account_key) -> Name", """
        assert_account_exists(account_key: account_key);
        return AccountMarket.get(key: account_key).unwrap_or(default: account_key);""")
    body("assert_account_owner(Name account_key)", """
        assert_account_exists(account_key: account_key);
        let owner = AccountOwner.get(key: account_key).unwrap_or(default: context::authority());
        require(owner SLOT_owner context::authority(), E::AccountOwnerMismatch);""")
    body("assert_account_market(Name market_id, Name account_key)", """
        require(account_market(account_key: account_key) == market_id, E::AccountMarketMismatch,);""")

    body("move_market_collateral(Name market_id, AccountId source, AccountId destination, quantity amount,)", """
        require(MarketCollateralAsset.contains(key: market_id) && MarketCollateralVault.contains(key: market_id),
            E::IncompleteMarketConfiguration,);
        if let Option::some(collateral_asset) = MarketCollateralAsset.get(key: market_id) {
            ledger::asset::transfer(source: source, destination: destination, asset_definition: collateral_asset,
                amount: amount,);
        } else { require(false, E::IncompleteMarketConfiguration); }""")
    body("liquidation_penalty(Name market_id) -> decimal", """
        return MarketLiquidationPenaltyBps.get(key: market_id).unwrap_or(default: DEFAULT_LIQUIDATION_PENALTY_BPS);""")
    body("liquidation_seizure(Name market_id, quantity exposure, quantity collateral) -> quantity", """
        let collateral_asset = MarketCollateralAsset.get(key: market_id).expect(E::IncompleteMarketConfiguration);
        let definition = ledger::query::asset_definition(collateral_asset).expect(E::IncompleteMarketConfiguration,);
        let owed = exposure.mul_div_round(multiplier: 10_000 + liquidation_penalty(market_id: market_id),
            divisor: 10_000, scale: definition.numeric_scale.unwrap_or(28), mode: Rounding::floor,);
        if owed > collateral { return collateral; }
        return owed;""")
    body("recalc(Name account_key)", """
        let market_id = account_market(account_key: account_key);
        let collateral = @AccountCollateral; let exposure = @AccountExposure;
        if exposure SLOT_empty 0 { AccountHealthBps[account_key] = 10_000; return; }
        let risk_weight = @MarketRiskWeightBps;
        let amount = decimal::from_quantity(value: exposure);
        var denominator = amount.mul_div_round(multiplier: risk_weight, divisor: 1, scale: 28, mode: Rounding::floor,);
        var decimal numerator_factor = 100_000_000;
        if denominator SLOT_shift amount.mul_div_round(
                multiplier: risk_weight, divisor: 1, scale: 28, mode: Rounding::ceil,) {
            let decimal shift = 10000000000000000000000000000;
            denominator = amount * (risk_weight * shift);
            numerator_factor = numerator_factor * shift;
        }
        AccountHealthBps[account_key] = decimal::from_quantity(value: collateral).mul_div_round(
            multiplier: numerator_factor, divisor: denominator, scale: 28, mode: Rounding::floor,);""")
    body("""register_market(Name market_id, AssetDefinitionId collateral_asset, AccountId collateral_vault,
        decimal risk_weight_bps, decimal liquidation_threshold_bps,)""", """
        require(!MarketOwner.contains(key: market_id), E::MarketAlreadyExists);
        require(risk_weight_bps > 0 && risk_weight_bps SLOT_weight 10_000, E::InvalidRiskWeight);
        require(liquidation_threshold_bps > 0 && liquidation_threshold_bps SLOT_threshold 10_000,
            E::InvalidLiquidationThreshold,);
        MarketOwner[market_id] = context::authority(); MarketCollateralAsset[market_id] = collateral_asset;
        MarketCollateralVault[market_id] = collateral_vault; MarketRiskWeightBps[market_id] = risk_weight_bps;
        MarketLiquidationThresholdBps[market_id] = liquidation_threshold_bps;""", "Admin")
    body("set_liquidation_penalty(Name market_id, decimal penalty_bps)", """
        assert_market_owner(market_id: market_id);
        require(penalty_bps >= 0 && penalty_bps SLOT_penalty MAX_LIQUIDATION_PENALTY_BPS, E::InvalidLiquidationPenalty,);
        MarketLiquidationPenaltyBps[market_id] = penalty_bps;""", "Admin")

    owns = "assert_account_owner(account_key: account_key);"
    bound = "assert_account_market(market_id: market_id, account_key: account_key);"
    recalc = "recalc(account_key: account_key);"
    caller = "context::authority()"

    def transfer(src, dst, amount):
        return f"""move_market_collateral(market_id: market_id, source: {src}, destination: {dst}, amount: {amount},);"""

    body("deposit_collateral(Name market_id, Name account_key, quantity amount,)", f"""
        assert_market_exists(market_id: market_id);
        require(amount SLOT_deposit 0, E::InvalidCollateral);
        if AccountOwner.contains(key: account_key) {{ {owns} {bound} }} else {{
            AccountOwner[account_key] = {caller}; AccountMarket[account_key] = market_id;
            AccountCollateral[account_key] = 0; AccountExposure[account_key] = 0;
            AccountHealthBps[account_key] = 10_000; LiquidationCount[account_key] = 0;
        }}
        let collateral_vault = @MarketCollateralVault;
        require({caller} SLOT_other collateral_vault, E::SelfTransfer);
        {transfer(caller, 'collateral_vault', 'amount')}
        AccountCollateral[account_key] = @AccountCollateral SLOT_incoming amount; {recalc}""",
        "AssetOps")
    body("withdraw_collateral(Name account_key, quantity amount)", f"""
        {owns} require(amount SLOT_withdraw 0, E::InvalidCollateral);
        let collateral = @AccountCollateral; require(collateral SLOT_enough amount, E::InsufficientCollateral);
        AccountCollateral[account_key] = collateral SLOT_outgoing amount; {recalc}
        let market_id = account_market(account_key: account_key);
        let threshold = @MarketLiquidationThresholdBps;
        require(@AccountHealthBps SLOT_healthy threshold, E::MarginUnhealthy,);
        let collateral_vault = @MarketCollateralVault;
        {transfer('collateral_vault', caller, 'amount')}""",
        "AssetOps")
    body("approve_exposure(Name market_id, Name account_key, quantity max_exposure,)", f"""
        {owns} {bound} require(max_exposure SLOT_maximum @AccountExposure, E::ApprovalBelowLockedExposure,);
        AccountExposureApproval[account_key] = max_exposure;""", "AssetOps")
    exposure = "(Name market_id, Name account_key, quantity exposure_delta,)"
    controller = f"""assert_market_owner(market_id: market_id); assert_account_exists(account_key: account_key);
        {bound} require(exposure_delta SLOT_positive 0, E::InvalidExposure);"""
    body("lock_exposure" + exposure, f"""
        {controller} let exposure = @AccountExposure SLOT_increase exposure_delta;
        require(exposure SLOT_limit @AccountExposureApproval, E::ExposureNotApproved,);
        AccountExposure[account_key] = exposure; {recalc}""", "Entry")
    body("release_exposure" + exposure, f"""
        {controller} let exposure = @AccountExposure;
        require(exposure SLOT_exposed exposure_delta, E::InsufficientExposure);
        AccountExposure[account_key] = exposure SLOT_decrease exposure_delta; {recalc}""", "Entry")
    body("liquidate_account(Name account_key)", f"""
        assert_account_exists(account_key: account_key); let market_id = account_market(account_key: account_key);
        let health = @AccountHealthBps; let threshold = @MarketLiquidationThresholdBps;
        require(health SLOT_unhealthy threshold, E::AccountHealthy);
        let collateral = @AccountCollateral;
        let seized = liquidation_seizure(market_id: market_id, exposure: @AccountExposure, collateral: collateral,);
        AccountCollateral[account_key] = collateral SLOT_loss seized;
        AccountExposure[account_key] = 0; AccountHealthBps[account_key] = 10_000;
        LiquidationCount[account_key] = @LiquidationCount SLOT_count 1;
        if seized SLOT_move 0 {{
            let collateral_vault = @MarketCollateralVault;
            {transfer('collateral_vault', 'market_owner(market_id: market_id)', 'seized')}
        }}
        return seized;""", "AssetOps", " -> quantity")
    for name, (kind, _, other) in table.items():
        if name not in checked and (kind != "view" or "ledger" in other or checked.intersection(other) - {"liquidation_penalty"}):
            raise ValueError(f"unexpected margin path in {name}")
    return PROJECTION.substitute(values)


PROJECTION = Template("""structure Config (n : Nat) where
  controller : Fin n
  vault : Fin n
  asset : Asset
  weight : Nat
  threshold : Nat
  tick : Nat

structure Account (n : Nat) where
  owner : Fin n
  collateral : Nat
  exposure : Nat
  approval : Nat
  healthBps : Nat
  liquidations : Nat

structure State (n m : Nat) where
  ledger : Ledger.State n
  penalty : Nat
  account : Fin m → Option (Account n)

inductive Call where
  | deposit (amount : Nat)
  | withdraw (amount : Nat)
  | approve (maximum : Nat)
  | lock (amount : Nat)
  | release (amount : Nat)
  | liquidate

structure Update (n : Nat) where
  next : Account n
  src : Fin n
  dst : Fin n
  amount : Nat

namespace Projection

def valid (c : Config n) : Prop :=
  0 < c.weight ∧ c.weight $weight 10000 * S ∧ 0 < c.threshold ∧ c.threshold $threshold 10000 * S ∧ 0 < c.tick

def initial (l : Ledger.State n) : State n m := ⟨l, 500 * S, fun _ => none⟩

def setPenalty (c : Config n) (s : State n m) (actor : Fin n) (q : Nat) : Option (State n m) :=
  if c.controller $controller actor ∧ q $penalty 2000 * S then some { s with penalty := q } else none

def recalc (collateral exposure weight : Nat) : Nat :=
  if exposure $empty 0 then 10000 * S else
    let product := exposure * weight
    let den := product / S
    if den $shift Pricing.up product S then
      collateral * (100000000 * S) * S / product
    else collateral * 100000000 * S / den

def refresh (c : Config n) (x : Account n) :=
  { x with healthBps := recalc x.collateral x.exposure c.weight }

def empty (actor : Fin n) : Account n := ⟨actor, 0, 0, 0, 10000 * S, 0⟩

def unchanged (x : Account n) : Update n := ⟨x, x.owner, x.owner, 0⟩

def prepare (c : Config n) (penalty : Nat) (actor : Fin n) (old : Option (Account n)) :
    Call → Option (Update n)
  | .deposit q =>
    let x := old.getD (empty actor)
    if q $deposit 0 ∧ x.owner $owner actor ∧ actor $other c.vault then
      some ⟨refresh c { x with collateral := x.collateral $incoming q }, actor, c.vault, q⟩
    else none
  | .withdraw q => old.bind fun x =>
    let y := refresh c { x with collateral := x.collateral $outgoing q }
    if x.owner $owner actor ∧ q $withdraw 0 ∧ x.collateral $enough q ∧ y.healthBps $healthy c.threshold then
      some ⟨y, c.vault, actor, q⟩
    else none
  | .approve q => old.bind fun x =>
    if x.owner $owner actor ∧ q $maximum x.exposure then
      some (unchanged { x with approval := q })
    else none
  | .lock q => old.bind fun x =>
    let next := x.exposure $increase q
    if c.controller $controller actor ∧ q $positive 0 ∧ next $limit x.approval then
      some (unchanged (refresh c { x with exposure := next }))
    else none
  | .release q => old.bind fun x =>
    if c.controller $controller actor ∧ q $positive 0 ∧ x.exposure $exposed q then
      some (unchanged (refresh c { x with exposure := x.exposure $decrease q }))
    else none
  | .liquidate => old.bind fun x =>
    let q := seize x.collateral x.exposure penalty c.tick
    if x.healthBps $unhealthy c.threshold then
      let y := { x with
        collateral := x.collateral $loss q, exposure := 0,
        healthBps := 10000 * S, liquidations := x.liquidations $count 1 }
      some ⟨y, c.vault, c.controller, q⟩
    else none

def move (c : Config n) (auth : Admit n) (l : Ledger.State n) (u : Update n) :=
  if u.amount $move 0 then step auth l ⟨c.asset, .transfer u.src u.dst u.amount⟩ else some l

def put (s : State n m) (id : Fin m) (x : Account n) :=
  fun j => if j = id then some x else s.account j

def execute (c : Config n) (auth : Admit n) (s : State n m) (id : Fin m)
    (actor : Fin n) (call : Call) : Option (State n m) :=
  (prepare c s.penalty actor (s.account id) call).bind fun u =>
    (move c auth s.ledger u).map fun out =>
      { s with ledger := out, account := put s id u.next }

end Projection""")


def check(source: str, model: str):
    def code(text):
        text = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        if any(x in text for x in ('"', '/-', '-/')):
            raise ValueError("unreviewed literal or comment in margin model")
        return text

    lean = code(model)
    rollback = """def applyCall (c : Config n) (auth : Admit n) (s : State n m) (id : Fin m)
    (actor : Fin n) (call : Call) :=
  (execute c auth s id actor call).getD s"""
    if (lean.count("namespace Projection") != 1 or "\n" + project(source) + "\n" not in lean
            or "\n" + rollback + "\n\n" not in lean):
        raise ValueError("review margin operations against MarginExecution.Projection")
    for module, definition in (
        ("Markets", "def S : Nat := 10 ^ 28"),
        ("Markets", """def health (collateral exposure weight : Nat) :=
  if exposure = 0 then 10000 * S
  else collateral * 100000000 * S * S / (exposure * weight)"""),
        ("Markets", """def seize (collateral exposure penalty tick : Nat) :=
  min collateral (Pricing.down (exposure * (10000 * S + penalty)) (10000 * S) tick)"""),
        ("Pricing", "def down (x d tick : Nat) := x / (tick * d) * tick"),
        ("Pricing", "def up (x d : Nat) := (x + d - 1) / d"),
    ):
        related = code(MODEL.with_name(module + ".lean").read_text())
        if "\n" + definition + "\n\n" not in related:
            raise ValueError(f"review arithmetic in {module}.lean")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Portfolio margin guards, exposure limits and collateral effects match the Lean projection")
