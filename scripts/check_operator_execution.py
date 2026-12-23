"""Check OperatorRegistry guards, custody routes, roles and updates.

The asset definition lookup supplies each positive tick. The host authenticates
the caller and checks the required role, precision and ledger admission. The
registry's 5,000-bps health comparison is the bit tracked in Staking.Operator.
"""
from __future__ import annotations

import re
from string import Template

from check_asset_access import declarations
from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = ROOT / "contracts/operators/registry.ko"
MODEL = ROOT / "formal/SoraSwap/OperatorExecution.lean"


def expand(fragment: str) -> list[str]:
    text = re.sub(r"\bread_([A-Z]\w*)", r"Operator\1.get(key: service).unwrap_or(default: 0)", fragment)
    text = re.sub(r"\bset_([A-Z]\w*)", r"Operator\1[service]", text)
    return tokens(text.replace("caller()", "context::authority()").replace("height()", "context::block_height()")
                  .replace("E::", "OperatorError::"))


def project(source: str) -> str:
    words = reviewed_tokens(source)
    table = declarations(words)
    if words[:3] != ["seiyaku", "OperatorRegistry", "{"] or words.count("const") != 2:
        raise ValueError("unexpected operator registry or delay constants")
    values = {}
    for setting in ("DEFAULT", "MAX"):
        key = setting + "_UNBOND_DELAY_SLOTS"
        start = words.index(key)
        if (words[start-2:start] != ["const", "int"] or words[start+1] != "=" or
                not words[start+2].isdigit() or words[start+3] != ";"):
            raise ValueError("review operator delay constants")
        values[setting] = words[start+2]
    fields = {
        "AccountId": "Owner BondVault FeeVault",
        "AssetDefinitionId": "BondAsset FeeAsset",
        "quantity": "MinBond Bonded FeesAccrued Unbonding",
        "decimal": "HealthBps",
        "int": "LastHeartbeatSlot Jailed UnbondReleaseSlot",
    }
    layout = [tokens(f"state StateMap<Name, {kind}> Operator{name};")
              for kind, names in fields.items() for name in names.split()]
    layout.append(tokens("state StateMap<Name, int> RegistrySetting;"))
    offsets = [i for i, word in enumerate(words) if word == "state"]
    if len(offsets) != len(layout) or any(not any(words[i:i+len(row)] == row for i in offsets) for row in layout):
        raise ValueError("review operator storage layout")
    checked = set()
    ops = {"==": "=", "!=": "≠", ">=": "≥", "<=": "≤", "<": "<", ">": ">", "+": "+", "-": "-"}
    for fragment in OPERATIONS.split("\n\n"):
        pattern = expand(fragment)
        index = pattern.index("fn") + 1
        name = pattern[index]
        checked.add(name)
        kind = "private" if index == 1 else "kotoage"
        if name not in table or table[name][0] != kind:
            raise ValueError(f"missing operator function or changed visibility for {name}")
        start = next(i for i, w in enumerate(words) if w == name and words[i-1] == "fn") - index
        for slot, word in zip(pattern, words[start:start+len(pattern)], strict=True):
            if slot.startswith("SLOT_"):
                value = ops.get(word)
                if value is None or values.setdefault(slot[5:], value) != value:
                    raise ValueError(f"inconsistent {slot} in {name}")
            elif slot != word:
                raise ValueError(f"expected {slot} in {name}, got {word}")
    for name, (kind, _, body) in table.items():
        if name not in checked and (kind != "view" or "ledger" in body or
                                    checked.intersection(body) - {"unbond_delay_slots"}):
            raise ValueError(f"unreviewed operator path in {name}")
    return PROJECTION.substitute(values)


def check(source: str, model: str):
    def code(text):
        lean = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        if any(x in lean for x in ('"', '/-', '-/')):
            raise ValueError("unreviewed literal or comment in operator model")
        return lean

    lean = code(model)
    if lean.count("namespace Projection") != 1 or "\n" + project(source) + "\n" not in lean:
        raise ValueError("review operator guards against OperatorExecution.Projection")
    staking = code(MODEL.with_name("Staking.lean").read_text()).partition("namespace SoraSwap.Staking.Operator")[2]
    if "\ndef initial : State := ⟨0, 0, 0, 0, 0, 0, true, true⟩\n\n" not in staking:
        raise ValueError("review Staking.Operator initialization")


# Signatures, authorization, postconditions, guards and transfer calls.
OPERATIONS = """fn unbond_delay_key() -> Name { return Name::parse("unbond_delay_slots"); }

fn unbond_delay_slots() -> int {
    return RegistrySetting.get(key: unbond_delay_key()).unwrap_or(default: DEFAULT_UNBOND_DELAY_SLOTS);
}

fn assert_operator_exists(Name service) { require(OperatorOwner.contains(key: service), E::OperatorMissing); }

fn assert_operator_service(Name service) {
    assert_operator_exists(service: service);
    let owner = OperatorOwner.get(key: service).unwrap_or(default: caller());
    require(owner SLOT_owner caller(), E::OperatorMismatch);
}

fn move_asset(AccountId source, AccountId destination, AssetDefinitionId asset, quantity amount,) {
    require(source SLOT_distinct destination, E::SelfTransfer);
    ledger::asset::transfer(source: source, destination: destination, asset_definition: asset, amount: amount,);
}

kotoage fn register_operator(Name service, AccountId operator_owner, AssetDefinitionId bond_asset, AccountId
    bond_vault, AssetDefinitionId fee_asset, AccountId fee_vault, quantity min_bond,) authorize(Admin) {
    require(!OperatorOwner.contains(key: service), E::OperatorAlreadyExists);
    require(min_bond SLOT_minimum 0, E::InvalidMinimumBond); set_Owner = operator_owner; set_BondAsset = bond_asset;
    set_BondVault = bond_vault; set_FeeAsset = fee_asset; set_FeeVault = fee_vault; set_MinBond = min_bond;
    set_Bonded = 0; set_HealthBps = 10_000; set_LastHeartbeatSlot = 0; set_FeesAccrued = 0; set_Jailed = 1;
}

kotoage fn bond(Name service, quantity amount) authorize(AssetOps) {
    assert_operator_service(service: service); require(amount > 0, E::InvalidBond);
    require(OperatorBondAsset.contains(key: service) && OperatorBondVault.contains(key: service),
        E::IncompleteBondConfiguration,); if let Option::some(bond_asset) = OperatorBondAsset.get(key: service) {
        if let Option::some(bond_vault) = OperatorBondVault.get(key: service) {
            move_asset(source: caller(), destination: bond_vault, asset: bond_asset, amount: amount,);
        } else {
            require(false, E::IncompleteBondConfiguration);
        }
    } else {
        require(false, E::IncompleteBondConfiguration);
    }
    let bonded = read_Bonded SLOT_increase amount; set_Bonded = bonded;
    if bonded SLOT_unlocked read_MinBond && read_HealthBps >= 5_000 {
        set_Jailed = 0;
    }
}

kotoage fn request_unbond(Name service, quantity amount) authorize(AssetOps) ensures(read_Bonded == old(read_Bonded)
    - amount) ensures(read_Unbonding == old(read_Unbonding) + amount) {
    assert_operator_service(service: service); require(amount > 0, E::InvalidBond); let bonded = read_Bonded;
    require(amount SLOT_requested bonded, E::InsufficientBond);
    let asset = OperatorBondAsset.get(key: service).expect(E::IncompleteBondConfiguration);
    let definition = ledger::query::asset_definition(asset).expect(E::IncompleteBondConfiguration);
    require(amount.div_round(divisor: 1, scale: definition.numeric_scale.unwrap_or(28), mode: Rounding::floor)
        SLOT_precision amount, E::InvalidAssetPrecision,); let remaining = bonded SLOT_debited amount;
    set_Bonded = remaining; set_Unbonding = read_Unbonding SLOT_join amount;
    set_UnbondReleaseSlot = height() SLOT_deadline unbond_delay_slots(); if remaining SLOT_jail read_MinBond {
        set_Jailed = 1;
    }
}

kotoage fn withdraw_bond(Name service) authorize(AssetOps) -> quantity {
    assert_operator_service(service: service); let amount = read_Unbonding;
    require(amount SLOT_withdraw 0, E::NoUnbondPending);
    require(height() SLOT_mature read_UnbondReleaseSlot, E::UnbondNotReleased,); set_Unbonding = 0;
    move_asset(source: OperatorBondVault.get(key: service).expect(E::IncompleteBondConfiguration), destination:
        caller(), asset: OperatorBondAsset.get(key: service).expect(E::IncompleteBondConfiguration), amount:
        amount,); return amount;
}

kotoage fn set_unbond_delay(int slots) authorize(Admin) {
    require(slots SLOT_delayMin 1 && slots SLOT_delayMax MAX_UNBOND_DELAY_SLOTS, E::InvalidUnbondDelay);
    RegistrySetting[unbond_delay_key()] = slots;
}

kotoage fn heartbeat(Name service, int slot, decimal health_bps) authorize(Entry) {
    assert_operator_service(service: service); require(read_Bonded SLOT_stake read_MinBond, E::BondBelowMinimum,);
    require(slot SLOT_recent read_LastHeartbeatSlot, E::InvalidHeartbeatSlot,);
    require(slot SLOT_clock height(), E::HeartbeatFromFuture);
    require(health_bps SLOT_healthMin 0 && health_bps SLOT_healthMax 10_000, E::InvalidHealth);
    set_LastHeartbeatSlot = slot; set_HealthBps = health_bps; if health_bps < 5_000 {
        set_Jailed = 1;
    } else {
        set_Jailed = 0;
    }
}

kotoage fn accrue_fees(Name service, quantity amount) authorize(AssetOps) {
    assert_operator_exists(service: service); require(amount > 0, E::InvalidFees);
    require(OperatorFeeAsset.contains(key: service) && OperatorFeeVault.contains(key: service),
        E::IncompleteFeeConfiguration,); if let Option::some(fee_asset) = OperatorFeeAsset.get(key: service) {
        if let Option::some(fee_vault) = OperatorFeeVault.get(key: service) {
            move_asset(source: caller(), destination: fee_vault, asset: fee_asset, amount: amount,);
        } else {
            require(false, E::IncompleteFeeConfiguration);
        }
    } else {
        require(false, E::IncompleteFeeConfiguration);
    }
    set_FeesAccrued = read_FeesAccrued SLOT_fees amount;
}

kotoage fn claim_fees(Name service) authorize(AssetOps) -> quantity {
    assert_operator_service(service: service);
    require(OperatorJailed.get(key: service).unwrap_or(default: 1) SLOT_jailed 0, E::OperatorJailed,);
    let amount = read_FeesAccrued; require(amount SLOT_claim 0, E::NoFeesAccrued);
    require(OperatorFeeAsset.contains(key: service) && OperatorFeeVault.contains(key: service),
        E::IncompleteFeeConfiguration,); if let Option::some(fee_asset) = OperatorFeeAsset.get(key: service) {
        if let Option::some(fee_vault) = OperatorFeeVault.get(key: service) {
            move_asset(source: fee_vault, destination: caller(), asset: fee_asset, amount: amount,);
        } else {
            require(false, E::IncompleteFeeConfiguration);
        }
    } else {
        require(false, E::IncompleteFeeConfiguration);
    }
    set_FeesAccrued = 0; return amount;
}"""


PROJECTION = Template("""structure Terms (n : Nat) where
  owner : Fin n
  bond : Asset
  bondVault : Fin n
  fee : Asset
  feeVault : Fin n
  minimum : Nat

structure Service (n : Nat) where
  terms : Terms n
  funds : Staking.Operator.State
  last : Nat

structure State (n m : Nat) where
  ledger : Ledger.State n
  delay : Option Nat
  book : Fin m → Option (Service n)

inductive Role
  | admin | assetOps | entry
  deriving DecidableEq

structure Context (n : Nat) where
  actor : Fin n
  now : Nat
  granted : Role → Bool
  auth : Admit n

inductive Task
  | bond (q : Nat)
  | request (q : Nat)
  | withdraw
  | heartbeat (slot : Nat) (health : Int)
  | accrue (q : Nat)
  | claim

inductive Call (n m : Nat)
  | register (id : Fin m) (terms : Terms n)
  | setDelay (slots : Nat)
  | act (id : Fin m) (task : Task)

inductive Flow (n : Nat)
  | none
  | deposit (coin : Asset) (src dst : Fin n) (amount : Nat)
  | release (coin : Asset) (src dst : Fin n) (amount : Nat)

structure Plan (n : Nat) where
  next : Service n
  event : Event
  flow : Flow n

structure Receipt (n m : Nat) where
  event : Option (Fin m × Event)
  flow : Flow n

structure Result (n m : Nat) where
  state : State n m
  receipt : Receipt n m

namespace Projection

def initial (l : Ledger.State n) : State n m := ⟨l, none, fun _ => none⟩

def put (s : State n m) (id : Fin m) (x : Service n) :=
  fun j => if j = id then some x else s.book j

def role : Call n m → Role
  | .register .. | .setDelay .. => .admin
  | .act _ (.heartbeat ..) => .entry
  | .act _ _ => .assetOps

def delaySlots (delay : Option Nat) := delay.getD $DEFAULT

def prepare (tick : Asset → Nat) (delay : Option Nat) (ctx : Context n) (x : Service n) :
    Task → Option (Plan n)
  | .bond q =>
    let f := x.funds
    let bonded := f.bonded $increase q
    let next := { f with
      bonded, bondCash := f.bondCash + q,
      jailed := if bonded $unlocked x.terms.minimum ∧ f.healthy then false else f.jailed }
    if x.terms.owner $owner ctx.actor ∧ q > 0 then
      some ⟨{ x with funds := next }, .bond ctx.actor.val q,
        .deposit x.terms.bond ctx.actor x.terms.bondVault q⟩
    else none
  | .request q =>
    let f := x.funds
    let unit := tick x.terms.bond
    let remaining := f.bonded $debited q
    let next := { f with
      bonded := remaining, pending := f.pending $join q, due := ctx.now $deadline delaySlots delay,
      jailed := if remaining $jail x.terms.minimum then true else f.jailed }
    if x.terms.owner $owner ctx.actor ∧ q > 0 ∧ q $requested f.bonded ∧ q / unit * unit $precision q then
      some ⟨{ x with funds := next }, .request ctx.actor.val ctx.now q, .none⟩
    else none
  | .withdraw =>
    let f := x.funds
    let next := { f with pending := 0, bondCash := f.bondCash - f.pending }
    if x.terms.owner $owner ctx.actor ∧ f.pending $withdraw 0 ∧ ctx.now $mature f.due then
      some ⟨{ x with funds := next }, .withdraw ctx.actor.val ctx.now f.pending,
        .release x.terms.bond x.terms.bondVault ctx.actor f.pending⟩
    else none
  | .heartbeat slot health =>
    let healthy := decide (health ≥ 5000 * 10^28)
    let next := { x.funds with healthy, jailed := !healthy }
    if x.terms.owner $owner ctx.actor ∧ x.funds.bonded $stake x.terms.minimum ∧
        slot $recent x.last ∧ slot $clock ctx.now ∧ health $healthMin 0 ∧ health $healthMax 10000 * 10^28 then
      some ⟨{ x with funds := next, last := slot }, .heartbeat ctx.actor.val, .none⟩
    else none
  | .accrue q =>
    let next := { x.funds with fees := x.funds.fees $fees q, feeCash := x.funds.feeCash + q }
    if q > 0 then
      some ⟨{ x with funds := next }, .accrue q, .deposit x.terms.fee ctx.actor x.terms.feeVault q⟩
    else none
  | .claim =>
    let f := x.funds
    let next := { f with fees := 0, feeCash := f.feeCash - f.fees }
    if x.terms.owner $owner ctx.actor ∧ f.jailed $jailed false ∧ f.fees $claim 0 then
      some ⟨{ x with funds := next }, .claim ctx.actor.val f.fees,
        .release x.terms.fee x.terms.feeVault ctx.actor f.fees⟩
    else none

def move (auth : Admit n) (l : Ledger.State n) : Flow n → Option (Ledger.State n)
  | .none => some l
  | .deposit a src dst q | .release a src dst q =>
    if src $distinct dst then step auth l ⟨a, .transfer src dst q⟩ else none

def silent : Receipt n m := ⟨none, .none⟩

def perform (tick : Asset → Nat) (ctx : Context n) (s : State n m) : Call n m → Option (Result n m)
  | .register id terms =>
    if (s.book id).isNone ∧ terms.minimum $minimum 0 then
      some ⟨{ s with book := put s id ⟨terms, Staking.Operator.initial, 0⟩ }, silent⟩
    else none
  | .setDelay slots =>
    if slots $delayMin 1 ∧ slots $delayMax $MAX then some ⟨{ s with delay := some slots }, silent⟩ else none
  | .act id task => (s.book id).bind fun x =>
    (prepare tick s.delay ctx x task).bind fun p =>
      (move ctx.auth s.ledger p.flow).map fun out =>
        ⟨{ s with ledger := out, book := put s id p.next }, ⟨some (id, p.event), p.flow⟩⟩

def execute (tick : Asset → Nat) (ctx : Context n) (s : State n m) (call : Call n m) :=
  if ctx.granted (role call) then perform tick ctx s call else none

def applyCall (tick : Asset → Nat) (ctx : Context n) (s : State n m) (call : Call n m) :=
  (execute tick ctx s call).getD ⟨s, silent⟩

end Projection""")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Operator roles, custody, fee, heartbeat and unbond guards match the Lean projection")
