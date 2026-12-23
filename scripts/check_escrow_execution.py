"""Check escrow and intent execution against reviewed token templates.

The source restriction includes storage, trigger wiring, authorization,
guard order, transfers and updates. SLOT_ operators supply the indicated
Lean expressions. The remaining translation is a reviewed correspondence,
assuming separate books, complete records, faithful name/event and caller
decoding, successful scale lookup, representable arithmetic and host
precision checks. Lean proves the resulting atomic state transitions.
"""
from __future__ import annotations

import re
from string import Template

from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

ESCROW = ROOT / "contracts/escrow/conditional_escrow.ko"
ROUTER = ROOT / "contracts/intents/settlement_router.ko"
MODEL = ROOT / "formal/SoraSwap/EscrowExecution.lean"


def expand(template: str, prefix: str) -> list[str]:
    key = prefix.lower() + "_id"
    text = re.sub(r"\bread_([A-Z]\w*)", rf"{prefix}\1.get(key: {key}).unwrap_or(default: 0)", template)
    text = re.sub(r"\bset_([A-Z]\w*)", rf"{prefix}\1[{key}]", text)
    supply = "ledger::asset::total_supply(asset_definition: coin)"
    return tokens(text.replace("same_supply", f"forall(AssetDefinitionId coin: {supply} == old({supply}))")
                  .replace("caller()", "context::authority()").replace("height()", "context::block_height()")
                  .replace("E::", prefix + "Error::"))


def project(escrow: str, router: str) -> str:
    ops = {"==": "=", "!=": "≠", ">=": "≥", "<=": "≤", "<": "<", ">": ">", "+": "+", "-": "-"}
    values = {}
    for source, template, prefix in ((escrow, CONDITIONAL, "Escrow"), (router, INTENT, "Intent")):
        pattern = expand(template, prefix)
        for index, (slot, word) in enumerate(zip(pattern, reviewed_tokens(source), strict=True)):
            if slot.startswith("SLOT_"):
                value = ops.get(word)
                if value is None or values.setdefault(slot[5:], value) != value:
                    raise ValueError(f"inconsistent {slot} in {prefix}")
            elif slot != word:
                raise ValueError(f"{prefix} token {index} expected {slot}, got {word}")
    return PROJECTION.substitute(values)


def check(escrow: str, router: str, model: str):
    def code(text):
        lean = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        if any(x in lean for x in ('"', '/-', '-/')):
            raise ValueError("unreviewed literal or comment in escrow model")
        return lean

    lean = code(model)
    if lean.count("namespace Projection") != 1 or "\n" + project(escrow, router) + "\n" not in lean:
        raise ValueError("review escrow and intent calls against EscrowExecution.Projection")
    base = code(MODEL.with_name("Escrow.lean").read_text())
    write = """def write (s : State n) (id : Nat) (r : Row n) (out : L n) : State n :=
  ⟨out, fun k => if k = id then some r else s.book k⟩"""
    if "\n" + write + "\n" not in base:
        raise ValueError("review Escrow.write mapping")


CONDITIONAL = r"""seiyaku ConditionalEscrow {
permission AssetOps;
error enum EscrowError {
    EscrowMissing = 1, EscrowIncomplete = 2, EscrowAlreadyExists = 3, InvalidAmount = 4,
    InvalidExpiry = 5, InvalidCondition = 6, EscrowNotOpen = 7, ConditionMismatch = 8,
    EscrowExpired = 9, TakerMismatch = 10, MakerMismatch = 11, NoExpiry = 12,
    EscrowStillLive = 13, InvalidTriggerPayload = 14, SelfTransfer = 15,
}

state AccountId EscrowContractId;
state StateMap<Name, AccountId> EscrowMaker;
state StateMap<Name, AccountId> EscrowTaker;
state StateMap<Name, AssetDefinitionId> EscrowAsset;
state StateMap<Name, quantity> EscrowAmount;
state StateMap<Name, int> EscrowExpirySlot;
state StateMap<Name, int> EscrowConditionCode;
state StateMap<Name, int> EscrowStatus;
state StateMap<Name, int> EscrowAcceptedSlot;
state StateMap<Name, int> EscrowRefundedSlot;

fn assert_escrow_exists(Name escrow_id) {
    require(EscrowMaker.contains(key: escrow_id), E::EscrowMissing);
}

fn assert_complete_escrow(Name escrow_id) {
    assert_escrow_exists(escrow_id: escrow_id);
    require(EscrowTaker.contains(key: escrow_id) && EscrowAsset.contains(key: escrow_id) &&
        EscrowAmount.contains(key: escrow_id) && EscrowExpirySlot.contains(key: escrow_id) &&
        EscrowConditionCode.contains(key: escrow_id) && EscrowStatus.contains(key: escrow_id),
        E::EscrowIncomplete,);
}

fn move_asset_if_needed(AccountId source, AccountId destination, AssetDefinitionId asset, quantity amount,) {
    if amount SLOT_positive 0 {
        require(source SLOT_distinct destination, E::SelfTransfer); prove(source != destination && amount > 0);
        ledger::asset::transfer(source: source, destination: destination, asset_definition: asset, amount:
            amount,);
        prove(forall(AccountId who, AssetDefinitionId coin: ledger::asset::balance(account: who, asset_definition:
            coin) == old(ledger::asset::balance(account: who, asset_definition: coin)) - (who == source && coin ==
            asset ? amount : 0) + (who == destination && coin == asset ? amount : 0))); prove(same_supply);
    }
}

fn accept_impl(Name escrow_id, int condition_code, bool triggered) -> quantity {
    assert_complete_escrow(escrow_id: escrow_id); require(read_Status SLOT_status 1, E::EscrowNotOpen,);
    require(read_ConditionCode SLOT_matchCode condition_code, E::ConditionMismatch,); let current_slot = height();
    let expiry_slot = read_ExpirySlot; if expiry_slot > 0 {
        require(current_slot SLOT_live expiry_slot, E::EscrowExpired);
    }
    let taker = EscrowTaker.get(key: escrow_id).unwrap_or(default: caller()); if !triggered {
        require(taker SLOT_taker caller(), E::TakerMismatch);
    }
    let amount = read_Amount; set_Status = 2; set_AcceptedSlot = current_slot;
    if let Option::some(asset) = EscrowAsset.get(key: escrow_id) {
        move_asset_if_needed(source: EscrowContractId, destination: taker, asset: asset, amount: amount,);
    } else {
        require(false, E::EscrowIncomplete);
    }
    return amount;
}

hajimari(AccountId escrow_account) {
    EscrowContractId = escrow_account; ledger::permission::grant(account: caller(), permission:
        Json::parse("{\"name\":\"CanExecuteTrigger\",\"payload\":{\"trigger\":\"soraswap_escrow_settle\"}}"),
    );
}

trigger soraswap_escrow_settle -> native_by_call_settle {
    on execute trigger soraswap_escrow_settle; repeats indefinitely; metadata {
        tag: "soraswap"; "module": "escrow.conditional_escrow";
    }
}

view fn main() authorize(anyone) -> int {
    return 1;
}

kotoage fn open_escrow(Name escrow_id, AccountId taker, AssetDefinitionId asset, quantity amount, int expiry_slot,
    int condition_code,) authorize(AssetOps) {
    require(!EscrowMaker.contains(key: escrow_id), E::EscrowAlreadyExists);
    require(amount SLOT_nonzero 0, E::InvalidAmount);
    require(expiry_slot == 0 || expiry_slot SLOT_expiry height(), E::InvalidExpiry,);
    require(condition_code SLOT_condition 0, E::InvalidCondition);
    move_asset_if_needed(source: caller(), destination: EscrowContractId, asset: asset, amount: amount,);
    set_Maker = caller(); set_Taker = taker; set_Asset = asset; set_Amount = amount; set_ExpirySlot = expiry_slot;
    set_ConditionCode = condition_code; set_Status = 1; set_AcceptedSlot = 0; set_RefundedSlot = 0;
}

kotoage fn accept_escrow(Name escrow_id, int condition_code) authorize(AssetOps) -> quantity {
    return accept_impl(escrow_id: escrow_id, condition_code: condition_code, triggered: false);
}

kotoage fn native_by_call_settle() authorize(AssetOps) -> quantity {
    let trigger_event = context::trigger_event();
    if let Option::some(escrow_id) = trigger_event.get_name(Name::parse("escrow_id")) {
        if let Option::some(condition_code) = trigger_event.get_int(Name::parse("condition_code"),) {
            return accept_impl(escrow_id: escrow_id, condition_code: condition_code, triggered: true,);
        }
    }
    require(false, E::InvalidTriggerPayload); return 0;
}

kotoage fn cancel_escrow(Name escrow_id) authorize(AssetOps) -> quantity {
    assert_complete_escrow(escrow_id: escrow_id);
    let maker = EscrowMaker.get(key: escrow_id).unwrap_or(default: caller());
    require(maker SLOT_owner caller(), E::MakerMismatch); require(read_Status SLOT_status 1, E::EscrowNotOpen,);
    let amount = read_Amount; set_Status = 3; set_RefundedSlot = height();
    if let Option::some(asset) = EscrowAsset.get(key: escrow_id) {
        move_asset_if_needed(source: EscrowContractId, destination: maker, asset: asset, amount: amount,);
    } else {
        require(false, E::EscrowIncomplete);
    }
    return amount;
}

kotoage fn refund_expired(Name escrow_id) authorize(AssetOps) -> quantity {
    assert_complete_escrow(escrow_id: escrow_id); require(read_Status SLOT_status 1, E::EscrowNotOpen,);
    let current_slot = height(); let expiry_slot = read_ExpirySlot;
    require(expiry_slot SLOT_finite 0, E::NoExpiry);
    require(current_slot SLOT_expired expiry_slot, E::EscrowStillLive); let amount = read_Amount;
    let maker = EscrowMaker.get(key: escrow_id).unwrap_or(default: caller()); set_Status = 4;
    set_RefundedSlot = current_slot; if let Option::some(asset) = EscrowAsset.get(key: escrow_id) {
        move_asset_if_needed(source: EscrowContractId, destination: maker, asset: asset, amount: amount,);
    } else {
        require(false, E::EscrowIncomplete);
    }
    return amount;
}

view fn escrow_state(Name escrow_id) authorize(anyone) -> (int, quantity, int, int, int, int) {
    var int registered = 0; if EscrowMaker.contains(key: escrow_id) {
        registered = 1;
    }
    return (registered, read_Amount, read_ExpirySlot, read_ConditionCode, read_Status, read_AcceptedSlot +
        read_RefundedSlot);
}

view fn escrow_config() authorize(anyone) -> AccountId {
    return EscrowContractId;
}

}"""

INTENT = """seiyaku IntentSettlementRouter {
permission AssetOps;
error enum IntentError {
    IntentMissing = 1, OwnerMismatch = 2, IntentAlreadyExists = 3, IdenticalAssets = 4,
    InvalidAmountIn = 5, InvalidMinimumOutput = 6, InvalidSolverFee = 7, InvalidDeadline = 8,
    InvalidNonce = 9, IntentNotOpen = 10, InsufficientOutput = 11, IntentExpired = 12,
    IntentIncomplete = 13, InvalidAssetPrecision = 14, AssetDefinitionMissing = 15, SelfTransfer = 16,
}

state AccountId RouterCustodyAccount;
state AccountId RouterFeeAccount;
state StateMap<Name, AccountId> IntentOwner;
state StateMap<Name, AssetDefinitionId> IntentInputAsset;
state StateMap<Name, AssetDefinitionId> IntentOutputAsset;
state StateMap<Name, quantity> IntentAmountIn;
state StateMap<Name, quantity> IntentMinOut;
state StateMap<Name, int> IntentSolverFeeBps;
state StateMap<Name, int> IntentDeadlineSlot;
state StateMap<Name, int> IntentNonce;
state StateMap<Name, int> IntentStatus;
state StateMap<Name, AccountId> IntentSolver;
state StateMap<Name, quantity> IntentAmountOut;
state StateMap<Name, quantity> IntentSolverFee;
state StateMap<Name, int> IntentFillSlot;

fn checked_asset_scale(AssetDefinitionId _ asset, quantity _ amount) -> int {
    let definition = ledger::query::asset_definition(asset).expect(E::AssetDefinitionMissing);
    let scale = definition.numeric_scale.unwrap_or(28);
    require(amount.div_round(divisor: 1, scale: scale, mode: Rounding::floor) SLOT_precise amount,
        E::InvalidAssetPrecision); return scale;
}

fn solver_fee(quantity _ amount, int _ bps, int _ scale) -> quantity {
    return amount.mul_div_round(multiplier: decimal::from_int(value: bps), divisor: 10_000, scale: scale, mode:
        Rounding::floor,);
}

fn move_asset(AccountId source, AccountId destination, AssetDefinitionId asset, quantity amount,) {
    if amount SLOT_positive 0 {
        require(source SLOT_distinct destination, E::SelfTransfer);
        ledger::asset::transfer(source: source, destination: destination, asset_definition: asset, amount:
            amount,);
    }
}

fn assert_intent_exists(Name intent_id) {
    require(IntentOwner.contains(key: intent_id), E::IntentMissing);
}

fn assert_intent_complete(Name intent_id) {
    assert_intent_exists(intent_id: intent_id);
    require(IntentInputAsset.contains(key: intent_id) && IntentOutputAsset.contains(key: intent_id) &&
        IntentAmountIn.contains(key: intent_id) && IntentMinOut.contains(key: intent_id) &&
        IntentSolverFeeBps.contains(key: intent_id) && IntentDeadlineSlot.contains(key: intent_id) &&
        IntentStatus.contains(key: intent_id), E::IntentIncomplete,);
}

fn intent_owner(Name intent_id) -> AccountId {
    assert_intent_exists(intent_id: intent_id);
    return IntentOwner.get(key: intent_id).unwrap_or(default: caller());
}

fn assert_intent_owner(Name intent_id) {
    require(intent_owner(intent_id: intent_id) SLOT_owner caller(), E::OwnerMismatch,);
}

hajimari(AccountId custody_account, AccountId fee_account) {
    require(custody_account SLOT_custody fee_account, E::SelfTransfer); RouterCustodyAccount = custody_account;
    RouterFeeAccount = fee_account;
}

view fn main() authorize(anyone) -> int {
    return 1;
}

view fn router_config() authorize(anyone) -> (AccountId, AccountId) {
    return (RouterCustodyAccount, RouterFeeAccount);
}

kotoage fn open_intent(Name intent_id, AssetDefinitionId input_asset, AssetDefinitionId output_asset, quantity
    amount_in, quantity min_out, int solver_fee_bps, int deadline_slot, int nonce,) authorize(AssetOps) {
    require(!IntentOwner.contains(key: intent_id), E::IntentAlreadyExists);
    require(input_asset SLOT_pair output_asset, E::IdenticalAssets);
    require(amount_in SLOT_nonzero 0, E::InvalidAmountIn);
    require(min_out SLOT_minimum 0, E::InvalidMinimumOutput);
    require(solver_fee_bps SLOT_low 0 && solver_fee_bps SLOT_high 10_000, E::InvalidSolverFee);
    require(deadline_slot SLOT_opening height(), E::InvalidDeadline); require(nonce SLOT_nonce 0, E::InvalidNonce);
    checked_asset_scale(input_asset, amount_in);
    move_asset(source: caller(), destination: RouterCustodyAccount, asset: input_asset, amount: amount_in,);
    set_Owner = caller(); set_InputAsset = input_asset; set_OutputAsset = output_asset; set_AmountIn = amount_in;
    set_MinOut = min_out; set_SolverFeeBps = solver_fee_bps; set_DeadlineSlot = deadline_slot; set_Nonce = nonce;
    set_Status = 1; set_AmountOut = 0; set_SolverFee = 0; set_FillSlot = 0;
}

kotoage fn cancel_intent(Name intent_id) authorize(AssetOps) {
    assert_intent_owner(intent_id: intent_id); assert_intent_complete(intent_id: intent_id);
    require(read_Status SLOT_status 1, E::IntentNotOpen,); let amount_in = read_AmountIn;
    if let Option::some(input_asset) = IntentInputAsset.get(key: intent_id) {
        move_asset(source: RouterCustodyAccount, destination: caller(), asset: input_asset, amount: amount_in,);
    } else {
        require(false, E::IntentIncomplete);
    }
    set_Status = 3;
}

kotoage fn fill_intent(Name intent_id, quantity amount_out) authorize(AssetOps) {
    assert_intent_complete(intent_id: intent_id); require(read_Status SLOT_status 1, E::IntentNotOpen,);
    require(amount_out SLOT_meets read_MinOut, E::InsufficientOutput,); let fill_slot = height();
    require(fill_slot SLOT_deadline read_DeadlineSlot, E::IntentExpired,); let solver = caller();
    require(solver SLOT_solver RouterCustodyAccount, E::SelfTransfer);
    let owner = intent_owner(intent_id: intent_id); let amount_in = read_AmountIn;
    let input_asset = IntentInputAsset.get(key: intent_id).expect(E::IntentIncomplete);
    let output_asset = IntentOutputAsset.get(key: intent_id).expect(E::IntentIncomplete);
    let fee = solver_fee(amount_in, read_SolverFeeBps, checked_asset_scale(input_asset, amount_in));
    let solver_input = amount_in SLOT_net fee; checked_asset_scale(output_asset, amount_out);
    if solver SLOT_separate owner {
        move_asset(source: solver, destination: owner, asset: output_asset, amount: amount_out,);
    }
    move_asset(source: RouterCustodyAccount, destination: solver, asset: input_asset, amount: solver_input,);
    move_asset(source: RouterCustodyAccount, destination: RouterFeeAccount, asset: input_asset, amount: fee,);
    set_Status = 2; set_Solver = solver; set_AmountOut = amount_out; set_SolverFee = fee; set_FillSlot = fill_slot;
}

view fn intent_state(Name intent_id,) authorize(anyone) -> (int, int, quantity, quantity, int, int, int, int,
    quantity, quantity) {
    var int registered = 0; var int solver_bound = 0; if IntentOwner.contains(key: intent_id) {
        registered = 1;
    }
    if IntentSolver.contains(key: intent_id) {
        solver_bound = 1;
    }
    return (registered, read_Status, read_AmountIn, read_MinOut, read_SolverFeeBps, read_DeadlineSlot, read_Nonce,
        solver_bound, read_AmountOut, read_SolverFee);
}

}"""

PROJECTION = Template("""inductive Venue
  | escrow | router
  deriving DecidableEq

structure Context (n : Nat) where
  actor : Fin n
  slot : Nat
  assetOps : Bool
  eventId : Option Nat
  eventCode : Option Int
  auth : Ledger.Admit n

inductive Call (n : Nat)
  | openEscrow (taker : Fin n) (asset : Ledger.Asset) (amount : Nat) (expiry code : Int)
  | openIntent (input output : Ledger.Asset) (amount minimum : Nat) (bps deadline nonce : Int)
  | accept (code : Int)
  | trigger
  | refund
  | cancel
  | fill (amount : Nat)

structure Result (n : Nat) where
  state : State n
  receipt : Option (Receipt n)

namespace Projection

def initial (l : L n) : State n := ⟨l, fun _ => none⟩

def status (r : Option (Receipt n)) :=
  match r with
  | none => 1
  | some ⟨_, _, .accepted ..⟩ | some ⟨_, _, .filled ..⟩ => 2
  | some ⟨_, _, .cancelled⟩ => 3
  | some ⟨_, _, .refunded⟩ => 4

def venue (k : Kind n) : Venue :=
  match k with
  | .escrow .. => .escrow
  | .intent .. => .router

def move (auth : Ledger.Admit n) (l : L n) (asset : Ledger.Asset) (src dst : Fin n) (q : Nat) :=
  if q $positive 0 then
    if src $distinct dst then Ledger.step auth l ⟨asset, .transfer src dst q⟩ else none
  else some l

abbrev precise (c : Config n) (asset : Ledger.Asset) (q : Nat) :=
  q / c.tick asset * c.tick asset $precise q

def fund (c : Config n) (ctx : Context n) (s : State n) (id : Nat) (o : Offer n) :=
  if (s.book id).isNone then
    (move ctx.auth s.ledger o.asset ctx.actor c.custody o.amount).map fun l =>
      Result.mk (write s id ⟨o, ctx.slot, none⟩ l) none
  else none

def finish (ctx : Context n) (s : State n) (id : Nat) (r : Row n) (outcome : Outcome) (l : L n) :=
  let receipt := some (Receipt.mk ctx.actor ctx.slot outcome)
  Result.mk (write s id { r with result := receipt } l) receipt

def accept (c : Config n) (ctx : Context n) (s : State n) (id : Nat) (r : Row n)
    (code : Int) (triggered : Bool) :=
  match r.terms.kind with
  | .escrow taker stored =>
    if (stored : Int) $matchCode code ∧ (r.terms.expiry = 0 ∨ ctx.slot $live r.terms.expiry) ∧
        (triggered ∨ taker $taker ctx.actor) then
      (move ctx.auth s.ledger r.terms.asset c.custody taker r.terms.amount).map
        (finish ctx s id r (.accepted stored triggered))
    else none
  | _ => none

def resolve (c : Config n) (ctx : Context n) (s : State n) (id : Nat) (r : Row n) :
    Call n → Option (Result n)
  | .accept code => accept c ctx s id r code false
  | .trigger => ctx.eventCode.bind fun code =>
    if ctx.eventId = some id then accept c ctx s id r code true else none
  | .cancel =>
    if r.terms.owner $owner ctx.actor then
      (move ctx.auth s.ledger r.terms.asset c.custody ctx.actor r.terms.amount).map
        (finish ctx s id r .cancelled)
    else none
  | .refund =>
    match r.terms.kind with
    | .escrow .. =>
      if r.terms.expiry $finite 0 ∧ ctx.slot $expired r.terms.expiry then
        (move ctx.auth s.ledger r.terms.asset c.custody r.terms.owner r.terms.amount).map
          (finish ctx s id r .refunded)
      else none
    | _ => none
  | .fill q =>
    let o := r.terms
    match o.kind with
    | .intent output minimum bps _ =>
      if q $meets minimum ∧ ctx.slot $deadline o.expiry ∧ ctx.actor $solver c.custody ∧
          precise c o.asset o.amount ∧ precise c output q then
        let cost := o.amount * bps / (c.tick o.asset * 10000) * c.tick o.asset
        let delivery := if ctx.actor $separate o.owner then q else 0
        (move ctx.auth s.ledger output ctx.actor o.owner delivery).bind fun a =>
          (move ctx.auth a o.asset c.custody ctx.actor (o.amount $net cost)).bind fun b =>
            (move ctx.auth b o.asset c.custody c.fees cost).map
              (finish ctx s id r (.filled q cost))
      else none
    | _ => none
  | _ => none

def perform (v : Venue) (c : Config n) (ctx : Context n) (s : State n) (id : Nat) :
    Call n → Option (Result n)
  | .openEscrow taker asset amount expiry code =>
    if v = .escrow ∧ amount $nonzero 0 ∧ (expiry = 0 ∨ expiry $expiry ctx.slot) ∧ code $condition 0 then
      fund c ctx s id ⟨ctx.actor, asset, amount, expiry.toNat, .escrow taker code.toNat⟩
    else none
  | .openIntent input output amount minimum bps deadline nonce =>
    if v = .router ∧ input $pair output ∧ amount $nonzero 0 ∧ minimum $minimum 0 ∧ bps $low 0 ∧ bps $high 10000 ∧
        deadline $opening ctx.slot ∧ nonce $nonce 0 ∧ precise c input amount then
      fund c ctx s id ⟨ctx.actor, input, amount, deadline.toNat, .intent output minimum bps.toNat nonce.toNat⟩
    else none
  | call => (s.book id).bind fun r =>
    if venue r.terms.kind = v ∧ status r.result $status 1 then resolve c ctx s id r call else none

def execute (v : Venue) (c : Config n) (ctx : Context n) (s : State n) (id : Nat) (call : Call n) :=
  if ctx.assetOps ∧ (v = .escrow ∨ c.custody $custody c.fees) then perform v c ctx s id call else none

def applyCall (v : Venue) (c : Config n) (ctx : Context n) (s : State n) (id : Nat) (call : Call n) :=
  ((execute v c ctx s id call).map Result.state).getD s

end Projection""")


if __name__ == "__main__":
    check(ESCROW.read_text(), ROUTER.read_text(), MODEL.read_text())
    print("Escrow and intent guards, trigger payloads, ledger routes and receipts match the Lean projection")
