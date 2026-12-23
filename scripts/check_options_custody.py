"""Bind options cash, writer seats, position keys and reserve deltas.

All entrypoints reaching principal writes and the reviewed custody helpers
are matched in full. The returned prices and the conditions for exercising
are inputs to this accounting projection.
"""
from __future__ import annotations

import re
from string import Template
from contract_projection import reviewed_tokens
from check_asset_access import declarations
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = ROOT / "contracts/options/factory.ko"
MODEL = ROOT / "formal/SoraSwap/OptionsCustody.lean"
CUSTODY = ROOT / "formal/SoraSwap/StaleBalance.lean"

SCALARS = {
    "AccountId": "Owner Account",
    "AssetDefinitionId": "SettlementAsset",
    "int": "NextPositionId LastPaidSlot",
    "quantity": "WriterFreeCollateral ReservedCollateral PremiumAccrued SettledPayouts",
}
MAPS = {
    "quantity": "SeriesFreeCollateral SeriesOpenNotional PositionNotional PositionPremiumPaid "
                "PositionCollateralLocked PositionRecordedPayout",
    "AccountId": "SeriesWriter PositionOwner",
    "int": "PositionSeriesId PositionStatus",
}


def operators(source: str) -> dict[str, str]:
    words = reviewed_tokens(source)
    table = declarations(words)
    if words[:3] != ["seiyaku", "OptionsFactory", "{"]:
        raise ValueError("unknown options factory")
    financial = set()
    for mapping in (SCALARS, MAPS):
        for domain, fields in mapping.items():
            kind = domain if mapping is SCALARS else f"StateMap<int, {domain}>"
            for field in fields.split():
                name = "OptFactory" + field
                expected = tokens(f"state {kind} {name};")
                if sum(words[i:i+len(expected)] == expected for i, w in enumerate(words) if w == "state") != 1:
                    raise ValueError(f"unrecognized storage for {name}")
                financial.add(name)
    covered, values = set(), {}
    op = {"+": "+", "-": "-", "!=": "≠", ">=": "≥", "==": "="}
    for fragment in OPERATIONS.split("\n\n"):
        expected = tokens(fragment.replace("F.", "OptFactory").replace("E::", "OptionsFactoryError::")
                          .replace("zeroQ()", "zero_quantity()").replace("caller()", "context::authority()"))
        offset = 0 if expected[0] == "hajimari" else expected.index("fn") + 1
        name = expected[offset]
        kind = "private" if expected[0] == "fn" else expected[0]
        if name not in table or table[name][0] != kind or name in covered:
            raise ValueError(f"missing or altered options function {name}")
        covered.add(name)
        start = next(i for i, w in enumerate(words)
                     if w == name and (not offset or words[i-1] == "fn")) - offset
        for slot, actual in zip(expected, words[start:start+len(expected)], strict=True):
            if slot.startswith("OP_"):
                if actual not in op or values.setdefault(slot[3:], op[actual]) != op[actual]:
                    raise ValueError(f"inconsistent operation in {name}")
            elif actual != slot:
                raise ValueError(f"{name} expected {slot}, got {actual}")

    # Auxiliary callbacks and views cannot introduce extra cash legs,
    # call mutating helpers, or change a projected map or scalar.
    mutations = covered - {"zero_quantity", "min_quantity", "factory_balance", "series_free_collateral",
                           "assert_position_exists", "assert_position_owner", "assert_owner",
                           "assert_custody_backed"}
    for name, (_, _, body) in table.items():
        if name in covered:
            continue
        for index, token in enumerate(body):
            if token in mutations or body[index:index+3] == ["ledger", "::", "asset"]:
                raise ValueError(f"unreviewed asset operation in {name}")
            if token not in financial:
                continue
            if (body[index+1:index+2] in (["="], ["["]) or
                    (body[index+1:index+2] == ["."] and body[index+2] not in ("get", "contains"))):
                raise ValueError(f"unreviewed write to {token} in {name}")
    if values.pop("apart") != "≠":
        raise ValueError("unreviewed self-transfer guard")
    return values


def project(source: str) -> str:
    return PROJECTION.substitute(operators(source))


def check(source: str, model: str, custody: str):
    values = operators(source)
    for text, count, template, name in ((model, 1, PROJECTION, "OptionsCustody"),
                                        (custody, 2, PAID, "StaleBalance.Options")):
        lean = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        if any(x in lean for x in ('"', '/-', '-/')) or lean.count("namespace Projection") != count:
            raise ValueError("review literals, comments or projection namespace")
        if "\n" + template.substitute(values) + "\n" not in lean:
            raise ValueError(f"review the {name} projection")


OPERATIONS = """fn zeroQ() -> quantity {
    let quantity zero = 0;
    return zero;
}

fn assert_owner() {
    require(F.Owner == caller(), E::OwnerMismatch);
}

fn assert_position_exists(int position_id) {
    require(F.PositionOwner.contains(position_id), E::PositionMissing,);
}

fn assert_position_owner(int position_id) {
    assert_position_exists(position_id: position_id);
    require(F.PositionOwner.get(position_id).unwrap_or(F.Owner) == caller(), E::PositionOwnerMismatch,);
}

fn move_settlement_asset(AccountId source, AccountId destination, quantity amount) {
    if amount > zeroQ() {
        require(source OP_apart destination, E::InvalidAuthoritySeparation);
        ledger::asset::transfer(source: source, destination: destination, asset_definition: F.SettlementAsset,
        amount: amount,);
    }
}

fn pay_from_custody(AccountId destination, quantity amount) {
    F.LastPaidSlot = context::block_height();
    move_settlement_asset(source: F.Account, destination: destination, amount: amount,);
}

fn factory_balance() -> quantity {
    return ledger::asset::balance(account: F.Account, asset_definition: F.SettlementAsset,);
}

fn assert_custody_backed() {
    require(factory_balance() >= F.ReservedCollateral + F.WriterFreeCollateral, E::InsufficientReserve,);
}

fn series_free_collateral(int series_id) -> quantity {
    return F.SeriesFreeCollateral.get(series_id).unwrap_or(zeroQ());
}

fn credit_writer(int series_id, quantity amount) {
    F.SeriesFreeCollateral[series_id] = series_free_collateral(series_id: series_id) OP_increase amount;
    F.WriterFreeCollateral = F.WriterFreeCollateral OP_increase amount;
}

fn debit_writer(int series_id, quantity amount) {
    let free = series_free_collateral(series_id: series_id);
    require(free >= amount, E::InsufficientCollateral);
    require(F.WriterFreeCollateral >= amount, E::ReserveInvariant);
    F.SeriesFreeCollateral[series_id] = free OP_decrease amount;
    F.WriterFreeCollateral = F.WriterFreeCollateral OP_decrease amount;
}

fn refund_writer(int series_id) {
    let free = series_free_collateral(series_id: series_id);
    if free > zeroQ() {
        debit_writer(series_id: series_id, amount: free);
        pay_from_custody(destination: F.SeriesWriter.get(series_id).expect(E::IndexCorrupt),
        amount: free,);
    }
    F.SeriesWriter.remove(series_id);
}

fn release_idle_series(int series_id) {
    if F.SeriesOpenNotional.get(series_id).unwrap_or(zeroQ()) > zeroQ() || series_free_collateral(series_id: series_id) > zeroQ()
    {
        return;
    }
    F.SeriesWriter.remove(series_id);
    if F.SeriesStatus.get(series_id).unwrap_or(0) != 0 && context::block_height() >= F.SeriesExpirySlot.get(series_id).unwrap_or(0)
    {
        F.SeriesStatus[series_id] = 0;
        remove_live_series(series_id: series_id);
    }
}

fn min_quantity(quantity left, quantity right) -> quantity {
    if left <= right {
        return left;
    }
    return right;
}

fn close_position(int position_id, quantity desired_payout) -> quantity {
    let collateral = F.PositionCollateralLocked.get(position_id).unwrap_or(zeroQ());
    require(F.ReservedCollateral >= collateral, E::ReserveInvariant);
    let payout = min_quantity(left: desired_payout, right: collateral);
    pay_from_custody(destination: F.PositionOwner.get(position_id).unwrap_or(F.Owner),
    amount: payout,);
    let series_id = F.PositionSeriesId.get(position_id).unwrap_or(0);
    F.ReservedCollateral = F.ReservedCollateral OP_release collateral;
    credit_writer(series_id: series_id, amount: collateral OP_residual payout);
    F.SettledPayouts = F.SettledPayouts OP_settled payout;
    F.PositionCollateralLocked[position_id] = zeroQ();
    F.PositionRecordedPayout[position_id] = payout;
    F.PositionSettlementReady[position_id] = 1;
    F.PositionStatus[position_id] = 2;
    let notional = F.PositionNotional.get(position_id).unwrap_or(zeroQ());
    let open_notional = F.SeriesOpenNotional.get(series_id).unwrap_or(zeroQ());
    require(open_notional >= notional, E::IndexCorrupt);
    F.SeriesOpenNotional[series_id] = open_notional OP_close notional;
    update_utilisation(series_id, utilisation_bps(series_id: series_id, next_open_notional: open_notional OP_close notional,));
    release_idle_series(series_id: series_id);
    return payout;
}

fn settle_at_series_result(int position_id) -> quantity {
    require(F.PositionStatus.get(position_id).unwrap_or(0) == 1, E::PositionInactive,);
    let series_id = F.PositionSeriesId.get(position_id).unwrap_or(0);
    require(F.SeriesSettlementReady.get(series_id).unwrap_or(0) == 1, E::SeriesNotExpired,);
    if F.PositionKind.get(position_id).unwrap_or(0) == 2 {
        return close_position(position_id: position_id, desired_payout: outperformance_payout(position_id: position_id),);
    }
    return close_position(position_id: position_id, desired_payout: shout_payout(position_id: position_id,
    mark_price_bps: F.SeriesFinalMarkBps.get(series_id).unwrap_or(0),),);
}

fn buy_position(int series_id, int expected_kind, quantity notional) -> int {
    assert_risk_on();
    assert_series_open(series_id: series_id);
    require(F.SeriesKind.get(series_id).unwrap_or(0) == expected_kind, E::PositionKindMismatch,);
    require(notional > zeroQ(), E::InvalidNotional);
    let next_open = F.SeriesOpenNotional.get(series_id).unwrap_or(zeroQ()) OP_buy notional;
    require(next_open <= F.SeriesMaxNotional.get(series_id).unwrap_or(zeroQ()), E::SeriesCapacity,);
    let next_utilisation = utilisation_bps(series_id: series_id, next_open_notional: next_open);
    let pause_threshold = F.SeriesPauseThresholdBps.get(series_id).unwrap_or(10_000);
    require(next_utilisation <= pause_threshold, E::SeriesPausedByGuard);
    require(F.NextPositionId > 0 && F.NextPositionId < 1_000_000_000, E::PositionLimit,);
    let position_id = F.NextPositionId;
    F.NextPositionId = position_id + 1;
    let premium = required_premium(series_id: series_id, notional: notional);
    let collateral = bps_amount(amount: notional, bps: F.SeriesCollateralMultiplierBps.get(series_id).unwrap_or(0),);
    require(premium > zeroQ(), E::InvalidPremium);
    require(collateral >= notional, E::InvalidCollateral);
    debit_writer(series_id: series_id, amount: collateral);
    F.ReservedCollateral = F.ReservedCollateral OP_reserve collateral;
    assert_custody_backed();
    move_settlement_asset(source: caller(), destination: F.Account, amount: premium,);
    credit_writer(series_id: series_id, amount: premium);
    F.PremiumAccrued = F.PremiumAccrued OP_premium premium;
    F.SeriesOpenNotional[series_id] = next_open;
    update_utilisation(series_id, next_utilisation);
    F.PositionOwner[position_id] = caller();
    F.PositionSeriesId[position_id] = series_id;
    F.PositionKind[position_id] = expected_kind;
    F.PositionNotional[position_id] = notional;
    F.PositionPremiumPaid[position_id] = premium;
    F.PositionCollateralLocked[position_id] = collateral;
    F.PositionStatus[position_id] = 1;
    F.PositionRecordedPayout[position_id] = zeroQ();
    F.PositionSettlementReady[position_id] = 0;
    F.PositionShoutFloorBps[position_id] = 0;
    F.PositionLastOracleMarkBps[position_id] = 0;
    F.PositionLastOracleSlot[position_id] = -1;
    F.PositionLastAttestationHash[position_id] = 0;
    return position_id;
}

hajimari(AssetDefinitionId settlement_asset, AccountId factory_account, AccountId guardian, AccountId oracle_authority,
int stale_slots,) {
    require(factory_account != caller(), E::InvalidAuthoritySeparation,);
    require(guardian != caller() && guardian != factory_account, E::InvalidAuthoritySeparation,);
    require(oracle_authority != caller() && oracle_authority != guardian && oracle_authority != factory_account,
    E::InvalidAuthoritySeparation,);
    require(stale_slots >= 0, E::InvalidOracleStaleSlots);
    F.Initialized = 1;
    F.Owner = caller();
    F.Guardian = guardian;
    F.Account = factory_account;
    F.SettlementAsset = settlement_asset;
    F.WithdrawalOnly = 1;
    F.OracleAuthority = oracle_authority;
    F.OracleStaleSlots = stale_slots;
    F.ReservedCollateral = zeroQ();
    F.WriterFreeCollateral = zeroQ();
    F.LastPaidSlot = -1;
    F.PremiumAccrued = zeroQ();
    F.SettledPayouts = zeroQ();
    F.AutomationExecutor = caller();
    F.AutomationJobId = 0;
    F.AutomationCadence = 0;
    F.AutomationBacklogCap = 0;
    F.AutomationBacklog = 0;
    F.AutomationSafeMode = 0;
    F.LifecycleCadenceSlots = 1;
    F.LifecycleMaxItems = 1;
    F.LifecycleEnabled = 0;
    F.LifecycleNextSlot = 0;
    F.LifecycleCursor = 1;
    F.LifecycleLastSlot = 0;
    F.LifecycleLastProcessed = 0;
    F.SeriesCount = 0;
    F.NextPositionId = 1;
}

kotoage fn withdraw_surplus(AccountId recipient, quantity amount) authorize(AssetOps)
{
    assert_owner();
    require(amount > zeroQ(), E::InvalidCollateral);
    require(F.LastPaidSlot OP_unpaid context::block_height() && factory_balance()
    OP_cash F.ReservedCollateral + F.WriterFreeCollateral OP_increase amount, E::InsufficientReserve,);
    pay_from_custody(destination: recipient, amount: amount);
}

kotoage fn sync_series(int series_id, int option_kind, quantity max_notional, int premium_bps,
int collateral_multiplier_bps, int expiry_slot, int strike_bps,) authorize(Admin) {
    assert_owner();
    require(option_kind == 1 || option_kind == 2, E::InvalidKind);
    require(max_notional > zeroQ(), E::InvalidNotional);
    require(premium_bps > 0 && premium_bps <= 10_000, E::InvalidPremium);
    require(collateral_multiplier_bps >= 10_000, E::InvalidCollateral);
    require(expiry_slot > context::block_height(), E::InvalidExpiry);
    require(strike_bps > 0, E::InvalidStrike);
    if !F.SeriesKind.contains(series_id) {
        F.SeriesOpenNotional[series_id] = zeroQ();
        F.SeriesBumpActivateBps[series_id] = 8_000;
        F.SeriesBumpDeactivateBps[series_id] = 6_000;
        F.SeriesPauseThresholdBps[series_id] = 9_500;
        F.SeriesBumpPercentBps[series_id] = 1_500;
        F.SeriesOracleSlot[series_id] = -1;
    } else {
        require(F.SeriesOpenNotional.get(series_id).unwrap_or(zeroQ()) == zeroQ(), E::SeriesCapacity,);
        refund_writer(series_id: series_id);
    }
    if F.SeriesStatus.get(series_id).unwrap_or(0) == 0 {
        add_live_series(series_id: series_id);
    }
    update_utilisation(series_id, 0);
    F.SeriesLastSettlementSlot[series_id] = 0;
    F.SeriesAttestationHash[series_id] = 0;
    F.SeriesFinalMark[series_id] = zero_decimal();
    F.SeriesFinalQuoteMark[series_id] = zero_decimal();
    F.SeriesFinalBaseReturnBps[series_id] = 0;
    F.SeriesFinalQuoteReturnBps[series_id] = 0;
    F.SeriesFinalMarkBps[series_id] = 0;
    F.SeriesSettlementReady[series_id] = 0;
    F.SeriesKind[series_id] = option_kind;
    F.SeriesStatus[series_id] = 1;
    F.SeriesMaxNotional[series_id] = max_notional;
    F.SeriesPremiumBps[series_id] = premium_bps;
    F.SeriesCollateralMultiplierBps[series_id] = collateral_multiplier_bps;
    F.SeriesExpirySlot[series_id] = expiry_slot;
    F.SeriesStrikeBps[series_id] = strike_bps;
}

kotoage fn fund_series_collateral(int series_id, quantity amount) authorize(AssetOps) {
    assert_risk_on();
    assert_series_open(series_id: series_id);
    require(amount > zeroQ(), E::InvalidCollateral);
    let writer = F.SeriesWriter.get(series_id).unwrap_or(caller());
    require(writer == caller(), E::WriterMismatch);
    F.SeriesWriter[series_id] = writer;
    move_settlement_asset(source: writer, destination: F.Account, amount: amount);
    credit_writer(series_id: series_id, amount: amount);
}

kotoage fn withdraw_series_collateral(int series_id, quantity amount) authorize(AssetOps)
{
    require(amount > zeroQ(), E::InvalidCollateral);
    require(F.SeriesWriter.get(series_id).unwrap_or(F.Account) == caller(), E::WriterMismatch,);
    debit_writer(series_id: series_id, amount: amount);
    pay_from_custody(destination: caller(), amount: amount,);
    release_idle_series(series_id: series_id);
}

kotoage fn close_series(int series_id) authorize(AssetOps) {
    assert_series_exists(series_id: series_id);
    require(F.SeriesStatus.get(series_id).unwrap_or(0) != 0, E::SeriesInactive,);
    require(context::block_height() >= F.SeriesExpirySlot.get(series_id).unwrap_or(0), E::SeriesNotExpired,);
    require(F.SeriesOpenNotional.get(series_id).unwrap_or(zeroQ()) == zeroQ(), E::SeriesCapacity,);
    refund_writer(series_id: series_id);
    release_idle_series(series_id: series_id);
}

kotoage fn buy_shout(int series_id, quantity notional) authorize(AssetOps) -> int {
    return buy_position(series_id: series_id, expected_kind: 1, notional: notional);
}

kotoage fn buy_outperformance(int series_id, quantity notional) authorize(AssetOps) -> int {
    return buy_position(series_id: series_id, expected_kind: 2, notional: notional);
}

kotoage fn exercise_shout_position(int position_id) authorize(AssetOps) -> quantity {
    assert_position_owner(position_id: position_id);
    require(F.PositionKind.get(position_id).unwrap_or(0) == 1, E::PositionKindMismatch,);
    require(F.PositionStatus.get(position_id).unwrap_or(0) == 1, E::PositionInactive,);
    require(context::block_height()
    < F.SeriesExpirySlot.get(F.PositionSeriesId.get(position_id).unwrap_or(0)).unwrap_or(0), E::SeriesExpired,);
    require(F.PositionLastAttestationHash.get(position_id).unwrap_or(0) > 0, E::MissingAttestation,);
    let mark_price_bps = F.PositionLastOracleMarkBps.get(position_id).unwrap_or(0);
    assert_oracle_fresh(oracle_slot: F.PositionLastOracleSlot.get(position_id).unwrap_or(-1),);
    let desired_payout = shout_payout(position_id: position_id, mark_price_bps: mark_price_bps);
    return close_position(position_id: position_id, desired_payout: desired_payout);
}

kotoage fn exercise_outperformance_position(int position_id) authorize(AssetOps) -> quantity {
    assert_position_owner(position_id: position_id);
    require(F.PositionKind.get(position_id).unwrap_or(0) == 2, E::PositionKindMismatch,);
    return settle_at_series_result(position_id: position_id);
}

kotoage fn settle_expired_position(int position_id) authorize(AssetOps) -> quantity {
    assert_position_exists(position_id: position_id);
    return settle_at_series_result(position_id: position_id);
}"""


PROJECTION = Template("""namespace Projection

structure Config (n : Nat) where
  factory : Fin n
  owner : Fin n
  asset : Asset

structure Seat (n : Nat) where
  writer : Option (Fin n)
  free : Nat
  notional : Nat
  deriving DecidableEq

structure Ticket (n m : Nat) where
  buyer : Fin n
  series : Fin m
  notional : Nat
  locked : Nat
  premium : Nat
  paid : Nat
  closed : Bool
  deriving DecidableEq

structure Book (n m p : Nat) where
  seats : Fin m → Seat n
  positions : Fin p → Option (Ticket n m)
  reserved : Nat
  free : Nat
  premiums : Nat
  settled : Nat

structure Factory (n m p : Nat) where
  ledger : Ledger.State n
  book : Book n m p

def empty (l : Ledger.State n) (m p : Nat) : Factory n m p :=
  ⟨l, ⟨fun _ => ⟨none, 0, 0⟩, fun _ => none, 0, 0, 0, 0⟩⟩

inductive Call {n : Nat} (m p : Nat) where
  | fund (series : Fin m) (amount : Nat)
  | withdraw (series : Fin m) (amount : Nat)
  | refund (series : Fin m) (sync : Bool)
  | buy (series : Fin m) (key : Fin p) (notional premium lock : Nat)
  | close (key : Fin p) (desired : Nat)
  | surplus (recipient : Fin n) (amount : Nat)

structure Leg (n m p : Nat) where
  incoming : Bool
  account : Fin n
  amount : Nat
  next : Book n m p

def idle (x : Seat n) :=
  if x.notional > 0 ∨ x.free > 0 then x else { x with writer := none }

def put {α : Type} (f : Fin m → α) (i : Fin m) (value : α) :=
  fun j => if j = i then value else f j

def prepare (c : Config n) (s : Factory n m p) (who : Fin n) : Call (n := n) m p → Option (Leg n m p)
  | .fund i q =>
    let b := s.book
    let x := b.seats i
    if 0 < q ∧ x.writer.getD who = who then
      let y := { x with writer := some who, free := x.free $increase q }
      some ⟨true, who, q, { b with seats := put b.seats i y, free := b.free $increase q }⟩
    else none
  | .withdraw i q =>
    let b := s.book
    let x := b.seats i
    if 0 < q ∧ x.writer.getD c.factory = who ∧ q ≤ x.free ∧ q ≤ b.free then
      let y := idle { x with free := x.free $decrease q }
      some ⟨false, who, q, { b with seats := put b.seats i y, free := b.free $decrease q }⟩
    else none
  | .refund i sync =>
    let b := s.book
    let x := b.seats i
    if (sync → who = c.owner) ∧ x.notional = 0 ∧ x.free ≤ b.free ∧ (0 < x.free → x.writer.isSome) then
      let y := { x with writer := none, free := 0 }
      some ⟨false, x.writer.getD c.factory, x.free,
        { b with seats := put b.seats i y, free := b.free $decrease x.free }⟩
    else none
  | .buy i key q premium lock =>
    let b := s.book
    let x := b.seats i
    if b.positions key = none ∧ 0 < q ∧ 0 < premium ∧ q ≤ lock ∧ lock ≤ x.free ∧ lock ≤ b.free ∧
        b.reserved $reserve lock + (b.free - lock) ≤ s.ledger.balance c.asset c.factory then
      let pos : Ticket n m := ⟨who, i, q, lock, premium, 0, false⟩
      let y := { x with notional := x.notional $buy q, free := x.free $decrease lock $increase premium }
      some ⟨true, who, premium, { b with
        seats := put b.seats i y, positions := put b.positions key (some pos)
        reserved := b.reserved $reserve lock, free := b.free $decrease lock $increase premium, premiums := b.premiums $premium premium }⟩
    else none
  | .close key desired =>
    let b := s.book
    (b.positions key).bind fun pos =>
      let x := b.seats pos.series
      if pos.closed = false ∧ pos.locked ≤ b.reserved ∧ pos.notional ≤ x.notional then
        let payout := min desired pos.locked
        let released := pos.locked $residual payout
        let done := { pos with locked := 0, paid := payout, closed := true }
        let y := idle { x with free := x.free $increase released, notional := x.notional $close pos.notional }
        some ⟨false, pos.buyer, payout, { b with
          seats := put b.seats pos.series y, positions := put b.positions key (some done)
          reserved := b.reserved $release pos.locked, free := b.free $increase released, settled := b.settled $settled payout }⟩
      else none
  | .surplus dst q =>
    if who = c.owner ∧ 0 < q ∧ s.book.reserved + s.book.free + q ≤ s.ledger.balance c.asset c.factory
    then some ⟨false, dst, q, s.book⟩ else none

def pay (c : Config n) (auth : Admit n) (l : Ledger.State n) (leg : Leg n m p) :=
  if leg.amount = 0 then some l
  else if leg.account = c.factory then none
  else if leg.incoming then step auth l ⟨c.asset, .transfer leg.account c.factory leg.amount⟩
  else step auth l ⟨c.asset, .transfer c.factory leg.account leg.amount⟩

def execute (c : Config n) (auth : Admit n) (s : Factory n m p) (who : Fin n)
    (input : Call (n := n) m p) : Option (Factory n m p) :=
  (prepare c s who input).bind fun leg => (pay c auth s.ledger leg).map fun l => ⟨l, leg.next⟩

def applyCall (c : Config n) (auth : Admit n) (s : Factory n m p) (who : Fin n)
    (input : Call (n := n) m p) := (execute c auth s who input).getD s

end Projection""")


# What custody holds and owes, with every balance read fixed for the transaction.
PAID = Template("""namespace Projection

def step (seen : Nat) (slot : Int) (b : Book) : Call → Option Book
  | .gift q => some { b with held := b.held + q }
  | .fund q => some { b with held := b.held + q, owed := b.owed $increase q }
  | .pay q => if b.owed ≥ q then some ⟨b.held - q, b.owed $decrease q, slot⟩ else none
  | .withdraw q =>
    if b.paid $unpaid slot ∧ seen $cash b.owed + q then some ⟨b.held - q, b.owed, slot⟩ else none

end Projection""")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text(), CUSTODY.read_text())
    print("Options factory principal transfers, positions and liabilities match the Lean projection")
