"""Bind the remaining options oracle and pricing helpers to OptionsExercise.

Reuse the custody checker for the full exercise routes, initialization,
round resets, ticket writes and transfers. Verify the additional code and
its storage here. SLOT_ operators parameterize the reviewed translation.
A selected open ticket and its corresponding series are assumed, together
with faithful role and time inputs, exact arithmetic, definition lookup
and the host's atomic ledger checks. Attestation contents are external.
"""
from __future__ import annotations

import re
from string import Template

import check_options_custody as custody
from check_asset_access import declarations
from verify_contract_proofs import permission_tokens as tokens

CONTRACT = custody.CONTRACT
MODEL = custody.MODEL.with_name("OptionsExercise.lean")
SETTLEMENT = MODEL.with_name("OptionsSettlement.lean")

FIELDS = {
    "AccountId": "OracleAuthority Guardian",
    "int": "OracleStaleSlots",
    "StateMap<int, decimal>": "SeriesFinalMark SeriesFinalQuoteMark",
    "StateMap<int, int>": (
        "SeriesExpirySlot SeriesKind SeriesStatus SeriesStrikeBps SeriesCollateralMultiplierBps "
        "SeriesOracleSlot SeriesAttestationHash SeriesLastSettlementSlot SeriesSettlementReady "
        "SeriesFinalBaseReturnBps SeriesFinalQuoteReturnBps SeriesFinalMarkBps PositionKind "
        "PositionLastOracleSlot PositionLastAttestationHash PositionLastOracleMarkBps PositionShoutFloorBps"
    ),
}


def project(source: str) -> str:
    custody.check(source, custody.MODEL.read_text(), custody.CUSTODY.read_text())
    mutators = {"apply_oracle_series_settlement", "apply_oracle_shout_mark", "publish_shout_mark",
                "settle_shout_series", "settle_outperformance_series", "configure_oracle_authority",
                "configure_oracle_stale_slots", "native_lifecycle_tick"}
    covered = {"hajimari", "sync_series", "buy_position", "release_idle_series"}
    return PROJECTION.substitute(review(source, FIELDS, ORACLE, covered, mutators))


def review(source, storage, fragments, reviewed, mutators):
    """Check the additional storage, helper bodies and all writes to those fields."""
    words = tokens(source)
    table = declarations(words)
    fields = set()
    for domain, names in storage.items():
        for suffix in names.split():
            field = "OptFactory" + suffix
            expected = tokens(f"state {domain} {field};")
            if sum(words[i:i+len(expected)] == expected for i, w in enumerate(words) if w == "state") != 1:
                raise ValueError(f"unrecognized options storage for {field}")
            fields.add(field)
    covered = set(reviewed)
    operators = {"==": "=", "!=": "≠", ">=": "≥", "<=": "≤", ">": ">", "<": "<", "-": "-", "+": "+"}
    values = {}
    for fragment in fragments.split("\n\n"):
        expected = tokens(fragment.replace("F.", "OptFactory").replace("E::", "OptionsFactoryError::")
                          .replace("caller()", "context::authority()").replace("height()", "context::block_height()"))
        index = expected.index("fn") + 1
        name = expected[index]
        kind = "private" if index == 1 else "kotoage"
        if name not in table or table[name][0] != kind or name in covered:
            raise ValueError(f"missing or changed options function {name}")
        covered.add(name)
        start = next(i for i, w in enumerate(words) if w == name and words[i-1] == "fn") - index
        for slot, token in zip(expected, words[start:start+len(expected)], strict=True):
            if slot.startswith("SLOT_"):
                op = operators.get(token)
                if op is None or values.setdefault(slot[5:], op) != op:
                    raise ValueError(f"unreviewed {slot} in {name}")
            elif token != slot:
                raise ValueError(f"{name} expected {slot}, got {token}")

    for name, (_, _, body) in table.items():
        if name in covered:
            continue
        for i, word in enumerate(body):
            if word in mutators or word in fields and (body[i+1:i+2] in (["="], ["["]) or
                    body[i+1:i+2] == ["."] and body[i+2] not in ("contains", "get")):
                raise ValueError(f"unreviewed options update {word} in {name}")
    return values


def check_projection(model: str, expected: str, name: str):
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if any(x in lean for x in ('"', '/-', '-/')) or lean.count("namespace Projection") != 1:
        raise ValueError("review literals, comments or projection namespace")
    if "\n" + expected + "\n" not in lean:
        raise ValueError(f"review the {name} projection")


def check(source: str, model: str, settlement: str | None = None):
    check_projection(model, project(source), "OptionsExercise")
    # check_exact_pips pins both checked helpers. Bind each one to the same
    # ticket, selected observation, exercise route and custody call here.
    check_projection(SETTLEMENT.read_text() if settlement is None else settlement,
                     SETTLEMENT_PROJECTION, "OptionsSettlement")


SETTLEMENT_PROJECTION = """namespace Projection

def desired (t : Terms) (pos : Ticket n m) (floor : Nat) : Data → Option Nat
  | .final (.outperformance _ _ base quote) => checked t pos.notional pos.locked base quote
  | .mark level | .final (.shout level) =>
    ShoutPayout.Projection.checked t pos.notional pos.locked floor level

def settle (c : Config n) (auth : Ledger.Admit n) (f : Factory n m p) (key : Fin p)
    (t : Terms) (ctx : Context n) (s : Row) (route : Route) :=
  (f.book.positions key).bind fun pos =>
    (select t ctx s pos route).bind fun packet =>
      (desired t pos s.floor packet.data).bind fun amount =>
        execute c auth f ctx.actor (.close key amount)

end Projection"""


ORACLE = """fn zero_decimal() -> decimal { let decimal zero = 0; return zero; }

fn max_int(int left, int right) -> int {
    if left >= right {
        return left;
    }
    return right;
}

fn assert_oracle_authority() { require(F.OracleAuthority SLOT_oracle caller(), E::OracleAuthorityMismatch,); }

fn assert_series_exists(int series_id) { require(F.SeriesKind.contains(series_id), E::SeriesMissing); }

fn asset_scale(AssetDefinitionId _ asset) -> int {
    let definition = ledger::query::asset_definition(asset).expect(E::AssetDefinitionMissing);
    return definition.numeric_scale.unwrap_or(28);
}

fn bps_amount(quantity amount, int bps) -> quantity {
    let decimal scale = 10_000; let rate = decimal::from_int(value: bps) / scale;
    return amount.mul_div_round(multiplier: rate, divisor: 1, scale: asset_scale(F.SettlementAsset), mode:
        Rounding::floor);
}

fn assert_oracle_fresh(int oracle_slot) {
    let current_slot = height();
    require(oracle_slot SLOT_fresh 0 && current_slot SLOT_clock oracle_slot, E::InvalidOracleSlot,);
    require(current_slot SLOT_age oracle_slot SLOT_stale F.OracleStaleSlots, E::OracleStale,);
}

fn outperformance_payout(int position_id) -> quantity {
    let series_id = F.PositionSeriesId.get(position_id).unwrap_or(0);
    let outperformance_bps = max_int(left: F.SeriesFinalBaseReturnBps.get(series_id).unwrap_or(0) SLOT_spread
        F.SeriesFinalQuoteReturnBps.get(series_id).unwrap_or(0), right: 0,);
    let scale = asset_scale(F.SettlementAsset);
    if outperformance_bps >= 10_000 {
        return F.PositionCollateralLocked.get(position_id).unwrap_or(zero_quantity());
    }
    let notional = F.PositionNotional.get(position_id).unwrap_or(zero_quantity());
    let multiplier_bps = F.SeriesCollateralMultiplierBps.get(series_id).unwrap_or(0);
    let quantity threshold = 100_000_000;
    if notional < threshold {
        let weighted = notional * decimal::from_int(value: outperformance_bps);
        return weighted.mul_div_round(multiplier: decimal::from_int(value: multiplier_bps),
            divisor: 100_000_000, scale: scale, mode: Rounding::floor,);
    }
    return notional.mul_div_round(multiplier: decimal::from_int(value: multiplier_bps * outperformance_bps),
        divisor: 100_000_000, scale: scale, mode: Rounding::floor,);
}

fn shout_payout(int position_id, int mark_price_bps) -> quantity {
    let series_id = F.PositionSeriesId.get(position_id).unwrap_or(0);
    let floor_bps = max_int(left: F.PositionShoutFloorBps.get(position_id).unwrap_or(0), right: mark_price_bps,);
    let intrinsic_bps = floor_bps SLOT_intrinsic F.SeriesStrikeBps.get(series_id).unwrap_or(0);
    if intrinsic_bps <= 0 {
        return zero_quantity();
    }
    if intrinsic_bps >= F.SeriesCollateralMultiplierBps.get(series_id).unwrap_or(0) {
        return F.PositionCollateralLocked.get(position_id).unwrap_or(zero_quantity());
    }
    return bps_amount(amount: F.PositionNotional.get(position_id).unwrap_or(zero_quantity()), bps: intrinsic_bps,);
}

fn apply_oracle_series_settlement(int series_id, int expected_kind, decimal final_mark, decimal final_quote_mark, int
    base_return_bps, int quote_return_bps, int final_mark_bps, int oracle_slot, int attestation_hash,) {
    assert_oracle_authority(); assert_series_exists(series_id: series_id); let current_slot = height();
    require(current_slot SLOT_mature F.SeriesExpirySlot.get(series_id).unwrap_or(0), E::SeriesNotExpired,);
    require(F.SeriesStatus.get(series_id).unwrap_or(0) == 1 || F.SeriesStatus.get(series_id).unwrap_or(0) == 2,
        E::SeriesInactive,);
    require(final_mark SLOT_mark zero_decimal() && final_quote_mark SLOT_quoteMark zero_decimal() && final_mark_bps
        SLOT_positive 0, E::InvalidMark,);
    require(base_return_bps SLOT_baseLow -1_000_000 && base_return_bps SLOT_baseHigh 1_000_000 && quote_return_bps
        SLOT_quoteLow -1_000_000 && quote_return_bps SLOT_quoteHigh 1_000_000, E::InvalidMark,);
    require(attestation_hash SLOT_attested 0, E::MissingAttestation); assert_oracle_fresh(oracle_slot: oracle_slot);
    require(oracle_slot SLOT_new F.SeriesOracleSlot.get(series_id).unwrap_or(-1), E::OracleSlotReplay,);
    require(F.SeriesKind.get(series_id).unwrap_or(0) == expected_kind, E::PositionKindMismatch,);
    F.SeriesStatus[series_id] = 3; F.SeriesLastSettlementSlot[series_id] = current_slot;
    F.SeriesOracleSlot[series_id] = oracle_slot; F.SeriesAttestationHash[series_id] = attestation_hash;
    F.SeriesFinalMark[series_id] = final_mark; F.SeriesFinalQuoteMark[series_id] = final_quote_mark;
    F.SeriesFinalBaseReturnBps[series_id] = base_return_bps;
    F.SeriesFinalQuoteReturnBps[series_id] = quote_return_bps; F.SeriesFinalMarkBps[series_id] = final_mark_bps;
    F.SeriesSettlementReady[series_id] = 1;
}

fn apply_oracle_shout_mark(int position_id, int mark_price_bps, int oracle_slot, int attestation_hash,) {
    assert_oracle_authority(); assert_position_exists(position_id: position_id);
    require(F.PositionKind.get(position_id).unwrap_or(0) == 1, E::PositionKindMismatch,);
    require(F.PositionStatus.get(position_id).unwrap_or(0) == 1, E::PositionInactive,);
    require(height() SLOT_early F.SeriesExpirySlot .get(F.PositionSeriesId.get(position_id).unwrap_or(0))
        .unwrap_or(0), E::SeriesExpired,); require(mark_price_bps SLOT_positive 0, E::InvalidMark);
    require(attestation_hash SLOT_attested 0, E::MissingAttestation); assert_oracle_fresh(oracle_slot: oracle_slot);
    require(oracle_slot SLOT_later F.PositionLastOracleSlot.get(position_id).unwrap_or(-1), E::OracleSlotReplay,);
    F.PositionShoutFloorBps[position_id] = max_int(left: F.PositionShoutFloorBps.get(position_id).unwrap_or(0),
        right: mark_price_bps,); F.PositionLastOracleMarkBps[position_id] = mark_price_bps;
    F.PositionLastOracleSlot[position_id] = oracle_slot;
    F.PositionLastAttestationHash[position_id] = attestation_hash;
}

kotoage fn configure_oracle_authority(AccountId oracle_authority) authorize(Admin) {
    assert_owner();
    require(oracle_authority != F.Owner && oracle_authority != F.Guardian && oracle_authority != F.Account,
        E::InvalidAuthoritySeparation,); F.OracleAuthority = oracle_authority;
}

kotoage fn configure_oracle_stale_slots(int stale_slots) authorize(Admin) {
    assert_owner(); require(stale_slots >= 0, E::InvalidOracleStaleSlots); F.OracleStaleSlots = stale_slots;
}

kotoage fn settle_outperformance_series(int series_id, decimal final_mark, decimal final_quote_mark, int
    base_return_bps, int quote_return_bps, int oracle_slot, int attestation_hash,) authorize(Entry) {
    apply_oracle_series_settlement(series_id: series_id, expected_kind: 2, final_mark: final_mark, final_quote_mark:
        final_quote_mark, base_return_bps: base_return_bps, quote_return_bps: quote_return_bps, final_mark_bps: 0,
        oracle_slot: oracle_slot, attestation_hash: attestation_hash,);
}

kotoage fn settle_shout_series(int series_id, int final_mark_bps, int oracle_slot, int attestation_hash,)
    authorize(Entry) {
    apply_oracle_series_settlement(series_id: series_id, expected_kind: 1, final_mark: zero_decimal(),
        final_quote_mark: zero_decimal(), base_return_bps: 0, quote_return_bps: 0, final_mark_bps: final_mark_bps,
        oracle_slot: oracle_slot, attestation_hash: attestation_hash,);
}

kotoage fn publish_shout_mark(int position_id, int mark_price_bps, int oracle_slot, int attestation_hash,)
    authorize(Entry) {
    apply_oracle_shout_mark(position_id: position_id, mark_price_bps: mark_price_bps, oracle_slot: oracle_slot,
        attestation_hash: attestation_hash,);
}

kotoage fn native_lifecycle_tick() authorize(AssetOps) {
    if F.Initialized == 0 || F.LifecycleEnabled == 0 {
        return;
    }
    let current_slot = height(); if F.LifecycleNextSlot > 0 && current_slot < F.LifecycleNextSlot {
        return;
    }
    var processed = 0; var cursor = F.LifecycleCursor; for _step in range(64) {
        if processed < F.LifecycleMaxItems && processed < F.SeriesCount {
            if cursor < 1 || cursor > F.SeriesCount {
                cursor = 1;
            }
            let series_id = F.LiveSeriesAt .get(cursor) .expect(E::IndexCorrupt);
            if F.SeriesStatus.get(series_id).unwrap_or(0) == 1 && current_slot SLOT_mature
                F.SeriesExpirySlot.get(series_id).unwrap_or(0) {
                F.SeriesStatus[series_id] = 2;
            }
            processed = processed + 1; cursor = cursor + 1;
        }
    }
    if cursor > F.SeriesCount {
        cursor = 1;
    }
    F.LifecycleCursor = cursor; F.LifecycleLastSlot = current_slot; F.LifecycleLastProcessed = processed;
    F.LifecycleNextSlot = current_slot + F.LifecycleCadenceSlots;
}"""

PROJECTION = Template("""inductive Kind
  | shout | outperformance
  deriving DecidableEq

structure Terms where
  kind : Kind
  expiry : Nat
  strike : Nat
  multiplier : Nat
  tick : Nat

structure Context (n : Nat) where
  actor : Fin n
  oracle : Fin n
  entry : Bool
  assetOps : Bool
  now : Nat
  stale : Nat

inductive Final where
  | shout (level : Int)
  | outperformance (mark quoteMark base quote : Int)

inductive Data where
  | mark (level : Int)
  | final (result : Final)

structure Packet where
  slot : Int
  hash : Int
  data : Data

structure Row where
  status : Nat
  seriesSlot : Int
  result : Option Packet
  last : Option Packet
  floor : Nat

def start (previous : Int) : Row := ⟨1, previous, none, none, 0⟩

def visit (t : Terms) (now : Nat) (s : Row) :=
  if s.status = 1 ∧ now $mature t.expiry then { s with status := 2 } else s

def fresh (ctx : Context n) (slot : Int) :=
  decide (slot $fresh 0 ∧ ctx.now $clock slot ∧ (ctx.now : Int) $age slot $stale ctx.stale)

def valid (t : Terms) : Final → Bool
  | .shout level => decide (t.kind = .shout ∧ level $positive 0)
  | .outperformance mark quoteMark base quote =>
    decide (t.kind = .outperformance ∧ mark $mark 0 ∧ quoteMark $quoteMark 0 ∧
      base $baseLow -1000000 ∧ base $baseHigh 1000000 ∧ quote $quoteLow -1000000 ∧ quote $quoteHigh 1000000)

def lastSlot (s : Row) := (s.last.map Packet.slot).getD (-1)

def publish (t : Terms) (ctx : Context n) (s : Row) (packet : Packet) : Option Row :=
  if ctx.entry ∧ ctx.oracle $oracle ctx.actor ∧ packet.hash $attested 0 ∧ fresh ctx packet.slot then
    match packet.data with
    | .mark level =>
      if t.kind = .shout ∧ ctx.now $early t.expiry ∧ level $positive 0 ∧ packet.slot $later lastSlot s then
        some { s with floor := max s.floor level.toNat, last := some packet }
      else none
    | .final result =>
      if ctx.now $mature t.expiry ∧ (s.status = 1 ∨ s.status = 2) ∧
          valid t result ∧ packet.slot $new s.seriesSlot then
        some { s with status := 3, seriesSlot := packet.slot, result := some packet }
      else none
  else none

def post (t : Terms) (ctx : Context n) (s : Row) (pos : Option (Ticket n m)) (packet : Packet) :=
  match packet.data with
  | .mark _ => pos.bind fun ticket =>
      if ticket.closed = false then publish t ctx s packet else none
  | .final _ => publish t ctx s packet

inductive Route
  | shout | outperformance | expired
  deriving DecidableEq

def select (t : Terms) (ctx : Context n) (s : Row) (pos : Ticket n m) (route : Route) :=
  if ctx.assetOps ∧ pos.closed = false then
    match route with
    | .shout =>
      s.last.bind fun packet =>
        if pos.buyer = ctx.actor ∧ t.kind = .shout ∧ ctx.now $early t.expiry ∧
            packet.hash $attested 0 ∧ fresh ctx packet.slot then some packet
        else none
    | .outperformance =>
      if pos.buyer = ctx.actor ∧ t.kind = .outperformance then s.result else none
    | .expired => s.result
  else none

def fraction (t : Terms) (notional floor : Nat) : Data → Nat × Nat
  | .mark level | .final (.shout level) =>
    (notional * (max floor level.toNat $intrinsic t.strike), 10000)
  | .final (.outperformance _ _ base quote) =>
    (notional * (base $spread quote).toNat * t.multiplier, 10000 * 10000)

def price (t : Terms) (notional floor : Nat) (data : Data) :=
  let f := fraction t notional floor data
  Pricing.down f.1 f.2 t.tick

def exercise (c : Config n) (auth : Ledger.Admit n) (f : Factory n m p) (key : Fin p)
    (t : Terms) (ctx : Context n) (s : Row) (route : Route) :=
  (f.book.positions key).bind fun pos =>
    (select t ctx s pos route).bind fun packet =>
      execute c auth f ctx.actor (.close key (price t pos.notional s.floor packet.data))

def applyExercise (c : Config n) (auth : Ledger.Admit n) (f : Factory n m p) (key : Fin p)
    (t : Terms) (ctx : Context n) (s : Row) (route : Route) :=
  (exercise c auth f key t ctx s route).getD f

end Projection""")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Options eligibility, oracle updates and exercise prices match the Lean projection")
