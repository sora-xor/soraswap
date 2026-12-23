"""Bind RwaMarket mutators to Redemption and pin the six public query bodies.

Assume authenticated callers, faithful contract subject, configuration,
record and name lookups, representable arithmetic in 10^-28 units, and
atomic ledger admission including precision. Reported outstanding shares
and off-chain NAV are controller inputs independent of ledger token supply.
"""
from __future__ import annotations

import re
from string import Template

from check_asset_access import declarations
from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = ROOT / "contracts/rwa/market.ko"
MODEL = ROOT / "formal/SoraSwap/Redemption.lean"


def project(source: str) -> str:
    words = reviewed_tokens(source)
    table = declarations(words)
    if words[:3] != ["seiyaku", "RwaMarket", "{"]:
        raise ValueError("unexpected market contract")
    values = {}
    checked = set()
    ops = {"==": "=", "!=": "≠", ">=": "≥", "<=": "≤", ">": ">", "<": "<", "+": "+", "-": "-"}

    # Expand every repeated lookup with its map-specific key and failure mode.
    def read(match):
        key = "redemption_id" if match[2].startswith("Redemption") else "market_id"
        mode = "unwrap_or(default: 0)" if match[1] == "@" else "expect(E::IncompleteMarketConfiguration)"
        return f"{match[2]}.get(key: {key}).{mode}"

    def body(signature, code, role=None, returns=""):
        name = signature.partition("(")[0]
        if role == "anyone":
            kind = ("view", role)
        else:
            kind = ("kotoage", role[0].lower() + role[1:]) if role else ("private", "initializer")
        if table.get(name, ())[:2] != kind:
            raise ValueError(f"unexpected RWA authority for {name}")
        checked.add(name)
        header = "fn " + signature + (f" authorize({role})" if role else "") + returns
        pattern = tokens(re.sub(r"([@~])(\w+)", read, header + "{" + code + "}").replace("E::", "RwaError::"))
        start = next(i for i, w in enumerate(words) if w == "fn" and words[i+1] == name)
        for slot, word in zip(pattern, words[start:start+len(pattern)], strict=True):
            if slot.startswith("SLOT_"):
                value = ops.get(word)
                if value is None or values.setdefault(slot[5:], value) != value:
                    raise ValueError(f"unexpected {slot} in {name}")
            elif word != slot:
                raise ValueError(f"expected {slot} in {name}, found {word}")

    constants = tokens("const int DEFAULT_SETTLEMENT_WINDOW_SLOTS = 7200; const int MAX_SETTLEMENT_WINDOW_SLOTS = 1000000;")
    if sum(words[i:i+len(constants)] == constants for i, w in enumerate(words) if w == "const") != 1:
        raise ValueError("review RWA settlement windows")
    body("assert_market_exists(Name market_id)", "require(MarketController.contains(key: market_id), E::MarketMissing);")
    body("market_controller(Name market_id) -> AccountId", """
        assert_market_exists(market_id: market_id);
        return MarketController.get(key: market_id).unwrap_or(default: context::authority());""")
    body("assert_controller(Name market_id)", """
        require(market_controller(market_id: market_id) == context::authority(), E::ControllerMismatch,);""")
    body("assert_redemption_exists(Name redemption_id)", """
        require(RedemptionOwner.contains(key: redemption_id), E::RedemptionMissing);
        require(RedemptionMarket.contains(key: redemption_id), E::RedemptionMissing);""")
    body("redemption_market(Name redemption_id) -> Name", """
        assert_redemption_exists(redemption_id: redemption_id);
        return RedemptionMarket.get(key: redemption_id).unwrap_or(default: redemption_id);""")
    body("settlement_window(Name market_id) -> int", """
        return MarketSettlementWindowSlots.get(key: market_id).unwrap_or(default: DEFAULT_SETTLEMENT_WINDOW_SLOTS);""")
    body("reserved_shares(Name market_id) -> quantity", "return ~MarketReservedShares;")
    body("""issue_lot(Name market_id, AssetDefinitionId share_asset, AssetDefinitionId nav_asset,
        decimal initial_nav_per_share, quantity total_shares,)""", """
        require(!MarketController.contains(key: market_id), E::MarketAlreadyExists);
        require(initial_nav_per_share > 0, E::InvalidNav); require(total_shares > 0, E::InvalidShares);
        MarketController[market_id] = context::authority(); MarketShareAsset[market_id] = share_asset;
        MarketNavAsset[market_id] = nav_asset; MarketNavPerShare[market_id] = initial_nav_per_share;
        MarketTotalShares[market_id] = total_shares; MarketReservedShares[market_id] = 0;
        MarketStatus[market_id] = 1;""", "Admin")
    body("report_nav(Name market_id, decimal nav_per_share, quantity total_shares, int status,)", """
        assert_controller(market_id: market_id); require(nav_per_share SLOT_price 0, E::InvalidNav);
        require(status SLOT_low 1 && status SLOT_high 3, E::InvalidMarketStatus);
        require(total_shares SLOT_total reserved_shares(market_id: market_id), E::InsufficientOutstandingShares);
        MarketNavPerShare[market_id] = nav_per_share; MarketTotalShares[market_id] = total_shares;
        MarketStatus[market_id] = status;""", "Admin")
    body("set_settlement_window(Name market_id, int window_slots)", """
        assert_controller(market_id: market_id);
        require(window_slots SLOT_min 1 && window_slots SLOT_max MAX_SETTLEMENT_WINDOW_SLOTS, E::InvalidSettlementWindow,);
        MarketSettlementWindowSlots[market_id] = window_slots;""", "Admin")

    caller, custody = "context::authority()", "context::seiyaku_subject()"
    lookup = "let market_id = redemption_market(redemption_id: redemption_id);"
    active = "require(@RedemptionStatus == 1, E::RedemptionNotOpen,);"

    def transfer(src, dst, asset, amount):
        return f"ledger::asset::transfer(source: {src}, destination: {dst}, asset_definition: {asset}, amount: {amount},);"

    body("request_redemption(Name market_id, Name redemption_id, quantity shares, quantity min_payout,)", f"""
        assert_market_exists(market_id: market_id);
        require(@MarketStatus == 1, E::MarketNotActive,);
        require(!RedemptionOwner.contains(key: redemption_id), E::RedemptionAlreadyExists);
        require(shares SLOT_positive 0, E::InvalidShares);
        let reserved = reserved_shares(market_id: market_id); let outstanding = @MarketTotalShares;
        require(reserved SLOT_bound outstanding && shares SLOT_room outstanding - reserved, E::InsufficientOutstandingShares,);
        let share_asset = ~MarketShareAsset; let nav_asset = ~MarketNavAsset; let nav_per_share = ~MarketNavPerShare;
        let definition = ledger::query::asset_definition(nav_asset).expect(E::IncompleteMarketConfiguration,);
        let payout = shares.mul_div_round(multiplier: nav_per_share, divisor: 1,
            scale: definition.numeric_scale.unwrap_or(28), mode: Rounding::floor,);
        require(payout SLOT_payout 0, E::RedemptionBelowMinimumUnit);
        require(payout SLOT_least min_payout, E::PayoutBelowMinimum);
        {transfer(caller, custody, 'share_asset', 'shares')}
        MarketReservedShares[market_id] = reserved SLOT_reserve shares;
        RedemptionOwner[redemption_id] = {caller}; RedemptionMarket[redemption_id] = market_id;
        RedemptionShareAsset[redemption_id] = share_asset; RedemptionShares[redemption_id] = shares;
        RedemptionNavPerShare[redemption_id] = nav_per_share; RedemptionPayout[redemption_id] = payout;
        RedemptionDeadlineSlot[redemption_id] = context::block_height() SLOT_deadline settlement_window(market_id: market_id);
        RedemptionStatus[redemption_id] = 1;""", "AssetOps")
    body("settle_redemption(Name redemption_id)", f"""
        {lookup} assert_controller(market_id: market_id); {active}
        require(context::block_height() SLOT_timely @RedemptionDeadlineSlot, E::SettlementDeadlinePassed,);
        let shares = @RedemptionShares; let outstanding = @MarketTotalShares;
        let reserved = reserved_shares(market_id: market_id);
        require(outstanding SLOT_backing reserved && reserved SLOT_held shares, E::InsufficientOutstandingShares);
        let owner = ~RedemptionOwner; let nav_asset = ~MarketNavAsset; let share_asset = ~RedemptionShareAsset;
        let payout = ~RedemptionPayout;
        {transfer(caller, 'owner', 'nav_asset', 'payout')}
        {transfer(custody, caller, 'share_asset', 'shares')}
        MarketTotalShares[market_id] = outstanding SLOT_retire shares;
        MarketReservedShares[market_id] = reserved SLOT_release shares;
        RedemptionStatus[redemption_id] = 2; return payout;""", "AssetOps", " -> quantity")
    body("cancel_redemption(Name redemption_id)", f"""
        {lookup} {active}
        let owner = RedemptionOwner.get(key: redemption_id).unwrap_or(default: {caller});
        require(owner SLOT_owner {caller}, E::RedemptionOwnerMismatch);
        let share_asset = ~RedemptionShareAsset; let shares = ~RedemptionShares;
        let reserved = reserved_shares(market_id: market_id);
        require(reserved SLOT_cancelHeld shares, E::InsufficientOutstandingShares);
        {transfer(custody, 'owner', 'share_asset', 'shares')}
        MarketReservedShares[market_id] = reserved SLOT_cancel shares;
        RedemptionStatus[redemption_id] = 3;""", "AssetOps")
    # These are the query shapes proved for the entire callable table by
    # CodeRwaViews and decoded by CodeRwaRead. Pin each tuple in source
    # order. The two existence checks release a bit, never the account.
    body("main()", "return 1;", "anyone", " -> int")
    body("execution_account()", "return context::seiyaku_subject();", "anyone", " -> AccountId")
    body("rwa_market_state(Name market_id)", """
        var int registered = 0;
        if MarketController.contains(key: market_id) { registered = 1; }
        return (registered, @MarketNavPerShare, @MarketTotalShares, @MarketStatus);
        """, "anyone", " -> (int, decimal, quantity, int)")
    body("settlement_window_slots(Name market_id)",
         "return settlement_window(market_id: market_id);", "anyone", " -> int")
    body("redemption_terms(Name redemption_id)", """
        return (@RedemptionNavPerShare, @RedemptionPayout, @RedemptionDeadlineSlot);
        """, "anyone", " -> (decimal, quantity, int)")
    body("redemption_state(Name redemption_id,)", """
        var int registered = 0;
        if RedemptionOwner.contains(key: redemption_id) { registered = 1; }
        return (registered, @RedemptionShares, @RedemptionPayout, @RedemptionStatus);
        """, "anyone", " -> (int, quantity, quantity, int)")
    if table.keys() != checked:
        raise ValueError(f"unexpected market methods {sorted(table.keys() ^ checked)}")

    # The lower bounds in Lean are written with the constant on the left.
    for field in ("low", "min"):
        values[field] = {">": "<", "≥": "≤", "<": ">", "≤": "≥"}.get(values[field], values[field])
    return PROJECTION.substitute(values)


PROJECTION = Template("""namespace Projection

def initial (l : Ledger.State n) (price total : Nat) : State n m :=
  ⟨l, price, total, 0, 1, 7200, fun _ => none⟩

def put (s : State n m) (id : Fin m) (r : Ticket n) :=
  fun j => if j = id then some r else s.ticket j

def quote (c : Config n) (shares price : Nat) :=
  Pricing.down (shares * price) (10 ^ 28) c.tick

def execute (c : Config n) (auth : Admit n) (s : State n m) (actor : Fin n) (slot : Nat) :
    Action m → Option (State n m)
  | .report price total status =>
    if actor = c.controller ∧ price $price 0 ∧ 1 $low status ∧ status $high 3 ∧ total $total s.reserved then
      some { s with price, total, status }
    else none
  | .window slots =>
    if actor = c.controller ∧ 1 $min slots ∧ slots $max 1000000 then
      some { s with window := slots }
    else none
  | .request id shares floor =>
    let payout := quote c shares s.price
    if s.status = 1 ∧ (s.ticket id).isNone ∧ shares $positive 0 ∧
        s.reserved $bound s.total ∧ shares $room s.total - s.reserved ∧ payout $payout 0 ∧
        payout $least floor then
      (step auth s.ledger ⟨c.share, .transfer actor c.custody shares⟩).map fun out =>
        { s with
          ledger := out, reserved := s.reserved $reserve shares,
          ticket := put s id ⟨actor, shares, s.price, payout, slot $deadline s.window, 1⟩ }
    else none
  | .settle id =>
    (s.ticket id).bind fun r =>
      if actor = c.controller ∧ r.status = 1 ∧ slot $timely r.deadline ∧
          s.total $backing s.reserved ∧ s.reserved $held r.shares then
        (run auth s.ledger [⟨c.nav, .transfer actor r.owner r.payout⟩,
          ⟨c.share, .transfer c.custody actor r.shares⟩]).map fun out =>
          { s with
            ledger := out, total := s.total $retire r.shares, reserved := s.reserved $release r.shares,
            ticket := put s id { r with status := 2 } }
      else none
  | .cancel id =>
    (s.ticket id).bind fun r =>
      if r.status = 1 ∧ r.owner $owner actor ∧ s.reserved $cancelHeld r.shares then
        (step auth s.ledger ⟨c.share, .transfer c.custody r.owner r.shares⟩).map fun out =>
          { s with
            ledger := out, reserved := s.reserved $cancel r.shares,
            ticket := put s id { r with status := 3 } }
      else none

end Projection""")


def check(source: str, model: str):
    def code(text):
        text = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        if any(x in text for x in ('"', '/-', '-/')):
            raise ValueError("unreviewed syntax in redemption model")
        return text

    lean = code(model)
    if lean.count("namespace Projection") != 1 or "\n" + project(source) + "\n" not in lean:
        raise ValueError("review RWA execution against Redemption.Projection")
    prices = code(MODEL.with_name("Pricing.lean").read_text())
    if "\ndef down (x d tick : Nat) := x / (tick * d) * tick\n\n" not in prices:
        raise ValueError("review payout rounding in Pricing.lean")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("RWA market administration, redemption and query paths match the reviewed projections")
