"""Review the epoch auction close and payment path against AuctionClose.lean.

The templates describe this bounded Ko fragment, including its agreeing helpers
in check_auction_settlement. The model takes ordered, unique, complete slots,
consistent lookup, count and scales, and faithfully rounded arithmetic as inputs.
See formal/AUCTION.md for the conditional history and the storage boundary.
"""
from __future__ import annotations

import re

import check_auction_settlement as settlement
from contract_projection import reviewed_tokens
from check_asset_access import declarations
from verify_contract_proofs import permission_tokens as tokens

CONTRACT = settlement.CONTRACT
MODEL = settlement.MODEL.with_name("AuctionClose.lean")
CLEARING = MODEL.with_name("Clearing.lean")

# Each pattern includes its complete signature and authority. A pattern ending
# at the opening brace delegates the body to check_auction_settlement.
SHAPES = (
    """trigger soraswap_epoch_auction_close -> native_epoch_auction_close {
        on time pre_commit;
        repeats indefinitely;
        metadata {
            "tag": "soraswap";
            "module": "batch_amm.epoch_auction";
            "__enabled": false;
        }
    }""",
    """fn zero_quantity() -> quantity {""",
    """fn close_trigger_name() -> Name {
        let trigger_name = Name::parse("soraswap_epoch_auction_close");
        return trigger_name;
    }""",
    """fn min_quantity(quantity left, quantity right) -> quantity {
        if left <= right {
            return left;
        }
        return right;
    }""",
    """fn quantity_distance(quantity left, quantity right) -> quantity {
        if left >= right {
            return left - right;
        }
        return right - left;
    }""",
    """fn assert_owner() {
        require(AuctionOwner == context::authority(), EpochAuctionError::AuctionOwnerMismatch);
    }""",
    """fn assert_not_paused() {
        require(AuctionPaused == 0, EpochAuctionError::AuctionPaused);
    }""",
    """fn assert_active_epoch() {
        require(EpochStatus == 1, EpochAuctionError::EpochNotActive);
    }""",
    """fn assert_order_exists(Name order_id) {""",
    """fn order_owner_value(Name order_id) -> AccountId {""",
    """fn order_epoch_value(Name order_id) -> int {""",
    """fn order_amount_value(Name order_id) -> quantity {""",
    """fn epoch_status_for(int order_epoch) -> int {""",
    """fn epoch_clearing_tick_for(int order_epoch) -> int {""",
    """fn epoch_clearing_base_for(int order_epoch) -> quantity {""",
    """fn epoch_bid_base_at_clearing_for(int order_epoch) -> quantity {""",
    """fn epoch_ask_base_at_clearing_for(int order_epoch) -> quantity {""",
    """fn persist_current_epoch_state() {
        if EpochId > 0 {
            EpochStatusById[EpochId] = EpochStatus;
            EpochClearingTickById[EpochId] = EpochClearingTick;
            EpochClearingBaseById[EpochId] = EpochClearingBase;
            EpochBidBaseAtClearingById[EpochId] = EpochBidBaseAtClearing;
            EpochAskBaseAtClearingById[EpochId] = EpochAskBaseAtClearing;
        }
    }""",
    """fn close_current_epoch( int clearing_tick, quantity clearing_base, quantity bid_base_at_clearing,
        quantity ask_base_at_clearing, int close_slot, ) {
        EpochClearingTick = clearing_tick;
        EpochClearingBase = clearing_base;
        EpochBidBaseAtClearing = bid_base_at_clearing;
        EpochAskBaseAtClearing = ask_base_at_clearing;
        EpochLastCloseSlot = close_slot;
        EpochStatus = 2;
        persist_current_epoch_state();
    }""",
    """fn tick_price(int tick) -> decimal {""",
    """fn asset_scale(AssetDefinitionId _ asset) -> int {""",
    """fn base_capacity_for_bid(quantity quote_amount, int tick, int scale) -> quantity {""",
    """fn quote_for_base(quantity base_amount, int tick, int scale) -> quantity {""",
    """fn crossing_side(Name order_id, int tick) -> int {""",
    """fn asset_unit(int _ scale) -> quantity {""",
    """fn lot_for_tick(int _ tick, int _ base_scale, int _ quote_scale) -> quantity {""",
    """fn whole_lots(quantity _ amount, quantity _ lot) -> quantity {""",
    """fn capacity_for_order(Name order_id, int side, int tick, int scale, quantity lot) -> quantity {""",
    """fn totals_at_tick(int tick, int scale, int quote_scale) -> (quantity, quantity, quantity) {
        let lot = lot_for_tick(tick, scale, quote_scale);
        var bid_base = zero_quantity();
        var ask_base = zero_quantity();
        let first = EpochFirstOrderIndexById.get(EpochId).expect(EpochAuctionError::OrderIndexCorrupt);
        for offset in range(64) {
            let index = first + offset;
            if index >= NextOrderIndex {
                break;
            }
            let order_id = OrderByIndex.get(index).expect(EpochAuctionError::OrderIndexCorrupt);
            if OrderStatus.get(order_id).unwrap_or(0) == 1
                && OrderEpoch.get(order_id).unwrap_or(0) == EpochId
            {
                let side = crossing_side(order_id: order_id, tick: tick);
                if side != 0 {
                    let capacity = capacity_for_order(order_id: order_id, side: side, tick: tick, scale: scale, lot: lot);
                    if side == 1 {
                        bid_base = bid_base + capacity;
                    } else {
                        ask_base = ask_base + capacity;
                    }
                }
            }
        }
        return (bid_base, ask_base, min_quantity(left: bid_base, right: ask_base));
    }""",
    """fn advance_clearing(int current_slot) {
        let scale = asset_scale(AuctionBaseAsset);
        let quote_scale = asset_scale(AuctionQuoteAsset);
        if EpochSweepTick <= EpochUpperTick {
            let slots = NextOrderIndex
                - EpochFirstOrderIndexById.get(EpochId).expect(EpochAuctionError::OrderIndexCorrupt);
            var tick = EpochSweepTick;
            var first_best_tick = EpochSweepFirstBest;
            var last_best_tick = EpochSweepLastBest;
            var best_base = EpochSweepBase;
            var best_imbalance = EpochSweepImbalance;
            var best_bid = EpochSweepBid;
            var best_ask = EpochSweepAsk;
            for step in range(2) {
                if tick > EpochUpperTick || (step > 0 && (step + 1) * slots > 64) {
                    break;
                }
                let totals = totals_at_tick(tick: tick, scale: scale, quote_scale: quote_scale);
                let imbalance = quantity_distance(left: totals.0, right: totals.1);
                if totals.2 > best_base
                    || (totals.2 == best_base && imbalance < best_imbalance)
                {
                    first_best_tick = tick;
                    last_best_tick = tick;
                    best_base = totals.2;
                    best_imbalance = imbalance;
                    best_bid = totals.0;
                    best_ask = totals.1;
                } else {
                    if totals.2 == best_base && imbalance == best_imbalance {
                        last_best_tick = tick;
                    }
                }
                tick = tick + EpochTickStep;
            }
            EpochSweepTick = tick;
            EpochSweepFirstBest = first_best_tick;
            EpochSweepLastBest = last_best_tick;
            EpochSweepBase = best_base;
            EpochSweepImbalance = best_imbalance;
            EpochSweepBid = best_bid;
            EpochSweepAsk = best_ask;
            return;
        }
        var clearing_tick = EpochSweepFirstBest;
        var bid_base = EpochSweepBid;
        var ask_base = EpochSweepAsk;
        let midpoint_steps = (EpochSweepLastBest - EpochSweepFirstBest) / EpochTickStep / 2;
        if midpoint_steps > 0 && EpochSweepBase > zero_quantity() {
            let midpoint = EpochSweepFirstBest + midpoint_steps * EpochTickStep;
            let totals = totals_at_tick(tick: midpoint, scale: scale, quote_scale: quote_scale);
            if totals.2 == EpochSweepBase
                && quantity_distance(left: totals.0, right: totals.1) == EpochSweepImbalance
            {
                clearing_tick = midpoint;
                bid_base = totals.0;
                ask_base = totals.1;
            }
        }
        close_current_epoch(
            clearing_tick: clearing_tick,
            clearing_base: EpochSweepBase,
            bid_base_at_clearing: bid_base,
            ask_base_at_clearing: ask_base,
            close_slot: current_slot,
        );
    }""",
    """fn move_asset_if_needed( AccountId source, AccountId destination, AssetDefinitionId asset,
        quantity amount, ) {""",
    """fn close_epoch_impl(int reject_before_deadline) {
        assert_active_epoch();
        let current_slot = context::block_height();
        if current_slot < EpochEndSlot {
            require(reject_before_deadline == 0, EpochAuctionError::EpochNotClosed);
            return;
        }
        if EpochOrderCount == 0 {
            close_current_epoch(
                clearing_tick: 0,
                clearing_base: zero_quantity(),
                bid_base_at_clearing: zero_quantity(),
                ask_base_at_clearing: zero_quantity(),
                close_slot: current_slot,
            );
            return;
        }
        advance_clearing(current_slot: current_slot);
    }""",
    """fn assert_valid_initialization( AssetDefinitionId base_asset, AssetDefinitionId quote_asset,
        AccountId custody_account, ) {
        require(base_asset != quote_asset, EpochAuctionError::IdenticalAssets);
        require(custody_account != context::authority(), EpochAuctionError::CustodyAccountIsOwner);
    }""",
    """fn assert_valid_epoch_configuration( int epoch_id, int start_slot, int end_slot, int lower_tick,
        int upper_tick, int tick_step, int max_orders, ) {
        require(epoch_id > EpochId, EpochAuctionError::StaleEpoch);
        require(start_slot >= 0, EpochAuctionError::InvalidStartSlot);
        require(end_slot > start_slot, EpochAuctionError::InvalidEndSlot);
        require(lower_tick > 0, EpochAuctionError::InvalidLowerTick);
        require(upper_tick >= lower_tick, EpochAuctionError::InvalidUpperTick);
        require(tick_step > 0, EpochAuctionError::InvalidTickStep);
        require((upper_tick - lower_tick) % tick_step == 0, EpochAuctionError::MisalignedTickGrid);
        let tick_count = (upper_tick - lower_tick) / tick_step + 1;
        require(tick_count <= 64, EpochAuctionError::TooManyTicks);
        require(max_orders > 0 && max_orders <= 64, EpochAuctionError::InvalidMaxOrders);
        require(start_slot >= context::block_height(), EpochAuctionError::StaleStartSlot);
    }""",
    """hajimari( AssetDefinitionId base_asset, AssetDefinitionId quote_asset, AccountId custody_account,
        AccountId guardian, ) {
        assert_valid_initialization( base_asset: base_asset, quote_asset: quote_asset,
            custody_account: custody_account, );
        AuctionInitialized = 1;
        AuctionOwner = context::authority();
        AuctionGuardian = guardian;
        AuctionContractId = custody_account;
        AuctionContractBound = 1;
        AuctionPaused = 1;
        AuctionBaseAsset = base_asset;
        AuctionQuoteAsset = quote_asset;
        EpochId = 0;
        EpochStartSlot = 0;
        EpochEndSlot = 0;
        EpochLowerTick = 0;
        EpochUpperTick = 0;
        EpochTickStep = 1;
        EpochMaxOrders = 0;
        EpochStatus = 0;
        EpochOrderCount = 0;
        EpochClearingTick = 0;
        EpochClearingBase = zero_quantity();
        EpochBidBaseAtClearing = zero_quantity();
        EpochAskBaseAtClearing = zero_quantity();
        EpochLastCloseSlot = 0;
        EpochSweepTick = 0;
        EpochSweepFirstBest = 0;
        EpochSweepLastBest = 0;
        EpochSweepBase = zero_quantity();
        EpochSweepImbalance = zero_quantity();
        EpochSweepBid = zero_quantity();
        EpochSweepAsk = zero_quantity();
        NextOrderIndex = 1;
        EpochFreeSlotCount = 0;
    }""",
    """kotoage fn configure_epoch( int epoch_id, int start_slot, int end_slot, int lower_tick,
        int upper_tick, int tick_step, int max_orders, ) authorize(Admin) {
        assert_owner();
        assert_not_paused();
        require(EpochStatus != 1, EpochAuctionError::EpochActive);
        persist_current_epoch_state();
        assert_valid_epoch_configuration( epoch_id: epoch_id, start_slot: start_slot, end_slot: end_slot,
            lower_tick: lower_tick, upper_tick: upper_tick, tick_step: tick_step, max_orders: max_orders,
        );
        EpochFirstOrderIndexById[epoch_id] = NextOrderIndex;
        EpochId = epoch_id;
        EpochStartSlot = start_slot;
        EpochEndSlot = end_slot;
        EpochLowerTick = lower_tick;
        EpochUpperTick = upper_tick;
        EpochTickStep = tick_step;
        EpochMaxOrders = max_orders;
        EpochStatus = 1;
        EpochOrderCount = 0;
        EpochClearingTick = 0;
        EpochClearingBase = zero_quantity();
        EpochBidBaseAtClearing = zero_quantity();
        EpochAskBaseAtClearing = zero_quantity();
        EpochLastCloseSlot = 0;
        EpochSweepTick = lower_tick;
        EpochSweepFirstBest = 0;
        EpochSweepLastBest = 0;
        EpochSweepBase = zero_quantity();
        EpochSweepImbalance = zero_quantity();
        EpochSweepBid = zero_quantity();
        EpochSweepAsk = zero_quantity();
        EpochFreeSlotCount = 0;
        persist_current_epoch_state();
        ledger::trigger::set_enabled(trigger: close_trigger_name(), enabled: 1 == 1);
    }""",
    """kotoage fn close_epoch() authorize(Entry) {
        close_epoch_impl(1);
    }""",
    """kotoage fn native_epoch_auction_close() authorize(Admin) {
        if EpochStatus != 1 {
            ledger::trigger::set_enabled(trigger: close_trigger_name(), enabled: 0 == 1);
            return;
        }
        close_epoch_impl(0);
        if EpochStatus != 1 {
            ledger::trigger::set_enabled(trigger: close_trigger_name(), enabled: 0 == 1);
        }
    }""",
    """fn capacity_before_order(Name order_id, int order_epoch, int side, int tick, int scale, quantity lot) -> quantity {""",
    """fn filled_prefix(quantity _ capacity, quantity _ matched, quantity _ total, int _ scale) -> quantity {""",
    """kotoage fn settle_order(Name order_id) authorize(AssetOps) -> quantity {""",
)


def check_contract(source: str) -> None:
    settlement.check(source, settlement.MODEL.read_text())
    words = reviewed_tokens(source)
    table = declarations(words)
    if sum(w == "trigger" and words[i+2:i+4] == ["-", ">"] for i, w in enumerate(words)) != 1:
        raise ValueError("review changed trigger declarations")
    for shape in SHAPES:
        wanted = tokens(shape)
        if wanted[0] == "trigger":
            name = wanted[1]
        else:
            name = "hajimari" if wanted[0] == "hajimari" else wanted[wanted.index("fn") + 1]
            kind = "private" if wanted[0] == "fn" else wanted[0]
            if name not in table or table[name][0] != kind:
                raise ValueError(f"changed {name} declaration")
        if sum(words[i:i+len(wanted)] == wanted for i, w in enumerate(words) if w == wanted[0]) != 1:
            raise ValueError(f"review changed {name} in EpochAuction")


def definitions(lean: str) -> str:
    # Check all structures and computational definitions. Retain indentation,
    # so changing the scope of a Lean branch cannot pass by reformatting.
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", lean, flags=re.S)
    lean = "\n".join(line.rstrip() for line in lean.splitlines() if line.strip())
    return "\n\n".join(re.findall(
        r"^(?:def|inductive|structure) [^\n]+(?:\n +[^\n]+)*", lean, flags=re.M))


# The two reviewed translations share the settlement projection checked above.
# Slot quantities count the indivisible ticks of the deposited asset.

GRID = """structure Book where
  market : Auction.Market
  bids : List Nat
  asks : List Nat
  bidLots : market.lot ∣ bids.sum
  askLots : market.lot ∣ asks.sum

def volume (b : Book) := min b.bids.sum b.asks.sum

def gap (b : Book) := b.bids.sum - b.asks.sum + (b.asks.sum - b.bids.sum)

structure Best where
  lo : Nat
  hi : Nat
  amount : Nat
  imbalance : Nat

def Better (b : Book) (w : Best) : Prop :=
  volume b > w.amount ∨ (volume b = w.amount ∧ gap b < w.imbalance)

def Tie (b : Book) (w : Best) : Prop := volume b = w.amount ∧ gap b = w.imbalance

def update (w : Best) (b : Book) (i : Nat) : Best :=
  if Better b w then ⟨i, i, volume b, gap b⟩
  else if Tie b w then { w with hi := i } else w

def scan (atTick : Nat → Book) : Nat → Best
  | 0 => ⟨0,0,0,0⟩
  | n+1 => update (scan atTick n) (atTick n) n

structure Correct (f : Nat → Book) (n : Nat) (w : Best) : Prop where
  optimal : ∀ i < n, ¬Better (f i) w
  ends : 0 < w.amount → w.lo ≤ w.hi ∧ w.hi < n ∧ Tie (f w.lo) w ∧ Tie (f w.hi) w
  bounds : 0 < w.amount → ∀ i < n, Tie (f i) w → w.lo ≤ i ∧ i ≤ w.hi

def middle (w : Best) := w.lo + (w.hi - w.lo) / 2

def choose (f : Nat → Book) (n : Nat) : Option Nat :=
  let w := scan f n
  if w.amount = 0 then none
  else if 0 < (w.hi - w.lo) / 2 ∧ Tie (f (middle w)) w then some (middle w)
  else some w.lo

def price (lower spacing i : Nat) := lower + i * spacing"""

CLOSE = """structure Grid where
  lower : Nat
  upper : Nat
  spacing : Nat
  baseScale : Option (Fin 29)
  quoteScale : Option (Fin 29)

def count (g : Grid) := (g.upper - g.lower) / g.spacing + 1

def legal (g : Grid) := 0 < g.lower ∧ g.lower ≤ g.upper ∧ 0 < g.spacing ∧
  (g.upper - g.lower) % g.spacing = 0 ∧ count g ≤ 64

def blank (g : Grid) (tick : Nat) : Epoch :=
  ⟨2, tick, 0, 0, 0, g.baseScale, g.quoteScale⟩

def caps (e : Epoch) (bid : Bool) (xs : List Slot) :=
  xs.map fun o => if o.status = 1 ∧ o.bid = bid ∧ crosses e o then capacity e o else 0

def book (g : Grid) (xs : List Slot) (i : Nat) : Clearing.Book :=
  let e := blank g (Clearing.price g.lower g.spacing i)
  ⟨market e, caps e true xs, caps e false xs, lots _ _ _, lots _ _ _⟩

def winner (g : Grid) (xs : List Slot) (i : Nat) : Epoch :=
  let b := book g xs i
  { blank g (Clearing.price g.lower g.spacing i) with
    matched := Clearing.volume b, bids := b.bids.sum, asks := b.asks.sum }

def compute (g : Grid) (xs : List Slot) :=
  if xs.any (fun o => o.status == 1) then
    match Clearing.choose (book g xs) (count g) with
    | none => blank g 0
    | some i => winner g xs i
  else blank g 0

structure Action where
  write : Option (Epoch × Nat)
  disable : Bool

def close (g : Grid) (xs : List Slot) (native : Bool) (status deadline now : Nat) : Option Action :=
  if status ≠ 1 then
    if native then some ⟨none, true⟩ else none
  else if now < deadline then
    if native then some ⟨none, false⟩ else none
  else some ⟨some (compute g xs, now), native⟩

def Ready (xs : List Slot) :=
  xs.length ≤ 64 ∧ ∀ o ∈ xs, 0 < o.amount ∧ (o.status = 1 ∨ o.status = 2)

def sideTotal (e : Epoch) (bid : Bool) := if bid then e.bids else e.asks

def progress (e : Epoch) (bid : Bool) (xs : List Slot) : Nat × Nat :=
  let a := portion e (sideTotal e bid) (prior e bid xs)
  (a, cost e a)

def deposit (o : Slot) : Nat × Nat :=
  if o.status = 1 then (if o.bid then (0,o.amount) else (o.amount,0)) else (0,0)

def due (e : Epoch) (pre : List Slot) (o : Slot) : Nat × Nat :=
  if o.status = 1 then
    let f := fill e o pre
    if o.bid then (f.1, o.amount - f.2) else (o.amount - f.1, f.2)
  else (0,0)

def locked : List Slot → Nat × Nat
  | [] => (0,0)
  | o :: xs => ((deposit o).1 + (locked xs).1, (deposit o).2 + (locked xs).2)

def pending (e : Epoch) (pre : List Slot) : List Slot → Nat × Nat
  | [] => (0,0)
  | o :: xs =>
    let rest := pending e (pre ++ [o]) xs
    ((due e pre o).1 + rest.1, (due e pre o).2 + rest.2)

def plus (a b : Nat × Nat) := (a.1 + b.1, a.2 + b.2)

def Accounts (beforeBid beforeAsk afterBid afterAsk pay fund : Nat × Nat) : Prop :=
  pay.1 + afterAsk.1 + beforeBid.1 = fund.1 + afterBid.1 + beforeAsk.1 ∧
  pay.2 + afterBid.2 + beforeAsk.2 = fund.2 + afterAsk.2 + beforeBid.2

structure Pool (n : Nat) where
  vault : Fin n
  base : Asset
  quote : Asset
  distinct : base ≠ quote

def held (p : Pool n) (e : Epoch) (x y : Nat) (s : State n) (q : Nat × Nat) :=
  s.balance p.base p.vault = x + q.1 * unit e.baseScale ∧
  s.balance p.quote p.vault = y + q.2 * unit e.quoteScale

def liveCount (xs : List Slot) := xs.countP (fun o => o.status == 1)

inductive History (p : Pool n) (e : Epoch) (origin : State n) (initial : List Slot) :
    State n → List Slot → Nat → Prop
  | init : History p e origin initial origin initial 0
  | pay {s t : State n} {l after : List Slot} {o : Slot} {r : Receipt} {k : Nat}
      {caller owner : Fin n} {auth : Admit n} :
      History p e origin initial s (l ++ o :: after) k →
      settle auth s e o l caller owner p.vault p.base p.quote = some (r,t) →
      History p e origin initial t (l ++ {o with status := r.status} :: after) (k+1)

def totals (b : Clearing.Book) := (b.bids.sum, b.asks.sum)

def scan (f : Nat → Clearing.Book) : Nat → Clearing.Best × Nat × Nat
  | 0 => (⟨0,0,0,0⟩, 0, 0)
  | k+1 =>
    let prev := scan f k
    let b := f k
    (Clearing.update prev.1 b k, if Clearing.Better b prev.1 then totals b else prev.2)

def store (g : Grid) (price amount : Nat) (pair : Nat × Nat) : Epoch :=
  { blank g price with matched := amount, bids := pair.1, asks := pair.2 }

def read (g : Grid) (xs : List Slot) : Epoch :=
  let f := book g xs
  let w := scan f (count g)
  let price := Clearing.price g.lower g.spacing
  let steps := (price w.1.hi - price w.1.lo) / g.spacing / 2
  if w.1.amount = 0 then blank g 0
  else if steps > 0 ∧ Clearing.Tie (f (Clearing.middle w.1)) w.1 then
    store g (price w.1.lo + steps * g.spacing) w.1.amount (totals (f (Clearing.middle w.1)))
  else store g (price w.1.lo) w.1.amount w.2"""


def check(source: str, model: str, clearing: str | None = None) -> None:
    check_contract(source)
    if definitions(CLEARING.read_text() if clearing is None else clearing) != GRID:
        raise ValueError("review changed Clearing grid, ranking or selection equations")
    if definitions(model) != CLOSE:
        raise ValueError("review changed AuctionClose model")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Epoch auction close, cached totals, archived reads and settlement bindings match")
