"""Check single-epoch inserts, tombstones, slot reuse and funding.

Use the close checker for configuration, archive and shared transfer helpers.
Each current slot index i is represented as i - EpochFirstOrderIndexById[epoch].
The model retains all used names in lookup and the live prefix of the free
stack in reverse order. Reviewed correspondence and assumptions in AUCTION.md.
"""
from __future__ import annotations

import check_auction_close as close

CONTRACT = close.CONTRACT
MODEL = close.MODEL.with_name("AuctionBook.lean")

# Include signatures, authorities, guards, ledger actions and every state write.
MUTATORS = (
    """fn assert_owner_or_guardian() {
        if AuctionOwner == context::authority() {
            return;
        }
        require(
            AuctionGuardian == context::authority(),
            EpochAuctionError::AuctionGuardianMismatch,
        );
    }""",
    """kotoage fn enter_paused() authorize(Admin) {
        assert_owner_or_guardian();
        AuctionPaused = 1;
    }""",
    """kotoage fn exit_paused() authorize(Admin) {
        assert_owner();
        AuctionPaused = 0;
    }""",
    """kotoage fn submit_order(
        Name order_id,
        int side,
        quantity amount,
        int limit_tick,
    ) authorize(AssetOps)
    {
        assert_active_epoch();
        assert_not_paused();
        require(side == 1 || side == 2, EpochAuctionError::InvalidSide);
        require(amount > zero_quantity(), EpochAuctionError::InvalidAmount);
        require(limit_tick > 0, EpochAuctionError::InvalidLimitTick);
        require(
            limit_tick >= EpochLowerTick && limit_tick <= EpochUpperTick,
            EpochAuctionError::LimitTickOutsideGrid,
        );
        require(
            (limit_tick - EpochLowerTick) % EpochTickStep == 0,
            EpochAuctionError::LimitTickMisaligned,
        );
        require(!OrderOwner.contains(order_id), EpochAuctionError::OrderExists);
        require(EpochOrderCount < EpochMaxOrders, EpochAuctionError::EpochOrderCap);
        let current_slot = context::block_height();
        require(current_slot >= EpochStartSlot, EpochAuctionError::EpochNotStarted);
        require(current_slot < EpochEndSlot, EpochAuctionError::EpochClosed);
        let asset = (side == 1) ? AuctionQuoteAsset : AuctionBaseAsset;
        move_asset_if_needed(
            source: context::authority(),
            destination: AuctionContractId,
            asset: asset,
            amount: amount,
        );
        var index = NextOrderIndex;
        if EpochFreeSlotCount > 0 {
            EpochFreeSlotCount = EpochFreeSlotCount - 1;
            index = EpochFreeSlot
                .get(EpochFreeSlotCount)
                .expect(EpochAuctionError::OrderIndexCorrupt);
        } else {
            NextOrderIndex = index + 1;
        }
        OrderByIndex[index] = order_id;
        OrderSlot[order_id] = index;
        OrderOwner[order_id] = context::authority();
        OrderEpoch[order_id] = EpochId;
        OrderSide[order_id] = side;
        OrderAmount[order_id] = amount;
        OrderLimitTick[order_id] = limit_tick;
        OrderStatus[order_id] = 1;
        OrderBaseOut[order_id] = zero_quantity();
        OrderQuoteOut[order_id] = zero_quantity();
        OrderBaseRefund[order_id] = zero_quantity();
        OrderQuoteRefund[order_id] = zero_quantity();
        EpochOrderCount = EpochOrderCount + 1;
    }""",
    """kotoage fn cancel_order(Name order_id) authorize(AssetOps)
    {
        require(
            order_owner_value(order_id) == context::authority(),
            EpochAuctionError::OrderOwnerMismatch,
        );
        require(OrderStatus.get(order_id).unwrap_or(0) == 1, EpochAuctionError::OrderNotActive);
        require(
            epoch_status_for(order_epoch_value(order_id)) == 1,
            EpochAuctionError::EpochNotActive,
        );
        require(context::block_height() < EpochEndSlot, EpochAuctionError::EpochClosed);
        let side = OrderSide.get(order_id).unwrap_or(0);
        let amount = order_amount_value(order_id);
        OrderStatus[order_id] = 2;
        EpochFreeSlot[EpochFreeSlotCount] = OrderSlot
            .get(order_id)
            .expect(EpochAuctionError::OrderIndexCorrupt);
        EpochFreeSlotCount = EpochFreeSlotCount + 1;
        EpochOrderCount = EpochOrderCount - 1;
        if side == 1 {
            OrderQuoteRefund[order_id] = amount;
            move_asset_if_needed(
                source: AuctionContractId,
                destination: context::authority(),
                asset: AuctionQuoteAsset,
                amount: amount,
            );
        } else {
            OrderBaseRefund[order_id] = amount;
            move_asset_if_needed(
                source: AuctionContractId,
                destination: context::authority(),
                asset: AuctionBaseAsset,
                amount: amount,
            );
        }
    }""",
)

STATES = """state int AuctionInitialized;
state AccountId AuctionOwner;
state AccountId AuctionGuardian;
state AccountId AuctionContractId;
state int AuctionContractBound;
state int AuctionPaused;
state AssetDefinitionId AuctionBaseAsset;
state AssetDefinitionId AuctionQuoteAsset;

state int EpochId;
state int EpochStartSlot;
state int EpochEndSlot;
state int EpochLowerTick;
state int EpochUpperTick;
state int EpochTickStep;
state int EpochMaxOrders;
state int EpochStatus;
state int EpochOrderCount;
state quantity EpochClearingBase;
state int EpochClearingTick;
state quantity EpochBidBaseAtClearing;
state quantity EpochAskBaseAtClearing;
state int EpochLastCloseSlot;

state int EpochSweepTick;
state int EpochSweepFirstBest;
state int EpochSweepLastBest;
state quantity EpochSweepBase;
state quantity EpochSweepImbalance;
state quantity EpochSweepBid;
state quantity EpochSweepAsk;

state StateMap<int, int> EpochStatusById;
state StateMap<int, int> EpochClearingTickById;
state StateMap<int, quantity> EpochClearingBaseById;
state StateMap<int, quantity> EpochBidBaseAtClearingById;
state StateMap<int, quantity> EpochAskBaseAtClearingById;

state StateMap<int, int> EpochFirstOrderIndexById;
state int NextOrderIndex;
state int EpochFreeSlotCount;
state StateMap<int, int> EpochFreeSlot;
state StateMap<int, Name> OrderByIndex;
state StateMap<Name, int> OrderSlot;
state StateMap<Name, AccountId> OrderOwner;
state StateMap<Name, int> OrderEpoch;
state StateMap<Name, int> OrderSide;
state StateMap<Name, quantity> OrderAmount;
state StateMap<Name, int> OrderLimitTick;
state StateMap<Name, int> OrderStatus;
state StateMap<Name, quantity> OrderBaseOut;
state StateMap<Name, quantity> OrderQuoteOut;
state StateMap<Name, quantity> OrderBaseRefund;
state StateMap<Name, quantity> OrderQuoteRefund;"""

PROJECTION = """structure Config where
  epoch : Nat
  first : Nat
  start : Nat
  deadline : Nat
  cap : Nat
  grid : Grid
  reserved : Nat → Bool

structure Row (n : Nat) where
  id : Nat
  owner : Fin n
  slot : Slot

structure Book (n : Nat) where
  rows : List (Row n)
  lookup : Nat → Option (Row n × Nat)
  free : List Nat
  active : Nat

def configure (c : Config) (owner caller : Fin n) (paused : Bool)
    (previous status now : Nat) : Option (Book n) :=
  if owner = caller ∧ paused = false ∧ status ≠ 1 ∧ previous < c.epoch ∧
      c.start < c.deadline ∧ 0 < c.grid.lower ∧ c.grid.lower ≤ c.grid.upper ∧
      0 < c.grid.spacing ∧ (c.grid.upper - c.grid.lower) % c.grid.spacing = 0 ∧
      count c.grid ≤ 64 ∧ 0 < c.cap ∧ c.cap ≤ 64 ∧ now ≤ c.start then
    some ⟨[], fun _ => none, [], 0⟩
  else none

def slots (b : Book n) := b.rows.map Row.slot

def nextIndex (c : Config) (b : Book n) := c.first + b.rows.length

def write (b : Book n) (i : Nat) (o : Row n) (rows : List (Row n))
    (stack : List Nat) (active : Nat) : Book n :=
  ⟨rows, fun id => if id = o.id then some (o,i) else b.lookup id, stack, active⟩

def insert (b : Book n) (o : Row n) :=
  match b.free with
  | [] => write b b.rows.length o (b.rows ++ [o]) [] (b.active + 1)
  | i :: stack => write b i o (b.rows.set i o) stack (b.active + 1)

def cancelled (o : Row n) : Row n := { o with slot := {o.slot with status := 2} }

def release (b : Book n) (i : Nat) (o : Row n) :=
  write b i (cancelled o) (b.rows.set i (cancelled o)) (i :: b.free) (b.active - 1)

def move (p : Pool n) (g : Grid) (auth : Admit n) (s : State n)
    (src dst : Fin n) (o : Slot) :=
  let asset := if o.bid then p.quote else p.base
  let scale := if o.bid then g.quoteScale else g.baseScale
  if 0 < o.amount then
    if src ≠ dst then step auth s ⟨asset, .transfer src dst (o.amount * unit scale)⟩ else none
  else some s

def submit (p : Pool n) (c : Config) (auth : Admit n) (s : State n) (b : Book n)
    (caller : Fin n) (paused : Bool) (now id side amount limit : Nat) : Option (Book n × State n) :=
  if paused = false ∧ (side = 1 ∨ side = 2) ∧ 0 < amount ∧ 0 < limit ∧
      c.grid.lower ≤ limit ∧ limit ≤ c.grid.upper ∧ (limit - c.grid.lower) % c.grid.spacing = 0 ∧
      c.reserved id = false ∧ (b.lookup id).isNone ∧ b.active < c.cap ∧
      c.start ≤ now ∧ now < c.deadline then
    let o : Row n := ⟨id, caller, ⟨side == 1, amount, limit, 1⟩⟩
    (move p c.grid auth s caller p.vault o.slot).map fun t => (insert b o,t)
  else none

def cancel (p : Pool n) (c : Config) (auth : Admit n) (s : State n) (b : Book n)
    (caller : Fin n) (now id : Nat) : Option (Book n × State n) := do
  let (o,i) ← b.lookup id
  if o.owner = caller ∧ o.slot.status = 1 ∧ now < c.deadline then
    (move p c.grid auth s p.vault caller o.slot).map fun t => (release b i o,t)
  else none

def Vacant (rows : List (Row n)) (i : Nat) :=
  ∃ o, rows[i]? = some o ∧ o.slot.status = 2

structure Layout (b : Book n) : Prop where
  forward : ∀ i o, b.rows[i]? = some o →
    b.lookup o.id = some (o,i) ∧ 0 < o.slot.amount ∧ (o.slot.status = 1 ∨ o.slot.status = 2)
  reverse : ∀ id o i, b.lookup id = some (o,i) →
    o.id = id ∧ (o.slot.status = 2 ∨ (o.slot.status = 1 ∧ b.rows[i]? = some o))
  distinct : b.free.Nodup
  vacancies : ∀ i, i ∈ b.free ↔ Vacant b.rows i

structure Counts (c : Config) (b : Book n) : Prop where
  count : b.active = liveCount (slots b)
  span : b.active + b.free.length = b.rows.length
  bound : b.rows.length ≤ c.cap

structure Safe (p : Pool n) (c : Config) (origin : State n) (b : Book n) (s : State n) : Prop where
  grid : legal c.grid
  cap : c.cap ≤ 64
  layout : Layout b
  counts : Counts c b
  balances : held p (blank c.grid 0) (origin.balance p.base p.vault)
    (origin.balance p.quote p.vault) s (locked (slots b))

inductive Reachable (p : Pool n) (c : Config) (origin : State n) : Book n → State n → Prop
  | openEpoch {b : Book n} {owner caller : Fin n} {paused : Bool} {previous status now : Nat} :
      configure c owner caller paused previous status now = some b → Reachable p c origin b origin
  | place {b b' : Book n} {s t : State n} {auth : Admit n} {caller : Fin n}
      {paused : Bool} {now id side amount limit : Nat} :
      Reachable p c origin b s →
      submit p c auth s b caller paused now id side amount limit = some (b',t) →
      Reachable p c origin b' t
  | revoke {b b' : Book n} {s t : State n} {auth : Admit n} {caller : Fin n} {now id : Nat} :
      Reachable p c origin b s →
      cancel p c auth s b caller now id = some (b',t) → Reachable p c origin b' t"""


def check(source: str, model: str) -> None:
    close.check(source, close.MODEL.read_text())
    words = close.reviewed_tokens(source)
    table = close.declarations(words)
    states = close.tokens(STATES)
    if words.count("state") != states.count("state") or words[words.index("state"):][:len(states)] != states:
        raise ValueError("changed EpochAuction storage declarations")
    covered = {"hajimari"}
    for shape in close.SHAPES + MUTATORS:
        expected = close.tokens(shape)
        if "fn" not in expected:
            continue
        name = expected[expected.index("fn") + 1]
        covered.add(name)
        if shape in MUTATORS:
            if sum(words[i:i+len(expected)] == expected for i, w in enumerate(words) if w == expected[0]) != 1:
                raise ValueError(f"changed EpochAuction.{name} declaration or body")
    if covered != {name for name, (kind, _, _) in table.items() if kind != "view"}:
        raise ValueError("changed auction mutator inventory")
    if close.definitions(model) != PROJECTION:
        raise ValueError("review changed AuctionBook definitions")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Epoch auction configuration, slot reuse and deposit/refund paths match the reviewed model")
