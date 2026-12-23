import { CoverManagerModel } from "../cover/manager";
import { OptionsFactoryModel } from "../options/factory";
import { MarketOraclePublication, PerpsEngineModel } from "../perps/engine";

type AuctionSide = "bid" | "ask";
type AuctionOrderStatus = "active" | "cancelled" | "settled";

type AuctionOrder = {
  epoch: number;
  id: string;
  owner: string;
  side: AuctionSide;
  amount: number;
  limitTick: number;
  status: AuctionOrderStatus;
  baseOut: number;
  quoteOut: number;
  baseRefund: number;
  quoteRefund: number;
};

type Clearing = {
  tick: number;
  matchedBase: number;
  bidBase: number;
  askBase: number;
  scannedTicks: number;
};

class EpochAuctionModel {
  private epoch = {
    id: 0,
    status: "idle" as "idle" | "active" | "closed",
    startSlot: 0,
    endSlot: 0,
    lowerTick: 0,
    upperTick: 0,
    tickStep: 0,
    maxOrders: 0,
    clearing: { tick: 0, matchedBase: 0, bidBase: 0, askBase: 0, scannedTicks: 0 } as Clearing
  };
  private readonly orders = new Map<string, AuctionOrder>();
  private readonly closedEpochs = new Map<number, Clearing>();
  private readonly books = new Map<number, AuctionOrder[]>();
  private readonly freeSlots: number[] = [];

  configureEpoch(
    id: number,
    startSlot: number,
    endSlot: number,
    lowerTick: number,
    upperTick: number,
    tickStep: number,
    maxOrders: number
  ): void {
    if (id <= this.epoch.id) throw new Error("stale epoch");
    if (this.epoch.status === "active") throw new Error("epoch active");
    if (startSlot < 0) throw new Error("invalid start slot");
    if (endSlot <= startSlot) throw new Error("invalid end slot");
    if (lowerTick <= 0) throw new Error("invalid lower tick");
    if (upperTick < lowerTick) throw new Error("invalid upper tick");
    if (tickStep <= 0) throw new Error("invalid tick step");
    if (maxOrders <= 0) throw new Error("invalid max orders");
    if ((upperTick - lowerTick) % tickStep !== 0) throw new Error("misaligned tick grid");
    if ((upperTick - lowerTick) / tickStep >= 64) throw new Error("too many ticks");
    if (maxOrders > 64) throw new Error("max orders too high");
    this.epoch = {
      id,
      status: "active",
      startSlot,
      endSlot,
      lowerTick,
      upperTick,
      tickStep,
      maxOrders,
      clearing: { tick: 0, matchedBase: 0, bidBase: 0, askBase: 0, scannedTicks: 0 }
    };
    this.books.set(id, []);
    this.freeSlots.length = 0;
  }

  submit(input: { id: string; owner: string; side: AuctionSide; amount: number; limitTick: number; slot: number }): void {
    if (this.epoch.status !== "active") throw new Error("epoch not active");
    if (input.side !== "bid" && input.side !== "ask") throw new Error("invalid side");
    if (input.amount <= 0) throw new Error("invalid amount");
    if (input.limitTick <= 0) throw new Error("invalid limit tick");
    if (input.limitTick < this.epoch.lowerTick || input.limitTick > this.epoch.upperTick
      || (input.limitTick - this.epoch.lowerTick) % this.epoch.tickStep !== 0) throw new Error("limit outside tick grid");
    if (this.orders.has(input.id)) throw new Error("order exists");
    const book = this.books.get(this.epoch.id)!;
    if (book.length - this.freeSlots.length >= this.epoch.maxOrders) throw new Error("epoch order cap");
    if (input.slot < this.epoch.startSlot) throw new Error("epoch not started");
    if (input.slot >= this.epoch.endSlot) throw new Error("epoch closed");

    const order: AuctionOrder = {
      epoch: this.epoch.id,
      id: input.id,
      owner: input.owner,
      side: input.side,
      amount: input.amount,
      limitTick: input.limitTick,
      status: "active",
      baseOut: 0,
      quoteOut: 0,
      baseRefund: 0,
      quoteRefund: 0
    };
    this.orders.set(input.id, order);
    book[this.freeSlots.pop() ?? book.length] = order;
  }

  cancel(orderId: string, owner: string): void {
    const order = this.mustOrder(orderId);
    if (order.owner !== owner) throw new Error("order owner mismatch");
    if (order.status !== "active") throw new Error("order not active");
    if (order.epoch !== this.epoch.id || this.epoch.status !== "active") throw new Error("epoch not active");
    order.status = "cancelled";
    this.freeSlots.push(this.books.get(order.epoch)!.indexOf(order));
    if (order.side === "bid") {
      order.quoteRefund = order.amount;
    } else {
      order.baseRefund = order.amount;
    }
  }

  close(slot: number): boolean {
    if (this.epoch.status !== "active") throw new Error("epoch not active");
    if (slot < this.epoch.endSlot) {
      return false;
    }
    this.epoch.clearing = this.computeClearing();
    this.closedEpochs.set(this.epoch.id, this.epoch.clearing);
    this.epoch.status = "closed";
    return true;
  }

  settle(orderId: string, owner: string): AuctionOrder {
    const order = this.mustOrder(orderId);
    const clearing = this.closedEpochs.get(order.epoch);
    if (!clearing) throw new Error("epoch not closed");
    if (order.owner !== owner) throw new Error("order owner mismatch");
    if (order.status !== "active") throw new Error("order settled");

    if (clearing.tick <= 0 || clearing.matchedBase <= 0 || !this.crosses(order, clearing.tick)) {
      if (order.side === "bid") {
        order.quoteRefund = order.amount;
      } else {
        order.baseRefund = order.amount;
      }
    } else {
      const lot = this.baseLot(clearing.tick);
      let prior = 0;
      for (const entry of this.books.get(order.epoch)!) {
        if (entry.id === order.id) break;
        if (entry.side === order.side && entry.status !== "cancelled"
          && this.crosses(entry, clearing.tick)) prior += this.baseCapacity(entry, clearing.tick, lot);
      }
      const total = order.side === "bid" ? clearing.bidBase : clearing.askBase;
      const matchedLots = clearing.matchedBase / lot;
      const filledPrefix = (capacity: number) => Math.floor(capacity * matchedLots / total) * lot;
      const before = filledPrefix(prior);
      const after = filledPrefix(prior + this.baseCapacity(order, clearing.tick, lot));
      order.baseOut = after - before;
      const quote = this.quoteForBase(after, clearing.tick) - this.quoteForBase(before, clearing.tick);
      if (order.side === "bid") {
        order.quoteRefund = order.amount - quote;
      } else {
        order.quoteOut = quote;
        order.baseRefund = order.amount - order.baseOut;
      }
    }

    order.status = "settled";
    return { ...order };
  }

  clearing(): Clearing {
    return { ...this.epoch.clearing };
  }

  order(orderId: string): AuctionOrder {
    return { ...this.mustOrder(orderId) };
  }

  private computeClearing(): Clearing {
    let first = this.epoch.lowerTick;
    let last = first;
    let bestVolume = -1;
    let bestImbalance = Infinity;
    let scannedTicks = 0;
    for (let tick = this.epoch.lowerTick; tick <= this.epoch.upperTick; tick += this.epoch.tickStep) {
      const totals = this.totalsAtTick(tick);
      const imbalance = Math.abs(totals.bidBase - totals.askBase);
      if (totals.matchedBase > bestVolume || (totals.matchedBase === bestVolume && imbalance < bestImbalance)) {
        first = last = tick;
        bestVolume = totals.matchedBase;
        bestImbalance = imbalance;
      } else if (totals.matchedBase === bestVolume && imbalance === bestImbalance) {
        last = tick;
      }
      scannedTicks++;
    }
    if (bestVolume === 0) return { tick: 0, bidBase: 0, askBase: 0, matchedBase: 0, scannedTicks };
    // Different lot sizes can leave a worse tick between two tied winners.
    const midpoint = first + Math.floor((last - first) / this.epoch.tickStep / 2) * this.epoch.tickStep;
    const totals = this.totalsAtTick(midpoint);
    if (totals.matchedBase === bestVolume && Math.abs(totals.bidBase - totals.askBase) === bestImbalance) {
      return { tick: midpoint, ...totals, scannedTicks };
    }
    return { tick: first, ...this.totalsAtTick(first), scannedTicks };
  }

  private totalsAtTick(tick: number): { bidBase: number; askBase: number; matchedBase: number } {
    const lot = this.baseLot(tick);
    let bidBase = 0;
    let askBase = 0;
    for (const order of this.books.get(this.epoch.id)!) {
      if (order.status !== "active") continue;
      if (!this.crosses(order, tick)) continue;
      const capacity = this.baseCapacity(order, tick, lot);
      if (order.side === "bid") bidBase += capacity;
      else askBase += capacity;
    }
    return { bidBase, askBase, matchedBase: Math.min(bidBase, askBase) };
  }

  private crosses(order: AuctionOrder, tick: number): boolean {
    return order.side === "bid" ? order.limitTick >= tick : order.limitTick <= tick;
  }

  private baseLot(tick: number): number {
    return Math.ceil(1_000_000 / tick);
  }

  private baseCapacity(order: AuctionOrder, tick: number, lot: number): number {
    const base = order.side === "bid" ? Math.floor(order.amount * 1_000_000 / tick) : order.amount;
    return Math.floor(base / lot) * lot;
  }

  private quoteForBase(baseAmount: number, tick: number): number {
    return Math.floor((baseAmount * tick) / 1_000_000);
  }

  private mustOrder(orderId: string): AuctionOrder {
    const order = this.orders.get(orderId);
    if (!order) throw new Error("order missing");
    return order;
  }
}

type TwammOrder = {
  id: string;
  owner: string;
  remaining: number;
  slice: number;
  executedIn: number;
  executedOut: number;
  claimedOut: number;
  minTotalOut: number;
  intervalSlots: number;
  nextSlot: number;
  suspect: boolean;
  skips: number;
  inputIsBase: number;
  status: "active" | "complete" | "cancelled";
};

class TwammModel {
  private readonly orders = new Map<string, TwammOrder>();
  private readonly slots: (TwammOrder | undefined)[] = new Array(64);
  private scanCursor = 0;

  constructor(private cadenceSlots: number, private maxOrdersPerTick: number, private enabled: boolean) {
    this.configure(cadenceSlots, maxOrdersPerTick, enabled);
  }

  configure(cadenceSlots: number, maxOrdersPerTick: number, enabled: boolean): void {
    if (cadenceSlots <= 0) throw new Error("invalid cadence");
    if (maxOrdersPerTick <= 0) throw new Error("invalid max orders");
    if (maxOrdersPerTick > this.slots.length) throw new Error("max orders too high");
    this.cadenceSlots = cadenceSlots;
    this.maxOrdersPerTick = maxOrdersPerTick;
    this.enabled = enabled;
  }

  schedule(input: {
    id: string;
    owner: string;
    inputIsBase: number;
    totalIn: number;
    sliceIn: number;
    minTotalOut: number;
    intervalSlots: number;
    startSlot: number;
  }): void {
    if (!this.enabled) throw new Error("twamm disabled");
    if (this.orders.has(input.id)) throw new Error("twamm order exists");
    if (input.inputIsBase !== 0 && input.inputIsBase !== 1) throw new Error("invalid direction");
    if (input.totalIn <= 0) throw new Error("invalid total in");
    if (input.sliceIn <= 0 || input.sliceIn > input.totalIn) throw new Error("invalid slice in");
    if (input.minTotalOut < 0) throw new Error("invalid min total out");
    if (input.intervalSlots <= 0) throw new Error("invalid interval");
    if (input.startSlot < 0) throw new Error("invalid start slot");
    const index = this.slots.findIndex(order => order?.status !== "active");
    if (index < 0) throw new Error("twamm order cap");
    const order: TwammOrder = {
      id: input.id,
      owner: input.owner,
      inputIsBase: input.inputIsBase,
      remaining: input.totalIn,
      slice: input.sliceIn,
      executedIn: 0,
      executedOut: 0,
      claimedOut: 0,
      minTotalOut: input.minTotalOut,
      intervalSlots: input.intervalSlots,
      nextSlot: input.startSlot,
      suspect: false,
      skips: 0,
      status: "active"
    };
    this.orders.set(input.id, order);
    this.slots[index] = order;
  }

  tick(slot: number, lastTickSlot: number, fillBps = 9_700): { scanned: number; processed: number } {
    if (!this.enabled) return { scanned: 0, processed: 0 };
    const due = lastTickSlot + this.cadenceSlots;
    if (slot < due) return { scanned: 0, processed: 0 };

    let scanned = 0;
    let processed = 0;
    const first = this.scanCursor;
    for (let offset = 0; offset < this.slots.length && scanned < this.maxOrdersPerTick; offset++) {
      const index = (first + offset) % this.slots.length;
      const order = this.slots[index];
      if (!order || order.status !== "active" || order.nextSlot > due) continue;
      const alone = order.suspect;
      if (alone && scanned > 0) break;
      scanned += 1;
      this.scanCursor = (index + 1) % this.slots.length;
      if (slot > due) {
        order.suspect = true;
        order.skips++;
      } else if (this.executeOrder(order, slot, fillBps)) {
        processed += 1;
      }
      if (alone) break;
    }
    return { scanned, processed };
  }

  cancel(orderId: string, owner: string): number {
    const order = this.mustOrder(orderId);
    if (order.owner !== owner) throw new Error("twamm owner mismatch");
    if (order.status !== "active") throw new Error("twamm not active");
    const refund = order.remaining;
    order.remaining = 0;
    order.status = "cancelled";
    return refund;
  }

  claim(orderId: string, owner: string): number {
    const order = this.mustOrder(orderId);
    if (order.owner !== owner) throw new Error("twamm owner mismatch");
    if (order.status !== "complete" && order.status !== "cancelled") throw new Error("twamm not claimable");
    const claimable = order.executedOut - order.claimedOut;
    if (claimable <= 0) throw new Error("nothing claimable");
    order.claimedOut += claimable;
    return claimable;
  }

  order(orderId: string): TwammOrder {
    return { ...this.mustOrder(orderId) };
  }

  private executeOrder(order: TwammOrder, slot: number, fillBps: number): boolean {
    const amountIn = Math.min(order.remaining, order.slice);
    const total = order.executedIn + order.remaining;
    const quote = Math.floor((amountIn * fillBps) / 10_000);
    // Compare the whole-unit quote to the unrounded proportional minimum.
    order.suspect = false;
    if (quote * total < order.minTotalOut * amountIn
      || (amountIn === order.remaining && order.executedOut + quote < order.minTotalOut)) {
      order.skips++;
      return false;
    }
    order.skips = 0;
    order.remaining -= amountIn;
    order.executedIn += amountIn;
    order.executedOut += quote;
    order.nextSlot = slot + order.intervalSlots;
    if (order.remaining === 0) {
      order.status = "complete";
    }
    return true;
  }

  private mustOrder(orderId: string): TwammOrder {
    const order = this.orders.get(orderId);
    if (!order) throw new Error("twamm order missing");
    return order;
  }
}

type EscrowStatus = "open" | "accepted" | "cancelled" | "expired_refunded";

class ConditionalEscrowModel {
  private readonly escrows = new Map<string, {
    maker: string;
    taker: string;
    amount: number;
    expirySlot: number;
    conditionCode: number;
    status: EscrowStatus;
  }>();

  constructor(private readonly contractAccount = "escrow-contract") {}

  open(input: { id: string; maker: string; taker: string; amount: number; expirySlot: number; conditionCode: number }): void {
    if (this.escrows.has(input.id)) throw new Error("escrow exists");
    if (input.amount <= 0) throw new Error("invalid amount");
    if (input.expirySlot < 0) throw new Error("invalid expiry");
    if (input.conditionCode <= 0) throw new Error("invalid condition");
    this.escrows.set(input.id, { ...input, status: "open" });
  }

  accept(id: string, actor: string, conditionCode: number, slot: number): number {
    const escrow = this.mustEscrow(id);
    if (escrow.status !== "open") throw new Error("escrow not open");
    if (escrow.conditionCode !== conditionCode) throw new Error("condition mismatch");
    if (escrow.expirySlot > 0 && slot > escrow.expirySlot) throw new Error("escrow expired");
    if (actor !== escrow.taker && actor !== this.contractAccount) throw new Error("taker mismatch");
    escrow.status = "accepted";
    return escrow.amount;
  }

  executeTrigger(args: Record<string, unknown>, actor: string, slot: number): number {
    if (typeof args.escrow_id !== "string") throw new Error("escrow_id missing");
    if (!Number.isInteger(args.condition_code)) throw new Error("condition_code missing");
    return this.accept(args.escrow_id, actor, Number(args.condition_code), slot);
  }

  cancel(id: string, actor: string): number {
    const escrow = this.mustEscrow(id);
    if (escrow.maker !== actor) throw new Error("maker mismatch");
    if (escrow.status !== "open") throw new Error("escrow not open");
    escrow.status = "cancelled";
    return escrow.amount;
  }

  refundExpired(id: string, slot: number): number {
    const escrow = this.mustEscrow(id);
    if (escrow.status !== "open") throw new Error("escrow not open");
    if (escrow.expirySlot <= 0) throw new Error("no expiry");
    if (slot <= escrow.expirySlot) throw new Error("escrow live");
    escrow.status = "expired_refunded";
    return escrow.amount;
  }

  status(id: string): EscrowStatus {
    return this.mustEscrow(id).status;
  }

  private mustEscrow(id: string) {
    const escrow = this.escrows.get(id);
    if (!escrow) throw new Error("escrow missing");
    return escrow;
  }
}

function runLifecycleTick<T extends { status: string }>(
  items: T[],
  config: { enabled: boolean; currentSlot: number; nextSlot: number; maxItems: number; cursor: number },
  mutate: (item: T) => boolean
): { processed: number; cursor: number; nextSlot: number } {
  if (!config.enabled || config.currentSlot < config.nextSlot) {
    return { processed: 0, cursor: config.cursor, nextSlot: config.nextSlot };
  }
  let processed = 0;
  let cursor = config.cursor;
  while (processed < config.maxItems && cursor < items.length) {
    if (mutate(items[cursor])) {
      processed += 1;
    }
    cursor += 1;
  }
  return {
    processed,
    cursor: cursor >= items.length ? 0 : cursor,
    nextSlot: config.currentSlot + 4
  };
}

type GovernorBin = { id: number; base: bigint; quote: bigint };

type GovernorPool = {
  feePips: number;
  activeBin: number;
  bins: readonly GovernorBin[];
  // Reserves and minimums use the same fixed-point units as their native asset atom.
  minBase: bigint;
  baseAtom: bigint;
  minQuote: bigint;
  quoteAtom: bigint;
};

type RangeGovernor = {
  enabled: boolean;
  maxFeePips: number;
  targetActiveBin: number;
  maxActiveBinDrift: number;
  cadenceSlots: number;
  nextSlot: number;
  lastSlot: number;
  lastAction: number;
};

function applyRangeGovernor(pool: GovernorPool, governor: RangeGovernor, currentSlot: number): number {
  if (governor.maxFeePips < 0 || governor.maxFeePips >= 1_000_000) throw new Error("invalid max fee");
  if (governor.maxActiveBinDrift < 0) throw new Error("invalid drift");
  if (!governor.enabled || currentSlot < governor.nextSlot) return 0;
  let actions = 0;
  if (pool.feePips > governor.maxFeePips) {
    pool.feePips = governor.maxFeePips;
    actions = 1;
  }
  const active = pool.activeBin;
  const target = governor.targetActiveBin;
  if (governor.maxActiveBinDrift > 0 && Math.abs(active - target) > governor.maxActiveBinDrift) {
    const indexed = pool.bins.some(bin => bin.id === target);
    // A floored reserve is executable once at least one whole native atom exceeds the minimum.
    const inventoryBlocksMove = pool.bins.some(bin => target < active
      ? target < bin.id && bin.id <= active && bin.quote >= pool.minQuote + pool.quoteAtom
      : active <= bin.id && bin.id < target && bin.base >= pool.minBase + pool.baseAtom);
    if (indexed && !inventoryBlocksMove) {
      pool.activeBin = target;
      actions += 2;
    } else {
      actions += 4;
    }
  }
  governor.lastAction = actions;
  governor.lastSlot = currentSlot;
  governor.nextSlot = currentSlot + governor.cadenceSlots;
  return actions;
}

describe("Trigger-native suite simulations", () => {
  test("epoch auction clears uniformly, prorates at the clearing tick, refunds no-cross orders, and rejects replay settlement", () => {
    const auction = new EpochAuctionModel();
    auction.configureEpoch(1, 0, 10, 900_000, 1_100_000, 100_000, 6);
    auction.submit({ id: "bid-a", owner: "alice", side: "bid", amount: 1_000, limitTick: 1_000_000, slot: 2 });
    auction.submit({ id: "bid-b", owner: "bob", side: "bid", amount: 1_000, limitTick: 1_000_000, slot: 2 });
    auction.submit({ id: "ask-a", owner: "carol", side: "ask", amount: 1_500, limitTick: 1_000_000, slot: 2 });
    auction.submit({ id: "ask-too-high", owner: "dave", side: "ask", amount: 500, limitTick: 1_100_000, slot: 2 });
    auction.submit({ id: "cancel-me", owner: "erin", side: "bid", amount: 2_000, limitTick: 1_100_000, slot: 2 });
    auction.cancel("cancel-me", "erin");

    expect(auction.close(9)).toBe(false);
    expect(() => auction.settle("bid-a", "alice")).toThrow("epoch not closed");
    expect(auction.close(10)).toBe(true);
    expect(auction.clearing()).toMatchObject({ tick: 1_000_000, matchedBase: 1_500, bidBase: 2_000, askBase: 1_500 });

    expect(auction.settle("bid-a", "alice")).toMatchObject({ baseOut: 750, quoteRefund: 250, status: "settled" });
    expect(auction.settle("bid-b", "bob")).toMatchObject({ baseOut: 750, quoteRefund: 250, status: "settled" });
    expect(auction.settle("ask-a", "carol")).toMatchObject({ quoteOut: 1_500, baseRefund: 0, status: "settled" });
    expect(auction.settle("ask-too-high", "dave")).toMatchObject({ quoteOut: 0, baseRefund: 500, status: "settled" });
    expect(() => auction.settle("bid-a", "alice")).toThrow("order settled");
    expect(() => auction.cancel("ask-a", "carol")).toThrow("order not active");
  });

  test("rounded auction fills conserve both assets when orders settle in reverse after rollover", () => {
    const auction = new EpochAuctionModel();
    auction.configureEpoch(1, 0, 2, 1_500_000, 1_500_000, 1, 4);
    for (const id of ["a", "b", "c"]) {
      auction.submit({ id, owner: id, side: "bid", amount: 2, limitTick: 1_500_000, slot: 1 });
    }
    auction.submit({ id: "ask", owner: "seller", side: "ask", amount: 2, limitTick: 1_500_000, slot: 1 });
    auction.close(2);
    auction.configureEpoch(2, 2, 4, 1_500_000, 1_500_000, 1, 4);
    const ask = auction.settle("ask", "seller");
    const bids = ["c", "b", "a"].map(id => auction.settle(id, id));
    expect(bids.map(bid => bid.baseOut)).toEqual([1, 1, 0]);
    expect(bids.reduce((sum, bid) => sum + bid.amount - bid.quoteRefund, 0)).toBe(ask.quoteOut);
    expect(ask.quoteOut).toBe(3);
  });

  test("auction refunds sub-lot asks separately while filling the payable part of a larger ask", () => {
    const auction = new EpochAuctionModel();
    auction.configureEpoch(1, 0, 2, 500_000, 500_000, 1, 4);
    auction.submit({ id: "bid", owner: "buyer", side: "bid", amount: 2, limitTick: 500_000, slot: 1 });
    for (const id of ["a", "b", "c"]) {
      auction.submit({ id, owner: id, side: "ask", amount: id === "c" ? 3 : 1, limitTick: 500_000, slot: 1 });
    }
    auction.close(2);
    expect(auction.clearing()).toMatchObject({ matchedBase: 2, bidBase: 4, askBase: 2 });
    expect(auction.settle("c", "c")).toMatchObject({ quoteOut: 1, baseRefund: 1 });
    expect(auction.settle("bid", "buyer")).toMatchObject({ baseOut: 2, quoteRefund: 1 });
    for (const id of ["a", "b"]) {
      expect(auction.settle(id, id)).toMatchObject({ quoteOut: 0, baseRefund: 1 });
    }
  });

  test("auction allocates by reused slot after cancellation and preserves that order across epochs", () => {
    const auction = new EpochAuctionModel();
    auction.configureEpoch(1, 0, 2, 500_000, 500_000, 1, 3);
    const bid = (id: string) => auction.submit({ id, owner: id, side: "bid", amount: 1, limitTick: 500_000, slot: 1 });
    bid("cancelled");
    bid("second");
    auction.submit({ id: "ask", owner: "seller", side: "ask", amount: 2, limitTick: 500_000, slot: 1 });
    auction.cancel("cancelled", "cancelled");
    bid("replacement");
    auction.close(2);
    auction.configureEpoch(2, 2, 4, 500_000, 500_000, 1, 3);
    // The replacement occupies the first slot. The second bid completes the cumulative lot.
    expect(auction.settle("second", "second")).toMatchObject({ baseOut: 2, quoteRefund: 0 });
    expect(auction.settle("replacement", "replacement")).toMatchObject({ baseOut: 0, quoteRefund: 1 });
    expect(auction.settle("ask", "seller")).toMatchObject({ quoteOut: 1, baseRefund: 0 });
  });

  test("auction apportions a single payable lot between two bids without granting free base", () => {
    const auction = new EpochAuctionModel();
    auction.configureEpoch(1, 0, 2, 500_000, 500_000, 1, 3);
    for (const id of ["a", "b"]) {
      auction.submit({ id, owner: id, side: "bid", amount: 1, limitTick: 500_000, slot: 1 });
    }
    auction.submit({ id: "ask", owner: "seller", side: "ask", amount: 2, limitTick: 500_000, slot: 1 });
    auction.close(2);
    expect(auction.settle("b", "b")).toMatchObject({ baseOut: 2, quoteRefund: 0 });
    expect(auction.settle("a", "a")).toMatchObject({ baseOut: 0, quoteRefund: 1 });
    expect(auction.settle("ask", "seller")).toMatchObject({ quoteOut: 1, baseRefund: 0 });
  });

  test("auction refunds all crossed orders when neither bid can pay for a whole lot", () => {
    const auction = new EpochAuctionModel();
    auction.configureEpoch(1, 0, 2, 600_000, 600_000, 1, 3);
    for (const id of ["a", "b"]) {
      auction.submit({ id, owner: id, side: "bid", amount: 1, limitTick: 600_000, slot: 1 });
    }
    auction.submit({ id: "ask", owner: "seller", side: "ask", amount: 2, limitTick: 600_000, slot: 1 });
    auction.close(2);
    expect(auction.clearing()).toEqual({ tick: 0, matchedBase: 0, bidBase: 0, askBase: 0, scannedTicks: 1 });
    expect(auction.settle("ask", "seller")).toMatchObject({ quoteOut: 0, baseRefund: 2 });
    for (const id of ["a", "b"]) {
      expect(auction.settle(id, id)).toMatchObject({ baseOut: 0, quoteRefund: 1 });
    }
  });

  test("auction skips the higher raw volume at a tick where neither ask can earn quote", () => {
    const auction = new EpochAuctionModel();
    auction.configureEpoch(1, 0, 2, 400_000, 600_000, 200_000, 3);
    auction.submit({ id: "bid", owner: "buyer", side: "bid", amount: 2, limitTick: 600_000, slot: 1 });
    for (const id of ["a", "b"]) {
      auction.submit({ id, owner: id, side: "ask", amount: 2, limitTick: 400_000, slot: 1 });
    }
    auction.close(2);
    expect(auction.clearing()).toMatchObject({ tick: 600_000, matchedBase: 2, bidBase: 2, askBase: 4 });
    expect(auction.settle("a", "a")).toMatchObject({ quoteOut: 0, baseRefund: 2 });
    expect(auction.settle("b", "b")).toMatchObject({ quoteOut: 1, baseRefund: 0 });
    expect(auction.settle("bid", "buyer")).toMatchObject({ baseOut: 2, quoteRefund: 1 });
  });

  test.each([
    { lower: 130_000, step: 60_000, bid: 2, ask: 8, expected: 130_000, reason: "lower volume" },
    { lower: 800_000, step: 200_000, bid: 3, ask: 2, expected: 800_000, reason: "higher imbalance" },
    { lower: 600_000, step: 100_000, bid: 2, ask: 2, expected: 700_000, reason: "a true tie" },
  ])("auction checks the midpoint for $reason before choosing between tied ticks", ({ lower, step, bid, ask, expected }) => {
    const auction = new EpochAuctionModel();
    const upper = lower + 2 * step;
    auction.configureEpoch(1, 0, 2, lower, upper, step, 2);
    auction.submit({ id: "bid", owner: "buyer", side: "bid", amount: bid, limitTick: upper, slot: 1 });
    auction.submit({ id: "ask", owner: "seller", side: "ask", amount: ask, limitTick: lower, slot: 1 });
    auction.close(2);
    expect(auction.clearing()).toEqual({ tick: expected, matchedBase: ask, bidBase: ask, askBase: ask, scannedTicks: 3 });
  });

  test("epoch auction rejects invalid config, duplicate orders, wrong owners, slot abuse, and order-cap abuse", () => {
    const auction = new EpochAuctionModel();
    expect(() => auction.configureEpoch(1, 5, 5, 1, 2, 1, 1)).toThrow("invalid end slot");
    expect(() => auction.configureEpoch(1, 0, 5, 0, 2, 1, 1)).toThrow("invalid lower tick");
    expect(() => auction.configureEpoch(1, 0, 5, 1, 2, 0, 1)).toThrow("invalid tick step");
    expect(() => auction.configureEpoch(1, 0, 5, 1, 2, 1, 65)).toThrow("max orders too high");

    auction.configureEpoch(1, 5, 8, 900_000, 1_100_000, 100_000, 1);
    expect(() => auction.configureEpoch(1, 5, 8, 900_000, 1_100_000, 100_000, 1)).toThrow("stale epoch");
    expect(() => auction.submit({ id: "too-early", owner: "alice", side: "bid", amount: 1, limitTick: 1_000_000, slot: 4 })).toThrow("epoch not started");
    expect(() => auction.submit({ id: "bad-side", owner: "alice", side: "bad" as AuctionSide, amount: 1, limitTick: 1_000_000, slot: 5 })).toThrow("invalid side");
    expect(() => auction.submit({ id: "zero", owner: "alice", side: "bid", amount: 0, limitTick: 1_000_000, slot: 5 })).toThrow("invalid amount");
    auction.submit({ id: "live", owner: "alice", side: "bid", amount: 1_000, limitTick: 1_000_000, slot: 5 });
    expect(() => auction.submit({ id: "live", owner: "alice", side: "bid", amount: 1_000, limitTick: 1_000_000, slot: 5 })).toThrow("order exists");
    expect(() => auction.submit({ id: "over-cap", owner: "bob", side: "ask", amount: 10, limitTick: 1_000_000, slot: 5 })).toThrow("epoch order cap");
    expect(() => auction.cancel("live", "mallory")).toThrow("order owner mismatch");
    auction.close(8);
    expect(() => auction.submit({ id: "late", owner: "alice", side: "bid", amount: 1, limitTick: 1, slot: 8 })).toThrow("epoch not active");
  });

  test("epoch auction price scan is bounded and no-cross settlement fully refunds both sides", () => {
    const auction = new EpochAuctionModel();
    expect(() => auction.configureEpoch(1, 0, 10, 1, 65, 1, 4)).toThrow("too many ticks");
    auction.configureEpoch(1, 0, 10, 1, 64, 1, 4);
    auction.submit({ id: "late-bid", owner: "alice", side: "bid", amount: 200, limitTick: 1, slot: 1 });
    auction.submit({ id: "late-ask", owner: "bob", side: "ask", amount: 1, limitTick: 64, slot: 1 });
    auction.close(10);

    expect(auction.clearing()).toMatchObject({ tick: 0, matchedBase: 0, scannedTicks: 64 });
    expect(auction.settle("late-bid", "alice")).toMatchObject({ baseOut: 0, quoteRefund: 200 });
    expect(auction.settle("late-ask", "bob")).toMatchObject({ quoteOut: 0, baseRefund: 1 });
  });

  test("TWAMM trigger scans and executes bounded work while enforcing each slice minimum", () => {
    const twamm = new TwammModel(2, 2, true);
    twamm.schedule({ id: "a", owner: "alice", inputIsBase: 1, totalIn: 90, sliceIn: 30, minTotalOut: 84, intervalSlots: 2, startSlot: 10 });
    twamm.schedule({ id: "b", owner: "bob", inputIsBase: 1, totalIn: 60, sliceIn: 30, minTotalOut: 56, intervalSlots: 2, startSlot: 10 });
    twamm.schedule({ id: "c", owner: "carol", inputIsBase: 1, totalIn: 60, sliceIn: 30, minTotalOut: 56, intervalSlots: 2, startSlot: 10 });

    expect(twamm.tick(9, 8)).toEqual({ scanned: 0, processed: 0 });
    expect(twamm.tick(10, 8)).toEqual({ scanned: 2, processed: 2 });
    expect(twamm.order("a")).toMatchObject({ remaining: 60, executedIn: 30, executedOut: 29 });
    expect(twamm.order("c")).toMatchObject({ remaining: 60, executedIn: 0 });
    expect(twamm.tick(11, 10)).toEqual({ scanned: 0, processed: 0 });
    expect(twamm.tick(12, 10)).toEqual({ scanned: 2, processed: 2 });
    expect(twamm.order("c")).toMatchObject({ remaining: 30, executedOut: 29 });

    twamm.tick(14, 12);
    twamm.tick(16, 14);
    expect(twamm.claim("a", "alice")).toBe(87);
    expect(() => twamm.claim("a", "alice")).toThrow("nothing claimable");
  });

  test("TWAMM rejects adversarial schedules, wrong owners, premature claims, disabled ticks, and min-out failures", () => {
    const twamm = new TwammModel(1, 2, true);
    expect(() => twamm.schedule({ id: "bad-dir", owner: "alice", inputIsBase: 2, totalIn: 1, sliceIn: 1, minTotalOut: 0, intervalSlots: 1, startSlot: 0 })).toThrow("invalid direction");
    expect(() => twamm.schedule({ id: "dust", owner: "alice", inputIsBase: 1, totalIn: 1, sliceIn: 0, minTotalOut: 0, intervalSlots: 1, startSlot: 0 })).toThrow("invalid slice in");
    twamm.schedule({ id: "slow", owner: "alice", inputIsBase: 1, totalIn: 100, sliceIn: 50, minTotalOut: 120, intervalSlots: 1, startSlot: 1 });
    expect(() => twamm.schedule({ id: "slow", owner: "alice", inputIsBase: 1, totalIn: 1, sliceIn: 1, minTotalOut: 0, intervalSlots: 1, startSlot: 1 })).toThrow("twamm order exists");
    expect(() => twamm.claim("slow", "alice")).toThrow("twamm not claimable");
    expect(() => twamm.cancel("slow", "mallory")).toThrow("twamm owner mismatch");
    twamm.configure(1, 2, false);
    expect(twamm.tick(1, 0)).toEqual({ scanned: 0, processed: 0 });
    twamm.configure(1, 2, true);
    expect(twamm.tick(1, 0, 8_000)).toEqual({ scanned: 1, processed: 0 });
    expect(twamm.order("slow")).toMatchObject({ status: "active", remaining: 100, executedOut: 0, nextSlot: 1, skips: 1 });
    expect(twamm.tick(2, 1, 12_000)).toEqual({ scanned: 1, processed: 1 });
    expect(twamm.order("slow")).toMatchObject({ remaining: 50, executedOut: 60, skips: 0 });
    expect(twamm.cancel("slow", "alice")).toBe(50);
    expect(twamm.claim("slow", "alice")).toBe(60);
  });

  test("TWAMM recovery counts only orders due at the missed tick and retries a suspect alone", () => {
    const twamm = new TwammModel(1, 2, true);
    const terms = { owner: "alice", inputIsBase: 1, totalIn: 30, sliceIn: 10, minTotalOut: 30, intervalSlots: 1 };
    twamm.schedule({ ...terms, id: "late", startSlot: 12 });
    twamm.schedule({ ...terms, id: "failed", startSlot: 11 });
    expect(twamm.tick(12, 10)).toEqual({ scanned: 1, processed: 0 });
    expect(twamm.order("late")).toMatchObject({ suspect: false, skips: 0, remaining: 30 });
    expect(twamm.order("failed")).toMatchObject({ suspect: true, skips: 1, remaining: 30 });
    expect(twamm.tick(13, 12, 10_000)).toEqual({ scanned: 1, processed: 1 });
    expect(twamm.order("late").remaining).toBe(20);
    expect(twamm.tick(14, 13, 10_000)).toEqual({ scanned: 1, processed: 1 });
    expect(twamm.order("failed")).toMatchObject({ suspect: false, skips: 0, remaining: 20 });
  });

  test("TWAMM leaves a final slice in escrow when the quote is below its proportional minimum", () => {
    const twamm = new TwammModel(1, 1, true);
    twamm.schedule({ id: "a", owner: "alice", inputIsBase: 1, totalIn: 30, sliceIn: 20, minTotalOut: 31, intervalSlots: 1, startSlot: 1 });
    twamm.tick(1, 0, 11_000);
    // The first fill beat its minimum. The final ten still require at least 10 1/3.
    expect(twamm.tick(2, 1, 10_000).processed).toBe(0);
    expect(twamm.order("a")).toMatchObject({ remaining: 10, executedOut: 22, nextSlot: 2 });
    expect(twamm.tick(3, 2, 11_000).processed).toBe(1);
    expect(twamm.claim("a", "alice")).toBe(33);
  });

  test("product lifecycle ticks are disabled/not-due safe, bounded by max_items_per_tick, and skip finalized state", () => {
    const options = [
      { status: "active", expiry: 10 },
      { status: "closed", expiry: 5 },
      { status: "active", expiry: 12 },
      { status: "active", expiry: 30 }
    ];
    const disabled = runLifecycleTick(options, { enabled: false, currentSlot: 20, nextSlot: 10, maxItems: 2, cursor: 0 }, (item) => {
      if (item.status === "active" && 20 >= item.expiry) {
        item.status = "closed";
        return true;
      }
      return false;
    });
    expect(disabled.processed).toBe(0);
    expect(options.map((entry) => entry.status)).toEqual(["active", "closed", "active", "active"]);

    const due = runLifecycleTick(options, { enabled: true, currentSlot: 20, nextSlot: 10, maxItems: 2, cursor: 0 }, (item) => {
      if (item.status === "active" && 20 >= item.expiry) {
        item.status = "closed";
        return true;
      }
      return false;
    });
    expect(due).toMatchObject({ processed: 2, cursor: 3, nextSlot: 24 });
    expect(options.map((entry) => entry.status)).toEqual(["closed", "closed", "closed", "active"]);

    const launchpadSales = [
      { status: "live", endSlot: 10, seedCustodied: true, activation: "none" },
      { status: "live", endSlot: 10, seedCustodied: false, activation: "none" }
    ];
    runLifecycleTick(launchpadSales, { enabled: true, currentSlot: 20, nextSlot: 1, maxItems: 2, cursor: 0 }, (sale) => {
      if (sale.status !== "live" || 20 < sale.endSlot) return false;
      sale.status = "closed";
      sale.activation = sale.seedCustodied ? "seeded" : "pending";
      return true;
    });
    expect(launchpadSales.map((sale) => sale.activation)).toEqual(["seeded", "pending"]);
  });

  test("conditional escrow public and by-call paths reject replay, wrong takers, bad args, bad conditions, and expired accepts", () => {
    const escrow = new ConditionalEscrowModel();
    escrow.open({ id: "escrow-1", maker: "alice", taker: "bob", amount: 100, expirySlot: 50, conditionCode: 7 });
    expect(() => escrow.accept("escrow-1", "mallory", 7, 20)).toThrow("taker mismatch");
    expect(() => escrow.accept("escrow-1", "bob", 8, 20)).toThrow("condition mismatch");
    expect(escrow.accept("escrow-1", "bob", 7, 20)).toBe(100);
    expect(escrow.status("escrow-1")).toBe("accepted");
    expect(() => escrow.accept("escrow-1", "bob", 7, 21)).toThrow("escrow not open");
    expect(() => escrow.cancel("escrow-1", "alice")).toThrow("escrow not open");
    expect(() => escrow.refundExpired("escrow-1", 60)).toThrow("escrow not open");

    escrow.open({ id: "triggered", maker: "alice", taker: "carol", amount: 75, expirySlot: 50, conditionCode: 9 });
    expect(() => escrow.executeTrigger({}, "escrow-contract", 20)).toThrow("escrow_id missing");
    expect(() => escrow.executeTrigger({ escrow_id: "triggered" }, "escrow-contract", 20)).toThrow("condition_code missing");
    expect(escrow.executeTrigger({ escrow_id: "triggered", condition_code: 9 }, "escrow-contract", 20)).toBe(75);
    expect(() => escrow.executeTrigger({ escrow_id: "triggered", condition_code: 9 }, "escrow-contract", 21)).toThrow("escrow not open");

    escrow.open({ id: "expired", maker: "alice", taker: "bob", amount: 20, expirySlot: 10, conditionCode: 1 });
    expect(() => escrow.accept("expired", "bob", 1, 11)).toThrow("escrow expired");
    expect(escrow.refundExpired("expired", 11)).toBe(20);
    expect(() => escrow.cancel("expired", "alice")).toThrow("escrow not open");
  });

  describe("range governor", () => {
    const target = 0;
    const governor = () => ({
      enabled: true, maxFeePips: 2_500, targetActiveBin: target, maxActiveBinDrift: 2,
      cadenceSlots: 4, nextSlot: 10, lastSlot: 0, lastAction: 0,
    });
    const poolFor = (activeBin: number, bins: GovernorBin[]): GovernorPool => ({
      activeBin, bins, feePips: 3_000,
      minBase: 2n, baseAtom: 10n, minQuote: 3n, quoteAtom: 100n,
    });

    test.each([
      { active: 5, obstruction: 5, base: 0n, quote: 103n },
      { active: 5, obstruction: 2, base: 0n, quote: 103n },
      { active: -5, obstruction: -5, base: 12n, quote: 0n },
      { active: -5, obstruction: -2, base: 12n, quote: 0n },
    ])("blocks moving from $active across executable inventory at $obstruction", ({ active, obstruction, base, quote }) => {
      const targetBin = { id: target, base: active < 0 ? 1_000n : 0n, quote: active > 0 ? 1_000n : 0n };
      const pool = poolFor(active, [targetBin, { id: obstruction, base, quote }]);
      const before = pool.bins.map(bin => ({ ...bin }));
      const config = governor();
      expect(applyRangeGovernor(pool, config, 10)).toBe(5);
      expect(pool).toMatchObject({ activeBin: active, feePips: 2_500, bins: before });
      expect(config).toMatchObject({ lastSlot: 10, lastAction: 5, nextSlot: 14 });
      expect(applyRangeGovernor(pool, config, 14)).toBe(4);
      expect(pool.bins).toEqual(before);
    });

    test.each([
      { active: 5, targetBase: 0n, targetQuote: 1_000n },
      { active: -5, targetBase: 1_000n, targetQuote: 0n },
      { active: 5, targetBase: 0n, targetQuote: 0n },
    ])("moves from $active through sub-atom dust to an indexed ($targetBase, $targetQuote) target", ({ active, targetBase, targetQuote }) => {
      const pool = poolFor(active, [
        { id: target, base: targetBase, quote: targetQuote },
        { id: active, base: active > 0 ? 1_000n : 11n, quote: active < 0 ? 1_000n : 102n },
        { id: active > 0 ? 2 : -2, base: 11n, quote: 102n },
        { id: active > 0 ? -8 : 8, base: active < 0 ? 1_000n : 0n, quote: active > 0 ? 1_000n : 0n },
      ]);
      const before = pool.bins.map(bin => ({ ...bin }));
      const config = governor();
      expect(applyRangeGovernor(pool, config, 10)).toBe(3);
      expect(pool).toMatchObject({ activeBin: target, feePips: 2_500, bins: before });
      expect(config).toMatchObject({ lastSlot: 10, lastAction: 3, nextSlot: 14 });
    });

    test("records a missing target without moving", () => {
      const pool = poolFor(5, [{ id: 5, base: 0n, quote: 0n }]);
      const config = governor();
      expect(applyRangeGovernor(pool, config, 10)).toBe(5);
      expect(pool.activeBin).toBe(5);
    });

    test("respects disabled, due, zero and boundary drift settings", () => {
      const pool = poolFor(5, [{ id: target, base: 0n, quote: 1_000n }]);
      const config = governor();
      config.enabled = false;
      expect(applyRangeGovernor(pool, config, 20)).toBe(0);
      config.enabled = true;
      expect(applyRangeGovernor(pool, config, 9)).toBe(0);
      expect(config).toMatchObject({ lastSlot: 0, lastAction: 0, nextSlot: 10 });
      expect(pool).toMatchObject({ activeBin: 5, feePips: 3_000 });
      config.maxActiveBinDrift = 0;
      expect(applyRangeGovernor(pool, config, 10)).toBe(1);
      expect(pool.activeBin).toBe(5);
      config.maxActiveBinDrift = 5;
      expect(applyRangeGovernor(pool, config, 14)).toBe(0);
      expect(pool.activeBin).toBe(5);
      expect(() => applyRangeGovernor(pool, { ...config, maxFeePips: -1 }, 20)).toThrow("invalid max fee");
      expect(() => applyRangeGovernor(pool, { ...config, maxFeePips: 1_000_000 }, 20)).toThrow("invalid max fee");
      expect(() => applyRangeGovernor(pool, { ...config, maxActiveBinDrift: -1 }, 20)).toThrow("invalid drift");
    });
  });

  test("options and cover trigger lifecycle models keep finalized state immutable under replay and stale observations", () => {
    const options = new OptionsFactoryModel({ oracleStaleSlots: 4 });
    options.syncAutomation(8, false);
    options.exitWithdrawalOnly();
    options.syncSeries(1, {
      kind: "shout",
      maxNotional: 10_000,
      premiumBps: 300,
      collateralMultiplierBps: 10_000,
      expirySlot: 40,
      strikeBps: 10_000
    }, 1);
    options.syncSeries(2, {
      kind: "outperformance",
      maxNotional: 10_000,
      premiumBps: 300,
      collateralMultiplierBps: 10_000,
      expirySlot: 40,
      strikeBps: 10_000
    }, 1);
    options.fundSeriesCollateral("writer", 1, 1_000, 1);
    options.fundSeriesCollateral("writer", 2, 1_000, 1);
    const shoutPosition = options.buyShout("alice", 1, 1_000, 10);
    const outperformancePosition = options.buyOutperformance("bob", 2, 1_000, 10);

    options.publishShoutMark(shoutPosition, 11_000, 20, 200, 20);
    expect(options.exerciseShoutPosition("alice", shoutPosition, 20)).toBe(100);
    expect(() => options.exerciseShoutPosition("alice", shoutPosition, 20)).toThrow("position inactive");
    options.settleOutperformanceSeries(2, {
      finalMark: 12_000,
      finalQuoteMark: 10_000,
      baseReturnBps: 12_000,
      quoteReturnBps: 10_000,
      oracleSlot: 40,
      attestationHash: 400
    }, 40);
    expect(options.exerciseOutperformancePosition("bob", outperformancePosition, 40)).toBe(200);
    expect(() => options.exerciseOutperformancePosition("bob", outperformancePosition, 40)).toThrow("position inactive");
    expect(() => options.settleExpiredPosition(outperformancePosition, 40)).toThrow("position inactive");
    // Unused collateral went back to the writer: 1_000 + 30 - 100 and 1_000 + 30 - 200.
    expect(options.seriesCollateral(1).freeCollateral).toBe(930);
    expect(options.seriesCollateral(2).freeCollateral).toBe(830);

    const cover = new CoverManagerModel({ defaultRequiredObservations: 2, oracleStaleSlots: 4 });
    cover.syncAutomation(10, false);
    cover.exitWithdrawalOnly();
    cover.configureProductTerms({
      minPremiumRateBps: 500,
      minTermSlots: 2,
      maxTermSlots: 64,
      minBreachDurationSlots: 2,
      minRequiredObservations: 2,
      minPayout: 100,
      minRangeWidthBps: 500
    });
    cover.fundReserve(10_000);
    const policyId = cover.registerPolicy("carol", {
      lowerBound: 9_500,
      upperBound: 10_500,
      payoutAmount: 1_000,
      termSlots: 2,
      breachDurationSlots: 2,
      requiredObservations: 2,
      coveredNotional: 1_500,
      premiumPaid: 50
    }, 0);
    // Term end 2 plus the 4-slot stale window.
    expect(() => cover.expirePolicy(policyId, 6)).toThrow("policy live");
    cover.expirePolicy(policyId, 7);
    expect(cover.policy(policyId).status).toBe("expired");
    expect(() => cover.recordObservation(policyId, 12_000, 2, 0, 200, 3)).toThrow("policy not active");
    expect(() => cover.routeClaim("carol", policyId)).toThrow("policy not claimable");
  });

  test("perps native lifecycle uses cached valid oracle state, caps trigger scans, and pays no keeper reward", () => {
    const engine = new PerpsEngineModel();
    engine.syncAutomation(10, false);
    engine.exitWithdrawalOnly();
    engine.fundCollateralPool(100_000);
    const marketId = engine.registerMarket({
      asset: "xor#universal",
      maxLeverageBps: 100_000,
      maintenanceMarginBps: 900,
      liquidationFeeBps: 900,
      openInterestCap: 50_000,
      fundingBps: 100,
      fundingIntervalSlots: 4,
      oracleStaleSlots: 4,
      backlogLimit: 10,
      utilisationClampBps: 10_000,
      liquidationStressLimit: 4
    }, 0);
    const oracle = (overrides: Partial<MarketOraclePublication> = {}): MarketOraclePublication => ({
      markPriceBps: 10_000,
      indexPriceBps: 10_000,
      confidenceBps: 50,
      oracleSlot: 10,
      currentSlot: 10,
      statusFlags: 0,
      attestationHash: 100,
      ...overrides
    });

    engine.publishMarketOracle(marketId, oracle());
    const positionId = engine.openPosition("alice", marketId, 10_000, 1_500, 100_000, 10);
    engine.publishMarketOracle(marketId, oracle({
      markPriceBps: 8_000,
      indexPriceBps: 8_000,
      oracleSlot: 20,
      currentSlot: 20,
      attestationHash: 200
    }));
    expect(engine.runNativeLifecyclePass(marketId, 1, 20)).toEqual({ scanned: 1, queued: 1, recovered: 0, liquidated: 0 });
    expect(engine.runNativeLifecyclePass(marketId, 1, 21)).toEqual({ scanned: 1, queued: 0, recovered: 0, liquidated: 1 });
    expect(engine.position(positionId)).toMatchObject({ status: "liquidated", lastKeeperReward: 0 });
    expect(() => engine.runNativeLifecyclePass(marketId, 5, 21)).toThrow("native scan size exceeds cap");

    engine.publishMarketOracle(marketId, oracle({ oracleSlot: 30, currentSlot: 30, attestationHash: 300 }));
    const stalePosition = engine.openPosition("bob", marketId, 2_000, 500, 100_000, 30);
    expect(engine.runNativeLifecyclePass(marketId, 1, 40)).toEqual({ scanned: 0, queued: 0, recovered: 0, liquidated: 0 });
    expect(engine.position(stalePosition).status).toBe("open");
    expect(() => engine.publishMarketOracle(marketId, oracle({
      statusFlags: 1,
      oracleSlot: 41,
      currentSlot: 41,
      attestationHash: 301
    }))).toThrow("oracle degraded");
  });
});
