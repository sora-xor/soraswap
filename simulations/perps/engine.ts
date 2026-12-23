import { writeTelemetrySnapshot } from "../shared/telemetry";

// Model of `contracts/perps/perps_engine.ko`. Amounts are integers in collateral units and
// prices are in bps (10_000 is a price of 1). Every rounding follows the contract.

export type MarketOraclePublication = {
  markPriceBps: number;
  indexPriceBps: number;
  confidenceBps: number;
  oracleSlot: number;
  currentSlot: number;
  statusFlags: number;
  attestationHash: number;
};

// The five terms an open position depends on. A change that tightens any of them waits
// for the market change delay (`update_market`).
export type MarketTerms = {
  maxLeverageBps: number;
  maintenanceMarginBps: number;
  liquidationFeeBps: number;
  fundingBps: number;
  fundingIntervalSlots: number;
};

export type MarketConfig = MarketTerms & {
  asset: string;
  openInterestCap: number;
  oracleStaleSlots: number;
  backlogLimit: number;
  utilisationClampBps: number;
  liquidationStressLimit: number;
};

export type MarketUpdate = Omit<MarketConfig, "asset"> & {
  guardFlags: number;
  active: boolean;
};

export type CollateralPoolState = {
  balance: number;
  reservedMargin: number;
  // Pool balance less reserved margin: the funding balances plus the general surplus.
  surplus: number;
  fundingBalanceTotal: number;
  // What profits, keeper rewards and surplus withdrawals are paid from.
  generalSurplus: number;
  // Funding receipts still owed to positions.
  fundingOwedTotal: number;
  // The general surplus less the receipts still owed: the most the owner may withdraw.
  ownerWithdrawable: number;
  settledCollateral: number;
};

type PendingTerms = MarketTerms & { activationSlot: number };

type MarketState = MarketConfig & {
  marketId: number;
  active: boolean;
  openInterest: number;
  queuedLiquidations: number;
  guardFlags: number;
  lastMarkPriceBps: number;
  lastIndexPriceBps: number;
  lastConfidenceBps: number;
  lastOracleSlot: number;
  lastOracleAttestationHash: number;
  scanCursor: number;
  lastPassScanned: number;
  lastPassQueued: number;
  lastPassRecovered: number;
  lastPassLiquidated: number;
  lastNativeFundingDelta: number;
  lastNativePassSlot: number;
  fundingIndex: number;
  // The part of the index below one bps, in units of 1 / interval.
  fundingRemainder: number;
  fundingSlot: number;
  fundingBalance: number;
  // The receipts still owed to the market's positions.
  fundingOwed: number;
  pending: PendingTerms;
};

type PositionState = {
  positionId: number;
  owner: string;
  marketId: number;
  size: number;
  margin: number;
  entryPriceBps: number;
  markPriceBps: number;
  indexPriceBps: number;
  // Funding settled so far, receipts positive.
  fundingAccrued: number;
  // The market funding index at the position's last settlement.
  fundingIndex: number;
  // A receipt neither the funding balance nor the general surplus could pay yet.
  fundingOwed: number;
  realizedPnl: number;
  status: "open" | "queued" | "liquidated" | "closed";
  activeSlot: number;
  queuedSlot: number;
  lastKeeperReward: number;
  lastOwnerResidual: number;
};

type PassResult = { scanned: number; queued: number; recovered: number; liquidated: number };

type OraclePrices = Pick<MarketOraclePublication, "markPriceBps" | "indexPriceBps">;

type FundingAccrual = Pick<MarketState, "fundingIndex" | "fundingRemainder">;

// The delay a tightening change of terms waits until the owner sets another one, and the
// floor below which the owner cannot set it.
export const DEFAULT_MARKET_CHANGE_DELAY_SLOTS = 7_200;
export const MIN_MARKET_CHANGE_DELAY_SLOTS = 3_600;

const BPS = 10_000;

function abs(value: number): number {
  return Math.abs(value);
}

// Exact integer division for safe integers: floor, ceiling and truncation toward zero.
function floorDiv(numerator: number, denominator: number): number {
  let quotient = Math.floor(numerator / denominator);
  while (quotient * denominator > numerator) {
    quotient -= 1;
  }
  while ((quotient + 1) * denominator <= numerator) {
    quotient += 1;
  }
  // No negative zero: results are compared with Object.is in tests.
  return quotient + 0;
}

function ceilDiv(numerator: number, denominator: number): number {
  return 0 - floorDiv(-numerator, denominator);
}

function truncDiv(numerator: number, denominator: number): number {
  return numerator >= 0 ? floorDiv(numerator, denominator) : 0 - floorDiv(-numerator, denominator);
}

// A trader's gain of `scaled / 10_000`, rounded toward minus infinity (`trader_gain`): a
// fractional gain is dropped and a fractional loss is charged as a whole unit.
function traderGain(scaled: number): number {
  return floorDiv(scaled, BPS);
}

// `position_notional`: `|size| * mark / 10_000`, rounded up.
export function positionNotional(size: number, markPriceBps: number): number {
  if (markPriceBps <= 0) {
    throw new Error("invalid mark price");
  }
  return ceilDiv(abs(size) * markPriceBps, BPS);
}

// `required_initial_margin`: notional * 10_000 / leverage, rounded up.
export function requiredInitialMargin(size: number, markPriceBps: number, leverageBps: number): number {
  if (leverageBps <= 0) {
    throw new Error("invalid leverage");
  }
  return ceilDiv(positionNotional(size, markPriceBps) * BPS, leverageBps);
}

// `required_maintenance_margin`: notional * maintenance / 10_000, rounded up.
export function requiredMaintenanceMargin(size: number, markPriceBps: number, maintenanceMarginBps: number): number {
  return ceilDiv(positionNotional(size, markPriceBps) * maintenanceMarginBps, BPS);
}

// `unrealized_pnl`: size * (mark - entry) / 10_000, rounded toward minus infinity.
export function unrealizedPnl(size: number, entryPriceBps: number, markPriceBps: number): number {
  if (entryPriceBps <= 0) {
    throw new Error("invalid entry price");
  }
  if (markPriceBps <= 0) {
    throw new Error("invalid mark price");
  }
  return traderGain(size * (markPriceBps - entryPriceBps));
}

export class PerpsEngineModel {
  private readonly markets = new Map<number, MarketState>();
  private readonly positions = new Map<number, PositionState>();
  private readonly activePositions = new Map<number, number[]>();
  private nextMarketId = 1;
  private nextPositionId = 1;
  private withdrawalOnly = true;
  private automationBacklogCap = 0;
  private automationBacklog = 0;
  private automationSafeMode = false;
  private collateralPoolBalance = 0;
  private reservedMargin = 0;
  private fundingBalanceTotal = 0;
  private fundingOwedTotal = 0;
  private settledCollateral = 0;
  private marketChangeDelaySlots = DEFAULT_MARKET_CHANGE_DELAY_SLOTS;

  exitWithdrawalOnly(): void {
    this.withdrawalOnly = false;
  }

  enterWithdrawalOnly(): void {
    this.withdrawalOnly = true;
  }

  syncAutomation(backlogCap: number, safeMode: boolean): void {
    this.assertNonNegative(backlogCap, "automation backlog cap");
    this.automationBacklogCap = backlogCap;
    this.automationSafeMode = safeMode;
  }

  heartbeat(marketId: number, backlog: number, safeMode: boolean): void {
    this.mustMarket(marketId);
    this.assertNonNegative(backlog, "automation backlog");
    this.automationBacklog = backlog;
    this.automationSafeMode = safeMode;
  }

  configureMarketChangeDelay(delaySlots: number): void {
    if (!Number.isSafeInteger(delaySlots) || delaySlots < MIN_MARKET_CHANGE_DELAY_SLOTS) {
      throw new Error("invalid change delay");
    }
    this.marketChangeDelaySlots = delaySlots;
  }

  fundCollateralPool(amount: number): CollateralPoolState {
    this.collectCollateral(amount);
    return this.collateralPoolState();
  }

  withdrawCollateralSurplus(amount: number): CollateralPoolState {
    if (!this.withdrawalOnly) {
      throw new Error("withdrawal-only mode required");
    }
    this.assertPositive(amount, "collateral withdrawal");
    // The funding balances and the receipts still owed to positions are not the owner's to
    // take.
    if (amount > this.ownerWithdrawableSurplus()) {
      throw new Error("collateral pool settle");
    }
    if (this.settleCollateral(amount) !== amount) {
      throw new Error("collateral pool settle");
    }
    return this.collateralPoolState();
  }

  registerMarket(config: MarketConfig, currentSlot: number): number {
    if (!config.asset) {
      throw new Error("market asset missing");
    }
    this.assertMarketRiskParams({ ...config, guardFlags: 0, active: true });
    const marketId = this.nextMarketId++;
    this.markets.set(marketId, {
      marketId,
      ...config,
      active: true,
      openInterest: 0,
      queuedLiquidations: 0,
      guardFlags: 0,
      lastMarkPriceBps: 0,
      lastIndexPriceBps: 0,
      lastConfidenceBps: 0,
      lastOracleSlot: 0,
      lastOracleAttestationHash: 0,
      scanCursor: 0,
      lastPassScanned: 0,
      lastPassQueued: 0,
      lastPassRecovered: 0,
      lastPassLiquidated: 0,
      lastNativeFundingDelta: 0,
      lastNativePassSlot: 0,
      fundingIndex: 0,
      fundingRemainder: 0,
      // Funding accrues from registration.
      fundingSlot: currentSlot,
      fundingBalance: 0,
      fundingOwed: 0,
      pending: {
        activationSlot: 0,
        maxLeverageBps: 0,
        maintenanceMarginBps: 0,
        liquidationFeeBps: 0,
        fundingBps: 0,
        fundingIntervalSlots: 0
      }
    });
    this.activePositions.set(marketId, []);
    return marketId;
  }

  // `update_market`: the settings that gate only new risk apply at once. A request that
  // tightens any of the five terms is held back as a whole until `currentSlot + delay`;
  // restating the pending terms keeps their slot. A request that tightens nothing applies
  // at once and drops a pending change.
  updateMarket(marketId: number, update: MarketUpdate, currentSlot: number): void {
    const market = this.mustMarket(marketId);
    this.assertMarketRiskParams(update);
    this.activateDueMarketTerms(market, currentSlot);
    market.openInterestCap = update.openInterestCap;
    market.oracleStaleSlots = update.oracleStaleSlots;
    market.backlogLimit = update.backlogLimit;
    market.utilisationClampBps = update.utilisationClampBps;
    market.liquidationStressLimit = update.liquidationStressLimit;
    market.guardFlags = update.guardFlags;
    market.active = update.active;
    const tightensNothing = update.maxLeverageBps >= market.maxLeverageBps
      && update.maintenanceMarginBps <= market.maintenanceMarginBps
      && update.liquidationFeeBps <= market.liquidationFeeBps
      && update.fundingBps <= market.fundingBps
      && update.fundingIntervalSlots >= market.fundingIntervalSlots;
    if (tightensNothing) {
      this.applyTerms(market, update);
      market.pending.activationSlot = 0;
      return;
    }
    const pending = market.pending;
    if (
      pending.activationSlot > 0
      && update.maxLeverageBps === pending.maxLeverageBps
      && update.maintenanceMarginBps === pending.maintenanceMarginBps
      && update.liquidationFeeBps === pending.liquidationFeeBps
      && update.fundingBps === pending.fundingBps
      && update.fundingIntervalSlots === pending.fundingIntervalSlots
    ) {
      return;
    }
    market.pending = {
      maxLeverageBps: update.maxLeverageBps,
      maintenanceMarginBps: update.maintenanceMarginBps,
      liquidationFeeBps: update.liquidationFeeBps,
      fundingBps: update.fundingBps,
      fundingIntervalSlots: update.fundingIntervalSlots,
      activationSlot: currentSlot + this.marketChangeDelaySlots
    };
  }

  publishMarketOracle(marketId: number, publication: MarketOraclePublication): number {
    const market = this.mustMarket(marketId);
    if (publication.markPriceBps <= 0) {
      throw new Error("invalid mark price");
    }
    if (publication.indexPriceBps <= 0) {
      throw new Error("invalid index price");
    }
    if (publication.confidenceBps < 0 || publication.confidenceBps > 2_500) {
      throw new Error("oracle confidence invalid");
    }
    if (publication.statusFlags !== 0) {
      throw new Error("oracle degraded");
    }
    if (publication.attestationHash <= 0) {
      throw new Error("attestation missing");
    }
    if (publication.oracleSlot <= 0 || publication.currentSlot < publication.oracleSlot) {
      throw new Error("oracle slot invalid");
    }
    if (publication.oracleSlot <= market.lastOracleSlot) {
      throw new Error("oracle slot replay");
    }
    if (publication.currentSlot - publication.oracleSlot > market.oracleStaleSlots) {
      throw new Error("oracle stale");
    }
    market.lastMarkPriceBps = publication.markPriceBps;
    market.lastIndexPriceBps = publication.indexPriceBps;
    market.lastConfidenceBps = publication.confidenceBps;
    market.lastOracleSlot = publication.oracleSlot;
    market.lastOracleAttestationHash = publication.attestationHash;
    return publication.oracleSlot;
  }

  openPosition(
    owner: string,
    marketId: number,
    size: number,
    margin: number,
    requestedLeverageBps: number,
    currentSlot: number
  ): number {
    this.assertRiskOn();
    if (size === 0) {
      throw new Error("invalid size");
    }
    this.assertPositive(margin, "margin");
    const market = this.mustMarket(marketId);
    const oracle = this.freshMarketOracle(market, currentSlot);
    const effectiveLeverage = this.effectiveLeverage(this.termsAt(market, currentSlot), requestedLeverageBps);
    if (margin < requiredInitialMargin(size, oracle.markPriceBps, effectiveLeverage)) {
      throw new Error("insufficient initial margin");
    }
    const projectedOpenInterest = market.openInterest + abs(size);
    this.assertMarketAcceptsRisk(market, projectedOpenInterest);

    this.accrueMarketFunding(market, currentSlot, oracle);
    const positionId = this.nextPositionId++;
    this.collectCollateral(margin);
    this.reserveMargin(margin);
    this.positions.set(positionId, {
      positionId,
      owner,
      marketId,
      size,
      margin,
      entryPriceBps: oracle.markPriceBps,
      markPriceBps: oracle.markPriceBps,
      indexPriceBps: oracle.indexPriceBps,
      fundingAccrued: 0,
      fundingIndex: market.fundingIndex,
      fundingOwed: 0,
      realizedPnl: 0,
      status: "open",
      activeSlot: -1,
      queuedSlot: 0,
      lastKeeperReward: 0,
      lastOwnerResidual: 0
    });
    this.appendActivePosition(marketId, positionId);
    market.openInterest = projectedOpenInterest;
    return positionId;
  }

  // Available in withdrawal-only and safe mode. Funding is settled after the top-up, so
  // the top-up can cover a payment larger than the old margin.
  addMargin(owner: string, positionId: number, amount: number): PositionState {
    const position = this.mustManageablePosition(positionId);
    this.assertOwner(position, owner);
    this.assertPositive(amount, "margin");
    this.collectCollateral(amount);
    this.reserveMargin(amount);
    position.margin += amount;
    this.settlePositionFunding(position);
    return { ...position };
  }

  removeMargin(owner: string, positionId: number, amount: number, currentSlot: number): PositionState {
    this.assertRiskOn();
    const position = this.mustOpenPosition(positionId);
    this.assertOwner(position, owner);
    this.assertPositive(amount, "margin");
    const market = this.mustMarket(position.marketId);
    const oracle = this.freshMarketOracle(market, currentSlot);
    const terms = this.termsAt(market, currentSlot);
    const accrual = this.accruedFunding(market, currentSlot, oracle);
    const funding = this.previewFunding(position, accrual.fundingIndex);
    const nextMargin = position.margin + funding.settled - amount;
    if (nextMargin < 0) {
      throw new Error("insufficient margin");
    }
    // The same requirement as a withdrawal through `modifyPosition`, at the leverage cap.
    if (nextMargin < requiredInitialMargin(position.size, oracle.markPriceBps, terms.maxLeverageBps)) {
      throw new Error("initial margin");
    }
    const nextEquity = nextMargin + funding.owed + unrealizedPnl(position.size, position.entryPriceBps, oracle.markPriceBps);
    if (nextEquity < requiredMaintenanceMargin(position.size, oracle.markPriceBps, terms.maintenanceMarginBps)) {
      throw new Error("maintenance margin");
    }
    this.accrueMarketFunding(market, currentSlot, oracle, accrual);
    this.settlePositionFunding(position, funding);
    if (this.settleCollateral(amount) !== amount) {
      throw new Error("collateral pool settle");
    }
    this.releaseMarginReserve(amount);
    position.margin = nextMargin;
    position.markPriceBps = oracle.markPriceBps;
    position.indexPriceBps = oracle.indexPriceBps;
    return { ...position };
  }

  // `modify_position`: funding is settled first, on the old size. A reduction realises the
  // PnL of the closed part (a profit is paid out of the general surplus and capped by it, a
  // loss comes out of the margin) and keeps the entry price. An increase moves the entry to
  // the size-weighted average, rounded against the trader: up for a long, down for a short.
  modifyPosition(
    owner: string,
    positionId: number,
    sizeDelta: number,
    marginDelta: number,
    requestedLeverageBps: number,
    currentSlot: number
  ): { margin: number; realizedPnl: number } {
    const position = this.mustOpenPosition(positionId);
    this.assertOwner(position, owner);
    const market = this.mustMarket(position.marketId);
    const oracle = this.freshMarketOracle(market, currentSlot);
    const markPriceBps = oracle.markPriceBps;
    const terms = this.termsAt(market, currentSlot);
    const accrual = this.accruedFunding(market, currentSlot, oracle);
    const funding = this.previewFunding(position, accrual.fundingIndex);
    let margin = position.margin + funding.settled;
    if (margin < 0) {
      throw new Error("insufficient margin");
    }
    const currentSize = position.size;
    const nextSize = currentSize + sizeDelta;
    if (currentSize * nextSize <= 0) {
      throw new Error("use close position");
    }
    const sizeChange = abs(nextSize) - abs(currentSize);
    const effectiveLeverage = this.effectiveLeverage(terms, requestedLeverageBps);
    const projectedOpenInterest = market.openInterest + sizeChange;
    let entryPriceBps = position.entryPriceBps;
    let realizedPnl = 0;
    if (sizeChange < 0) {
      realizedPnl = unrealizedPnl(currentSize - nextSize, entryPriceBps, markPriceBps);
      if (realizedPnl < 0) {
        if (margin + realizedPnl < 0) {
          throw new Error("insufficient margin");
        }
        margin += realizedPnl;
      }
    }
    const nextMargin = margin + marginDelta;
    if (nextMargin <= 0) {
      throw new Error("invalid resulting margin");
    }
    if (sizeChange > 0 || marginDelta < 0) {
      this.assertRiskOn();
      if (sizeChange > 0) {
        this.assertMarketAcceptsRisk(market, projectedOpenInterest);
        const weightedEntry = abs(currentSize) * entryPriceBps + sizeChange * markPriceBps;
        entryPriceBps = floorDiv(weightedEntry, abs(nextSize));
        if (nextSize > 0 && entryPriceBps * nextSize < weightedEntry) {
          entryPriceBps += 1;
        }
      }
      if (nextMargin < requiredInitialMargin(nextSize, markPriceBps, effectiveLeverage)) {
        throw new Error("initial margin");
      }
    }
    const nextEquity = nextMargin + funding.owed + unrealizedPnl(nextSize, entryPriceBps, markPriceBps);
    if (nextEquity < requiredMaintenanceMargin(nextSize, markPriceBps, terms.maintenanceMarginBps)) {
      throw new Error("maintenance margin");
    }
    this.accrueMarketFunding(market, currentSlot, oracle, accrual);
    this.settlePositionFunding(position, funding);
    if (realizedPnl > 0) {
      realizedPnl = this.settleCollateral(Math.min(realizedPnl, this.generalSurplus()));
    }
    if (realizedPnl < 0) {
      this.releaseMarginReserve(-realizedPnl);
    }
    if (marginDelta > 0) {
      this.collectCollateral(marginDelta);
      this.reserveMargin(marginDelta);
    }
    if (marginDelta < 0) {
      if (this.settleCollateral(-marginDelta) !== -marginDelta) {
        throw new Error("collateral pool settle");
      }
      this.releaseMarginReserve(-marginDelta);
    }
    position.size = nextSize;
    position.margin = nextMargin;
    position.entryPriceBps = entryPriceBps;
    position.realizedPnl += realizedPnl;
    position.markPriceBps = markPriceBps;
    position.indexPriceBps = oracle.indexPriceBps;
    market.openInterest = projectedOpenInterest;
    return { margin: nextMargin, realizedPnl };
  }

  // `sync_funding`: the rate for the latest publication. It charges nothing and does not move
  // the index.
  syncFunding(marketId: number, currentSlot: number): number {
    const market = this.mustMarket(marketId);
    const oracle = this.freshMarketOracle(market, currentSlot);
    this.activateDueMarketTerms(market, currentSlot);
    return this.marketFundingRateBps(market, oracle.markPriceBps, oracle.indexPriceBps);
  }

  runLiquidationPass(marketId: number, maxPositions: number, currentSlot: number, keeper = "keeper"): PassResult {
    if (!Number.isSafeInteger(maxPositions) || maxPositions <= 0) {
      throw new Error("invalid scan size");
    }
    if (maxPositions > 4) {
      throw new Error("scan size exceeds cap");
    }
    const market = this.mustMarket(marketId);
    const oracle = this.freshMarketOracle(market, currentSlot);
    this.accrueMarketFunding(market, currentSlot, oracle);
    return this.scanLiquidations(market, maxPositions, currentSlot, oracle, keeper);
  }

  // One market's share of `native_lifecycle_tick`: due terms go into force; then, with a fresh
  // publication, funding accrues to the current slot and the bounded scan runs without a
  // keeper reward. A paused market accrues nothing, but its positions stay liquidatable.
  runNativeLifecyclePass(marketId: number, maxPositions: number, currentSlot: number): PassResult {
    const market = this.mustMarket(marketId);
    if (!Number.isSafeInteger(maxPositions) || maxPositions <= 0 || maxPositions > 4) {
      throw new Error("native scan size exceeds cap");
    }
    const idle = { scanned: 0, queued: 0, recovered: 0, liquidated: 0 };
    if (this.automationSafeMode) {
      return idle;
    }
    this.activateDueMarketTerms(market, currentSlot);
    let oracle: OraclePrices;
    try {
      oracle = this.freshMarketOracle(market, currentSlot);
    } catch {
      return idle;
    }
    market.lastNativeFundingDelta = this.marketFundingRateBps(market, oracle.markPriceBps, oracle.indexPriceBps);
    this.accrueMarketFunding(market, currentSlot, oracle);
    const result = this.scanLiquidations(market, maxPositions, currentSlot, oracle, undefined);
    market.lastNativePassSlot = currentSlot;
    return result;
  }

  // Available in withdrawal-only and safe mode. Funding is settled first; a payment larger
  // than the margin stays pending and comes out of the payout.
  closePosition(owner: string, positionId: number, currentSlot: number): { payout: number; collateralPool: CollateralPoolState } {
    const position = this.mustManageablePosition(positionId);
    this.assertOwner(position, owner);
    const market = this.mustMarket(position.marketId);
    const oracle = this.freshMarketOracle(market, currentSlot);
    // Equity includes pending funding, so validate before committing the settlement.
    const accrual = this.accruedFunding(market, currentSlot, oracle);
    const equity = this.positionEquity(position, oracle.markPriceBps, accrual.fundingIndex);
    if (position.status === "queued") {
      const terms = this.termsAt(market, currentSlot);
      const maintenance = requiredMaintenanceMargin(position.size, oracle.markPriceBps, terms.maintenanceMarginBps);
      if (equity < maintenance) {
        throw new Error("position queued");
      }
      market.queuedLiquidations = Math.max(0, market.queuedLiquidations - 1);
      position.queuedSlot = 0;
    }
    this.accrueMarketFunding(market, currentSlot, oracle, accrual);
    this.settlePositionFunding(position);
    const margin = position.margin;
    const payoutRequest = Math.max(equity, 0);
    const payout = this.settleCollateral(Math.min(payoutRequest, this.positionPayoutBudget(margin)));
    this.releaseMarginReserve(margin);
    this.creditUnsettledFunding(position, market, margin - payout);
    this.keepUnpaidFundingOwed(position, market, payoutRequest - payout);
    position.realizedPnl += payout - margin;
    market.openInterest = Math.max(0, market.openInterest - abs(position.size));
    this.releaseIdleFundingBalance(market);
    position.size = 0;
    position.margin = 0;
    position.status = "closed";
    position.queuedSlot = 0;
    position.markPriceBps = oracle.markPriceBps;
    position.indexPriceBps = oracle.indexPriceBps;
    this.removeActivePosition(position.marketId, position.positionId);
    return { payout, collateralPool: this.collateralPoolState() };
  }

  // `claim_funding_owed`: pays a closed or liquidated position the receipt it is still owed,
  // out of its market's funding balance and then the general surplus, as far as they cover
  // it. Anyone may push it, in any mode.
  claimFundingOwed(positionId: number): number {
    const position = this.mustPosition(positionId);
    if (position.status !== "closed" && position.status !== "liquidated") {
      throw new Error("position not closed");
    }
    if (position.fundingOwed <= 0) {
      throw new Error("no funding owed");
    }
    const market = this.mustMarket(position.marketId);
    const owed = position.fundingOwed;
    const paid = this.drawFundingReceipt(market, owed);
    if (paid <= 0) {
      throw new Error("funding owed unfunded");
    }
    if (this.settleCollateral(paid) !== paid) {
      throw new Error("collateral pool settle");
    }
    this.setFundingOwed(position, market, owed - paid);
    position.fundingAccrued += paid;
    position.realizedPnl += paid;
    this.releaseIdleFundingBalance(market);
    return paid;
  }

  collateralPoolState(): CollateralPoolState {
    return {
      balance: this.collateralPoolBalance,
      reservedMargin: this.reservedMargin,
      surplus: this.collateralSurplus(),
      fundingBalanceTotal: this.fundingBalanceTotal,
      generalSurplus: this.generalSurplus(),
      fundingOwedTotal: this.fundingOwedTotal,
      ownerWithdrawable: this.ownerWithdrawableSurplus(),
      settledCollateral: this.settledCollateral
    };
  }

  // Funding the position has earned (positive) or owes (negative) since its last settlement.
  pendingFunding(positionId: number): number {
    return this.positionPendingFunding(this.mustPosition(positionId));
  }

  position(positionId: number): PositionState {
    return { ...this.mustPosition(positionId) };
  }

  market(marketId: number): MarketState {
    const market = this.mustMarket(marketId);
    return { ...market, pending: { ...market.pending } };
  }

  assertInvariant(): void {
    if (this.collateralPoolBalance < 0 || this.reservedMargin < 0 || this.fundingBalanceTotal < 0) {
      throw new Error("collateral accounting negative");
    }
    if (this.collateralPoolBalance < this.reservedMargin + this.fundingBalanceTotal) {
      throw new Error("collateral reserve unbacked");
    }
    const positionReserve = [...this.positions.values()]
      .filter((position) => position.status === "open" || position.status === "queued")
      .reduce((total, position) => total + position.margin, 0);
    if (positionReserve !== this.reservedMargin) {
      throw new Error("reserved margin mismatch");
    }
    const marketBalances = [...this.markets.values()].reduce((total, market) => total + market.fundingBalance, 0);
    if (marketBalances !== this.fundingBalanceTotal) {
      throw new Error("funding balance mismatch");
    }
    const positionsOwed = [...this.positions.values()].reduce((total, position) => total + position.fundingOwed, 0);
    const marketsOwed = [...this.markets.values()].reduce((total, market) => total + market.fundingOwed, 0);
    if (positionsOwed !== this.fundingOwedTotal || marketsOwed !== this.fundingOwedTotal) {
      throw new Error("funding owed mismatch");
    }
  }

  static runScenario(): ReturnType<typeof writeTelemetrySnapshot>["payload"] {
    const engine = new PerpsEngineModel();
    engine.syncAutomation(6, false);
    engine.exitWithdrawalOnly();
    engine.fundCollateralPool(20_000);

    const tonMarket = engine.registerMarket({
      asset: "ton#universal",
      maxLeverageBps: 50_000,
      maintenanceMarginBps: 600,
      liquidationFeeBps: 600,
      openInterestCap: 80_000,
      fundingBps: 120,
      fundingIntervalSlots: 4,
      oracleStaleSlots: 4,
      backlogLimit: 6,
      utilisationClampBps: 9_000,
      liquidationStressLimit: 4
    }, 0);
    const xorMarket = engine.registerMarket({
      asset: "xor#universal",
      maxLeverageBps: 50_000,
      maintenanceMarginBps: 900,
      liquidationFeeBps: 900,
      openInterestCap: 40_000,
      fundingBps: 80,
      fundingIntervalSlots: 4,
      oracleStaleSlots: 4,
      backlogLimit: 4,
      utilisationClampBps: 8_500,
      liquidationStressLimit: 3
    }, 0);
    const publish = (
      marketId: number,
      oracleSlot: number,
      currentSlot: number,
      overrides: Partial<MarketOraclePublication> = {}
    ) => engine.publishMarketOracle(marketId, {
      markPriceBps: 10_000,
      indexPriceBps: 9_900,
      confidenceBps: 120,
      oracleSlot,
      currentSlot,
      statusFlags: 0,
      attestationHash: 100 + oracleSlot,
      ...overrides
    });

    publish(tonMarket, 10, 12);
    const longId = engine.openPosition("alice", tonMarket, 8_000, 1_700, 50_000, 12);
    engine.addMargin("alice", longId, 150);
    publish(tonMarket, 11, 13, { markPriceBps: 11_300, indexPriceBps: 10_000 });
    const fundingDeltaBps = engine.syncFunding(tonMarket, 13);
    // The tick advances the index; the long owes the rise until it is settled at the close.
    engine.runNativeLifecyclePass(tonMarket, 4, 13);
    const fundingIndex = engine.market(tonMarket).fundingIndex;
    const fundingOwed = engine.pendingFunding(longId);
    publish(tonMarket, 12, 14, { markPriceBps: 10_800, indexPriceBps: 10_100 });
    const closed = engine.closePosition("alice", longId, 14);

    publish(xorMarket, 20, 20, { attestationHash: 220 });
    const stressedId = engine.openPosition("bob", xorMarket, 10_000, 2_000, 50_000, 20);
    engine.heartbeat(xorMarket, 5, false);
    publish(xorMarket, 21, 21, { markPriceBps: 8_490, indexPriceBps: 8_490 });
    const queuePass = engine.runLiquidationPass(xorMarket, 4, 21);
    publish(xorMarket, 22, 22, { markPriceBps: 10_050, indexPriceBps: 10_000 });
    const recoverPass = engine.runLiquidationPass(xorMarket, 4, 22);
    publish(xorMarket, 23, 23, { markPriceBps: 8_490, indexPriceBps: 8_490 });
    const requeuePass = engine.runLiquidationPass(xorMarket, 4, 23);
    const liquidationPass = engine.runLiquidationPass(xorMarket, 4, 24);

    let staleOracleRejected = false;
    try {
      publish(tonMarket, 30, 40);
    } catch {
      staleOracleRejected = true;
    }

    engine.assertInvariant();
    const payload = {
      markets: {
        ton: engine.market(tonMarket),
        xor: engine.market(xorMarket)
      },
      closedPosition: engine.position(longId),
      liquidationPosition: engine.position(stressedId),
      fundingCorrectness: {
        fundingDeltaBps,
        fundingIndex,
        fundingOwed,
        fundingSettled: engine.position(longId).fundingAccrued,
        payout: closed.payout
      },
      liquidationShock: {
        queuePass,
        recoverPass,
        requeuePass,
        liquidationPass,
        reward: engine.position(stressedId).lastKeeperReward,
        ownerResidual: engine.position(stressedId).lastOwnerResidual
      },
      backlogStress: {
        backlog: 5,
        globalCap: 6,
        marketLimit: engine.market(xorMarket).backlogLimit
      },
      staleOracleRejected,
      collateralPool: engine.collateralPoolState()
    };

    writeTelemetrySnapshot("perps_engine", payload);
    return payload;
  }

  private scanLiquidations(
    market: MarketState,
    maxPositions: number,
    currentSlot: number,
    oracle: OraclePrices,
    keeper: string | undefined
  ): PassResult {
    const slots = this.mustActiveSlots(market.marketId);
    const activeCount = slots.length;
    const cursor = market.scanCursor < 0 || market.scanCursor >= activeCount ? 0 : market.scanCursor;
    const scanLimit = Math.min(maxPositions, activeCount);
    // A liquidation can move another candidate. Snapshot the IDs and let swap removal
    // carry the cursor along with the first position outside this batch.
    const candidates = Array.from({ length: scanLimit }, (_, offset) => slots[(cursor + offset) % activeCount]);
    market.scanCursor = scanLimit < activeCount ? (cursor + scanLimit) % activeCount : 0;

    let queued = 0;
    let recovered = 0;
    let liquidated = 0;
    for (const id of candidates) {
      const position = this.mustPosition(id);
      const action = this.processLiquidationCandidate(position, market, oracle, currentSlot, keeper);
      queued += action === "queued" ? 1 : 0;
      recovered += action === "recovered" ? 1 : 0;
      liquidated += action === "liquidated" ? 1 : 0;
    }

    market.lastPassScanned = scanLimit;
    market.lastPassQueued = queued;
    market.lastPassRecovered = recovered;
    market.lastPassLiquidated = liquidated;
    return { scanned: scanLimit, queued, recovered, liquidated };
  }

  private processLiquidationCandidate(
    position: PositionState,
    market: MarketState,
    oracle: OraclePrices,
    currentSlot: number,
    keeper: string | undefined
  ): "queued" | "recovered" | "liquidated" | "noop" {
    if (position.status !== "open" && position.status !== "queued") {
      return "noop";
    }
    position.markPriceBps = oracle.markPriceBps;
    position.indexPriceBps = oracle.indexPriceBps;
    // The scan settles no funding for a position it leaves open; equity includes it.
    const maintenance = requiredMaintenanceMargin(position.size, oracle.markPriceBps, market.maintenanceMarginBps);
    const equity = this.positionEquity(position, oracle.markPriceBps);

    if (position.status === "open") {
      if (equity < maintenance) {
        position.status = "queued";
        position.queuedSlot = currentSlot;
        market.queuedLiquidations += 1;
        return "queued";
      }
      return "noop";
    }
    if (equity >= maintenance) {
      position.status = "open";
      position.queuedSlot = 0;
      market.queuedLiquidations = Math.max(0, market.queuedLiquidations - 1);
      return "recovered";
    }
    if (currentSlot <= position.queuedSlot) {
      return "noop";
    }
    this.liquidatePosition(position, market, oracle, keeper);
    return "liquidated";
  }

  // Settles funding, then pays the keeper its fee (a fraction of the remaining margin) and the
  // owner any positive residual equity, both out of the margin plus the general surplus. The
  // native path pays no keeper.
  private liquidatePosition(position: PositionState, market: MarketState, oracle: OraclePrices, keeper: string | undefined): void {
    this.settlePositionFunding(position);
    const margin = position.margin;
    const equity = this.positionEquity(position, oracle.markPriceBps);
    const payoutBudget = this.positionPayoutBudget(margin);
    const keeperReward = keeper === undefined
      ? 0
      : this.settleCollateral(Math.min(floorDiv(margin * market.liquidationFeeBps, BPS), margin, payoutBudget));
    const ownerResidualRequest = Math.max(equity - keeperReward, 0);
    const ownerResidual = this.settleCollateral(Math.min(ownerResidualRequest, payoutBudget - keeperReward));
    this.releaseMarginReserve(margin);
    this.creditUnsettledFunding(position, market, margin - keeperReward - ownerResidual);
    this.keepUnpaidFundingOwed(position, market, ownerResidualRequest - ownerResidual);
    position.realizedPnl += keeperReward + ownerResidual - margin;
    market.openInterest = Math.max(0, market.openInterest - abs(position.size));
    this.releaseIdleFundingBalance(market);
    market.queuedLiquidations = Math.max(0, market.queuedLiquidations - 1);
    position.size = 0;
    position.margin = 0;
    position.markPriceBps = oracle.markPriceBps;
    position.indexPriceBps = oracle.indexPriceBps;
    position.status = "liquidated";
    position.queuedSlot = 0;
    position.lastKeeperReward = keeperReward;
    position.lastOwnerResidual = ownerResidual;
    this.removeActivePosition(position.marketId, position.positionId);
  }

  // `market_funding_rate_bps`: funding_bps * (mark - index) / 10_000, truncated toward zero.
  private marketFundingRateBps(terms: MarketTerms, markPriceBps: number, indexPriceBps: number): number {
    return truncDiv(terms.fundingBps * (markPriceBps - indexPriceBps), BPS);
  }

  // The arithmetic of `accrue_market_funding`: the rate times the slots since the last advance,
  // at most one interval, on top of the part of the index below one bps. Nothing is added in
  // safe mode or in a paused market. It changes nothing, so that a call can be checked against
  // the accrued index before it commits. Terms that fall due drop the remainder.
  private accruedFunding(market: MarketState, currentSlot: number, oracle: OraclePrices): FundingAccrual {
    const terms = this.termsAt(market, currentSlot);
    const interval = Math.max(terms.fundingIntervalSlots, 1);
    const funded = this.automationSafeMode || !market.active
      ? 0
      : Math.min(currentSlot - market.fundingSlot, interval);
    const remainder = this.termsDue(market, currentSlot) ? 0 : market.fundingRemainder;
    // The product can exceed 2^53, and BigInt division truncates as the contract's does.
    const accrued = BigInt(remainder)
      + BigInt(this.marketFundingRateBps(terms, oracle.markPriceBps, oracle.indexPriceBps)) * BigInt(funded);
    const advance = accrued / BigInt(interval);
    return {
      fundingIndex: market.fundingIndex + Number(advance),
      fundingRemainder: Number(accrued - advance * BigInt(interval))
    };
  }

  // `accrue_market_funding`: due terms go into force, then the index moves to the current slot.
  // The tick and every call that changes a size run it first: a position earns and pays only
  // for the slots it was open.
  private accrueMarketFunding(
    market: MarketState,
    currentSlot: number,
    oracle: OraclePrices,
    accrual = this.accruedFunding(market, currentSlot, oracle)
  ): void {
    this.activateDueMarketTerms(market, currentSlot);
    market.fundingIndex = accrual.fundingIndex;
    market.fundingRemainder = accrual.fundingRemainder;
    market.fundingSlot = currentSlot;
  }

  // `pending_funding`: size times the fall of the funding index since the last settlement,
  // rounded against the trader (a payment up, a receipt down), plus the receipt still owed.
  private positionPendingFunding(
    position: PositionState,
    fundingIndex = this.mustMarket(position.marketId).fundingIndex
  ): number {
    return traderGain(position.size * (position.fundingIndex - fundingIndex)) + position.fundingOwed;
  }

  // `position_equity`: margin plus PnL at the mark plus the funding not yet settled.
  private positionEquity(position: PositionState, markPriceBps: number, fundingIndex?: number): number {
    return position.margin
      + unrealizedPnl(position.size, position.entryPriceBps, markPriceBps)
      + this.positionPendingFunding(position, fundingIndex);
  }

  // Validate trades against the post-settlement margin without changing any balances
  // on rejection. The uncovered portion of a receipt still counts towards equity.
  private previewFunding(position: PositionState, fundingIndex?: number): { settled: number; owed: number } {
    const funding = this.positionPendingFunding(position, fundingIndex);
    const market = this.mustMarket(position.marketId);
    const settled = funding > 0 ? Math.min(funding, market.fundingBalance + this.generalSurplus()) : funding;
    return { settled, owed: funding - settled };
  }

  // A payment larger than the margin stays pending until a top-up or exit.
  private settlePositionFunding(position: PositionState, funding = this.previewFunding(position)): void {
    const { settled, owed } = funding;
    if (position.margin + settled < 0) {
      return;
    }
    const market = this.mustMarket(position.marketId);
    if (settled > 0) {
      this.drawFundingReceipt(market, settled);
      this.reserveMargin(settled);
    }
    if (settled < 0) {
      this.releaseMarginReserve(-settled);
      this.creditFundingBalance(market, -settled);
    }
    this.setFundingOwed(position, market, owed);
    position.margin += settled;
    position.fundingAccrued += settled;
    position.fundingIndex = market.fundingIndex;
  }

  // `credit_unsettled_funding`: at a close or a liquidation, what the pool keeps of the margin
  // is funding paid in, up to the payment still pending.
  private creditUnsettledFunding(position: PositionState, market: MarketState, keptMargin: number): void {
    const unpaid = -this.positionPendingFunding(position);
    if (unpaid > 0 && keptMargin > 0) {
      this.creditFundingBalance(market, Math.min(unpaid, keptMargin));
    }
  }

  private creditFundingBalance(market: MarketState, amount: number): void {
    market.fundingBalance += amount;
    this.fundingBalanceTotal += amount;
  }

  // With no open interest no position of the market is open. The balance is kept for the
  // receipts still owed to its closed positions; the rest returns to the general surplus.
  // Other markets' balances are untouched.
  private releaseIdleFundingBalance(market: MarketState): void {
    if (market.openInterest === 0) {
      const kept = Math.min(market.fundingBalance, market.fundingOwed);
      this.fundingBalanceTotal -= market.fundingBalance - kept;
      market.fundingBalance = kept;
    }
  }

  // `draw_funding_receipt`: the part of a receipt the market's funding balance and then the
  // general surplus cover.
  private drawFundingReceipt(market: MarketState, amount: number): number {
    const fromBalance = Math.min(amount, market.fundingBalance);
    const fromSurplus = Math.min(amount - fromBalance, this.generalSurplus());
    market.fundingBalance -= fromBalance;
    this.fundingBalanceTotal -= fromBalance;
    return fromBalance + fromSurplus;
  }

  private setFundingOwed(position: PositionState, market: MarketState, amount: number): void {
    market.fundingOwed += amount - position.fundingOwed;
    this.fundingOwedTotal += amount - position.fundingOwed;
    position.fundingOwed = amount;
  }

  // `keep_unpaid_funding_owed`: at a close or a liquidation, the part of a receipt still owed
  // that the payout did not cover stays owed to the closed position. Any other pending funding
  // was a payment and nets to nothing.
  private keepUnpaidFundingOwed(position: PositionState, market: MarketState, unpaidPayout: number): void {
    this.setFundingOwed(
      position,
      market,
      Math.min(Math.max(this.positionPendingFunding(position), 0), Math.max(unpaidPayout, 0))
    );
  }

  private termsDue(market: MarketState, currentSlot: number): boolean {
    return market.pending.activationSlot > 0 && currentSlot >= market.pending.activationSlot;
  }

  private termsAt(market: MarketState, currentSlot: number): MarketTerms {
    return this.termsDue(market, currentSlot) ? market.pending : market;
  }

  private activateDueMarketTerms(market: MarketState, currentSlot: number): void {
    if (this.termsDue(market, currentSlot)) {
      this.applyTerms(market, market.pending);
      market.pending.activationSlot = 0;
    }
  }

  private applyTerms(market: MarketState, terms: MarketTerms): void {
    market.maxLeverageBps = terms.maxLeverageBps;
    market.maintenanceMarginBps = terms.maintenanceMarginBps;
    market.liquidationFeeBps = terms.liquidationFeeBps;
    market.fundingBps = terms.fundingBps;
    market.fundingIntervalSlots = terms.fundingIntervalSlots;
    market.fundingRemainder = 0;
  }

  private effectiveLeverage(market: MarketTerms, requestedLeverageBps: number): number {
    if (requestedLeverageBps < 0) {
      throw new Error("invalid leverage");
    }
    const effective = requestedLeverageBps === 0 ? market.maxLeverageBps : requestedLeverageBps;
    if (effective > market.maxLeverageBps) {
      throw new Error("max leverage exceeded");
    }
    return effective;
  }

  private freshMarketOracle(market: MarketState, currentSlot: number): OraclePrices {
    if (market.lastMarkPriceBps <= 0 || market.lastIndexPriceBps <= 0 || market.lastOracleAttestationHash <= 0) {
      throw new Error("market oracle missing");
    }
    if (currentSlot < market.lastOracleSlot) {
      throw new Error("oracle slot invalid");
    }
    if (currentSlot - market.lastOracleSlot > market.oracleStaleSlots) {
      throw new Error("oracle stale");
    }
    return { markPriceBps: market.lastMarkPriceBps, indexPriceBps: market.lastIndexPriceBps };
  }

  // `assert_market_accepts_risk`, in the contract's order.
  private assertMarketAcceptsRisk(market: MarketState, projectedOpenInterest: number): void {
    if (!market.active) {
      throw new Error("market paused");
    }
    if (this.automationBacklogCap > 0 && this.automationBacklog > this.automationBacklogCap) {
      throw new Error("engine backlog");
    }
    if (market.backlogLimit > 0 && market.queuedLiquidations > market.backlogLimit) {
      throw new Error("market backlog");
    }
    if (market.guardFlags !== 0) {
      throw new Error("market guarded");
    }
    if (
      market.utilisationClampBps > 0
      && ceilDiv(projectedOpenInterest * BPS, market.openInterestCap) > market.utilisationClampBps
    ) {
      throw new Error("utilisation clamp");
    }
    if (market.liquidationStressLimit > 0 && market.queuedLiquidations > market.liquidationStressLimit) {
      throw new Error("liquidation stress");
    }
    if (projectedOpenInterest > market.openInterestCap) {
      throw new Error("open interest cap");
    }
  }

  private assertRiskOn(): void {
    if (this.withdrawalOnly) {
      throw new Error("withdrawal-only mode");
    }
    if (this.automationSafeMode) {
      throw new Error("engine safe mode");
    }
  }

  // `assert_market_risk_params`, shared by registration and updates.
  private assertMarketRiskParams(params: MarketUpdate): void {
    if (params.maxLeverageBps <= BPS) {
      throw new Error("invalid leverage cap");
    }
    // Strictly below the initial margin fraction of the leverage cap, so a position opened at
    // the cap starts above maintenance.
    if (params.maintenanceMarginBps <= 0 || params.maintenanceMarginBps * params.maxLeverageBps >= 100_000_000) {
      throw new Error("invalid maintenance margin");
    }
    // The fee is a fraction of the liquidated position's margin.
    if (params.liquidationFeeBps < 0 || params.liquidationFeeBps > params.maintenanceMarginBps) {
      throw new Error("invalid liquidation fee");
    }
    if (params.openInterestCap <= 0) {
      throw new Error("invalid open interest cap");
    }
    // At most the whole premium of the mark over the index for each interval.
    if (params.fundingBps < 0 || params.fundingBps > BPS) {
      throw new Error("invalid funding rate");
    }
    if (params.fundingIntervalSlots < 0) {
      throw new Error("invalid funding cadence");
    }
    if (params.oracleStaleSlots < 0) {
      throw new Error("invalid oracle stale slots");
    }
    if (params.backlogLimit < 0) {
      throw new Error("invalid backlog limit");
    }
    if (params.utilisationClampBps < 0 || params.utilisationClampBps > BPS) {
      throw new Error("invalid utilisation clamp");
    }
    if (params.liquidationStressLimit < 0) {
      throw new Error("invalid liquidation stress limit");
    }
    if (params.guardFlags < 0) {
      throw new Error("invalid guard flags");
    }
  }

  private collectCollateral(amount: number): void {
    this.assertPositive(amount, "collateral");
    this.collateralPoolBalance += amount;
  }

  private reserveMargin(amount: number): void {
    if (amount < 0) {
      throw new Error("invalid margin");
    }
    const nextReserved = this.reservedMargin + amount;
    if (nextReserved > this.collateralPoolBalance) {
      throw new Error("collateral pool settle");
    }
    this.reservedMargin = nextReserved;
  }

  private releaseMarginReserve(amount: number): void {
    if (amount < 0 || amount > this.reservedMargin) {
      throw new Error("collateral pool settle");
    }
    this.reservedMargin -= amount;
  }

  private settleCollateral(amount: number): number {
    this.assertNonNegative(amount, "collateral settlement");
    const settled = Math.min(amount, this.collateralPoolBalance);
    this.collateralPoolBalance -= settled;
    this.settledCollateral += settled;
    return settled;
  }

  private collateralSurplus(): number {
    if (this.collateralPoolBalance < this.reservedMargin) {
      throw new Error("collateral pool settle");
    }
    return this.collateralPoolBalance - this.reservedMargin;
  }

  // The surplus less every market's funding balance.
  private generalSurplus(): number {
    const general = this.collateralSurplus() - this.fundingBalanceTotal;
    if (general < 0) {
      throw new Error("collateral pool settle");
    }
    return general;
  }

  private ownerWithdrawableSurplus(): number {
    return Math.max(this.generalSurplus() - this.fundingOwedTotal, 0);
  }

  private positionPayoutBudget(margin: number): number {
    if (margin < 0) {
      throw new Error("invalid margin");
    }
    return margin + this.generalSurplus();
  }

  private appendActivePosition(marketId: number, positionId: number): void {
    const slots = this.mustActiveSlots(marketId);
    const position = this.mustPosition(positionId);
    position.activeSlot = slots.length;
    slots.push(positionId);
  }

  // `remove_active_position`: the last position moves into the freed slot, and a cursor that
  // pointed at it follows it.
  private removeActivePosition(marketId: number, positionId: number): void {
    const slots = this.mustActiveSlots(marketId);
    const position = this.mustPosition(positionId);
    const slot = position.activeSlot;
    if (slots.length === 0 || slot < 0 || slot >= slots.length) {
      position.activeSlot = -1;
      return;
    }
    const lastSlot = slots.length - 1;
    if (slot !== lastSlot) {
      const movedPositionId = slots[lastSlot];
      slots[slot] = movedPositionId;
      this.mustPosition(movedPositionId).activeSlot = slot;
    }
    slots.pop();
    position.activeSlot = -1;
    const market = this.mustMarket(marketId);
    if (lastSlot <= 0) {
      market.scanCursor = 0;
    } else if (market.scanCursor === lastSlot && slot !== lastSlot) {
      market.scanCursor = slot;
    } else if (market.scanCursor >= lastSlot) {
      market.scanCursor = 0;
    }
  }

  private assertOwner(position: PositionState, owner: string): void {
    if (position.owner !== owner) {
      throw new Error("position owner mismatch");
    }
  }

  private assertPositive(value: number, name: string): void {
    if (!Number.isSafeInteger(value) || value <= 0) {
      throw new Error(`${name} invalid`);
    }
  }

  private assertNonNegative(value: number, name: string): void {
    if (!Number.isSafeInteger(value) || value < 0) {
      throw new Error(`${name} invalid`);
    }
  }

  private mustActiveSlots(marketId: number): number[] {
    const slots = this.activePositions.get(marketId);
    if (!slots) {
      throw new Error(`market ${marketId} active slots missing`);
    }
    return slots;
  }

  private mustMarket(marketId: number): MarketState {
    const market = this.markets.get(marketId);
    if (!market) {
      throw new Error(`market ${marketId} missing`);
    }
    return market;
  }

  private mustPosition(positionId: number): PositionState {
    const position = this.positions.get(positionId);
    if (!position) {
      throw new Error(`position ${positionId} missing`);
    }
    return position;
  }

  private mustOpenPosition(positionId: number): PositionState {
    const position = this.mustPosition(positionId);
    if (position.status !== "open") {
      throw new Error(`position ${positionId} not open`);
    }
    return position;
  }

  private mustManageablePosition(positionId: number): PositionState {
    const position = this.mustPosition(positionId);
    if (position.status !== "open" && position.status !== "queued") {
      throw new Error(`position ${positionId} not manageable`);
    }
    return position;
  }
}
