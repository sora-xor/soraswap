import { writeTelemetrySnapshot } from "../shared/telemetry";

// Model of `contracts/options/factory.ko`. A series' writer posts its collateral and
// receives its premiums; a buyer pays the premium only and the position reserves writer
// collateral. What a payout does not use returns to the writer, and the factory takes no
// fee. The custody balance is the reserved collateral plus the writers' free balances.

export type OptionKind = "shout" | "outperformance";

export type OptionsFactoryConfig = {
  oracleStaleSlots: number;
};

export type OptionsTreasuryState = {
  balance: number;
  reservedCollateral: number;
  writerFreeCollateral: number;
  // What the custody account holds above reserved collateral and writers' balances.
  surplus: number;
  premiumAccrued: number;
  settledPayouts: number;
};

// `series_collateral`: status, whether the round has a writer, the writer, the writer's free
// balance and the shout final mark.
export type SeriesCollateralState = {
  status: SeriesStatus;
  hasWriter: boolean;
  writer: string | undefined;
  freeCollateral: number;
  finalMarkBps: number;
};

// 0 closed, 1 open, 2 expired, 3 settled in the contract.
type SeriesStatus = "closed" | "open" | "expired" | "settled";

type SeriesState = {
  seriesId: number;
  kind: OptionKind;
  status: SeriesStatus;
  maxNotional: number;
  premiumBps: number;
  collateralMultiplierBps: number;
  expirySlot: number;
  strikeBps: number;
  openNotional: number;
  utilisationBps: number;
  bumpActivateBps: number;
  bumpDeactivateBps: number;
  bumpActive: boolean;
  pauseThresholdBps: number;
  bumpPercentBps: number;
  lastSettlementSlot: number;
  // Kept across rounds as the replay floor for the next round's result.
  oracleSlot: number;
  attestationHash: number;
  finalMark: number;
  finalQuoteMark: number;
  finalBaseReturnBps: number;
  finalQuoteReturnBps: number;
  finalMarkBps: number;
  settlementReady: boolean;
  writer: string | undefined;
  freeCollateral: number;
};

type PositionState = {
  positionId: number;
  owner: string;
  seriesId: number;
  kind: OptionKind;
  notional: number;
  premiumPaid: number;
  collateralLocked: number;
  status: "active" | "closed";
  recordedPayout: number;
  settlementReady: boolean;
  shoutFloorBps: number;
  lastOracleMarkBps: number;
  lastOracleSlot: number;
  lastAttestationHash: number;
};

const MAX_LIVE_SERIES = 64;

export class OptionsFactoryModel {
  private readonly series = new Map<number, SeriesState>();
  private readonly positions = new Map<number, PositionState>();
  private nextPositionId = 1;
  private liveSeries = 0;
  private withdrawalOnly = true;
  private automationBacklogCap = 0;
  private automationBacklog = 0;
  private automationSafeMode = false;
  // The custody account's settlement-asset balance.
  private balance = 0;
  private reservedCollateral = 0;
  private writerFreeCollateral = 0;
  private premiumAccrued = 0;
  private settledPayouts = 0;

  constructor(private readonly config: OptionsFactoryConfig) {
    if (config.oracleStaleSlots < 0) {
      throw new Error("invalid oracle stale slots");
    }
  }

  exitWithdrawalOnly(): void {
    this.withdrawalOnly = false;
  }

  enterWithdrawalOnly(): void {
    this.withdrawalOnly = true;
  }

  syncAutomation(backlogCap: number, safeMode: boolean): void {
    this.assertNonNegative(backlogCap, "automation backlog cap");
    if (this.automationBacklog > backlogCap) {
      throw new Error("automation backlog exceeds cap");
    }
    this.automationBacklogCap = backlogCap;
    this.automationSafeMode = safeMode;
  }

  heartbeat(backlog: number, safeMode: boolean): void {
    this.assertNonNegative(backlog, "automation backlog");
    if (backlog > this.automationBacklogCap) {
      throw new Error("automation backlog exceeds cap");
    }
    this.automationBacklog = backlog;
    this.automationSafeMode = safeMode;
  }

  // `sync_series`: a new or closed series takes a live slot. On an existing series it starts a
  // new round: refused while a position of the previous round is open, it pays the previous
  // writer its whole free balance, clears the writer and the previous result, and keeps the
  // oracle slot as the replay floor.
  syncSeries(
    seriesId: number,
    input: {
      kind: OptionKind;
      maxNotional: number;
      premiumBps: number;
      collateralMultiplierBps: number;
      expirySlot: number;
      strikeBps: number;
    },
    currentSlot: number
  ): void {
    this.assertPositive(input.maxNotional, "max notional");
    if (input.premiumBps <= 0 || input.premiumBps > 10_000) {
      throw new Error("invalid premium");
    }
    if (input.collateralMultiplierBps < 10_000) {
      throw new Error("invalid collateral");
    }
    if (input.expirySlot <= currentSlot) {
      throw new Error("invalid expiry");
    }
    if (input.strikeBps <= 0) {
      throw new Error("invalid strike");
    }
    const prior = this.series.get(seriesId);
    if (prior) {
      if (prior.openNotional !== 0) {
        throw new Error("series capacity");
      }
      this.refundWriter(prior);
    }
    if (!prior || prior.status === "closed") {
      if (this.liveSeries >= MAX_LIVE_SERIES) {
        throw new Error("series limit");
      }
      this.liveSeries += 1;
    }
    this.series.set(seriesId, {
      seriesId,
      ...input,
      status: "open",
      openNotional: 0,
      utilisationBps: 0,
      bumpActive: false,
      bumpActivateBps: prior?.bumpActivateBps ?? 8_000,
      bumpDeactivateBps: prior?.bumpDeactivateBps ?? 6_000,
      pauseThresholdBps: prior?.pauseThresholdBps ?? 9_500,
      bumpPercentBps: prior?.bumpPercentBps ?? 1_500,
      lastSettlementSlot: 0,
      oracleSlot: prior?.oracleSlot ?? -1,
      attestationHash: 0,
      finalMark: 0,
      finalQuoteMark: 0,
      finalBaseReturnBps: 0,
      finalQuoteReturnBps: 0,
      finalMarkBps: 0,
      settlementReady: false,
      writer: undefined,
      freeCollateral: 0
    });
  }

  configureUtilisationGuard(
    seriesId: number,
    input: {
      bumpActivateBps: number;
      bumpDeactivateBps: number;
      pauseThresholdBps: number;
      bumpPercentBps: number;
    }
  ): void {
    const series = this.mustSeries(seriesId);
    if (
      input.bumpActivateBps < 0 || input.bumpActivateBps > 10_000 ||
      input.bumpDeactivateBps < 0 || input.bumpDeactivateBps > input.bumpActivateBps ||
      input.pauseThresholdBps < input.bumpActivateBps || input.pauseThresholdBps > 10_000 ||
      input.bumpPercentBps < 0 || input.bumpPercentBps > 10_000
    ) {
      throw new Error("invalid utilisation guard");
    }
    Object.assign(series, input);
    this.updateUtilisation(series, series.utilisationBps);
  }

  // `fund_series_collateral`: the first account to fund a round is its writer; no other
  // account can fund it while the writer has a free balance or an open position.
  fundSeriesCollateral(caller: string, seriesId: number, amount: number, currentSlot: number): number {
    this.assertRiskOn();
    const series = this.assertSeriesOpen(seriesId, currentSlot);
    this.assertPositive(amount, "collateral");
    const writer = series.writer ?? caller;
    if (writer !== caller) {
      throw new Error("writer mismatch");
    }
    series.writer = writer;
    this.balance += amount;
    this.creditWriter(series, amount);
    return series.freeCollateral;
  }

  // `withdraw_series_collateral`: the writer takes free balance (collateral no open position
  // reserves, premiums, and collateral settlements released). Available in every mode.
  withdrawSeriesCollateral(caller: string, seriesId: number, amount: number, currentSlot: number): number {
    this.assertPositive(amount, "collateral");
    const series = this.mustSeries(seriesId);
    if (series.writer !== caller) {
      throw new Error("writer mismatch");
    }
    this.debitWriter(series, amount);
    this.balance -= amount;
    this.releaseIdleSeries(series, currentSlot);
    return series.freeCollateral;
  }

  // `close_series`: anyone can close an expired series with no open position; its writer is
  // paid what is left and its live slot is freed.
  closeSeries(seriesId: number, currentSlot: number): void {
    const series = this.mustSeries(seriesId);
    if (series.status === "closed") {
      throw new Error("series inactive");
    }
    if (currentSlot < series.expirySlot) {
      throw new Error("series not expired");
    }
    if (series.openNotional !== 0) {
      throw new Error("series capacity");
    }
    this.refundWriter(series);
    this.releaseIdleSeries(series, currentSlot);
  }

  buyShout(owner: string, seriesId: number, notional: number, currentSlot: number): number {
    return this.buyPosition(owner, seriesId, "shout", notional, currentSlot);
  }

  buyOutperformance(owner: string, seriesId: number, notional: number, currentSlot: number): number {
    return this.buyPosition(owner, seriesId, "outperformance", notional, currentSlot);
  }

  publishShoutMark(
    positionId: number,
    markPriceBps: number,
    oracleSlot: number,
    attestationHash: number,
    currentSlot: number
  ): void {
    const position = this.mustPosition(positionId);
    if (position.kind !== "shout") {
      throw new Error("position kind mismatch");
    }
    if (position.status !== "active") {
      throw new Error("position inactive");
    }
    // After expiry only the series' final mark can raise what is owed.
    if (currentSlot >= this.mustSeries(position.seriesId).expirySlot) {
      throw new Error("series expired");
    }
    if (markPriceBps < 0) {
      throw new Error("invalid mark");
    }
    this.assertOraclePublication(oracleSlot, position.lastOracleSlot, attestationHash, currentSlot);
    position.shoutFloorBps = Math.max(position.shoutFloorBps, markPriceBps);
    position.lastOracleMarkBps = markPriceBps;
    position.lastOracleSlot = oracleSlot;
    position.lastAttestationHash = attestationHash;
  }

  settleOutperformanceSeries(
    seriesId: number,
    input: {
      finalMark: number;
      finalQuoteMark: number;
      baseReturnBps: number;
      quoteReturnBps: number;
      oracleSlot: number;
      attestationHash: number;
    },
    currentSlot: number
  ): void {
    this.applySeriesSettlement(seriesId, "outperformance", { ...input, finalMarkBps: 0 }, currentSlot);
  }

  // `settle_shout_series`: the final mark of a shout series, published once after its expiry.
  settleShoutSeries(
    seriesId: number,
    input: { finalMarkBps: number; oracleSlot: number; attestationHash: number },
    currentSlot: number
  ): void {
    this.applySeriesSettlement(seriesId, "shout", {
      finalMark: 0,
      finalQuoteMark: 0,
      baseReturnBps: 0,
      quoteReturnBps: 0,
      ...input
    }, currentSlot);
  }

  exerciseShoutPosition(owner: string, positionId: number, currentSlot: number): number {
    const position = this.mustPosition(positionId);
    this.assertOwner(position, owner);
    if (position.kind !== "shout") {
      throw new Error("position kind mismatch");
    }
    if (position.status !== "active") {
      throw new Error("position inactive");
    }
    // A shout is exercised before expiry; after it the final mark settles the position.
    if (currentSlot >= this.mustSeries(position.seriesId).expirySlot) {
      throw new Error("series expired");
    }
    if (position.lastAttestationHash <= 0) {
      throw new Error("attestation missing");
    }
    this.assertOracleFresh(position.lastOracleSlot, currentSlot);
    return this.closePosition(position, this.shoutPayout(position, position.lastOracleMarkBps), currentSlot);
  }

  // The owner's form of the expiry settlement of an outperformance position.
  exerciseOutperformancePosition(owner: string, positionId: number, currentSlot: number): number {
    const position = this.mustPosition(positionId);
    this.assertOwner(position, owner);
    if (position.kind !== "outperformance") {
      throw new Error("position kind mismatch");
    }
    return this.settleAtSeriesResult(position, currentSlot);
  }

  // `settle_expired_position`: anyone settles an open position of either kind once its
  // series has its final result; it needs no publication for the position.
  settleExpiredPosition(positionId: number, currentSlot: number): number {
    return this.settleAtSeriesResult(this.mustPosition(positionId), currentSlot);
  }

  runNativeLifecycle(currentSlot: number): number {
    let processed = 0;
    for (const series of this.series.values()) {
      if (series.status === "open" && currentSlot >= series.expirySlot) {
        series.status = "expired";
      }
      processed += 1;
    }
    return processed;
  }

  // Assets sent to the custody account outside the entry points: the only surplus there is.
  receiveDirectTransfer(amount: number): OptionsTreasuryState {
    this.assertPositive(amount, "transfer");
    this.balance += amount;
    return this.treasuryState();
  }

  // `withdraw_surplus`: only what custody holds above reserved collateral and the writers'
  // free balances. Collateral and premiums are never surplus.
  withdrawSurplus(amount: number): OptionsTreasuryState {
    this.assertPositive(amount, "surplus withdrawal");
    if (this.balance < this.reservedCollateral + this.writerFreeCollateral + amount) {
      throw new Error("insufficient reserve");
    }
    this.balance -= amount;
    return this.treasuryState();
  }

  treasuryState(): OptionsTreasuryState {
    const owed = this.reservedCollateral + this.writerFreeCollateral;
    return {
      balance: this.balance,
      reservedCollateral: this.reservedCollateral,
      writerFreeCollateral: this.writerFreeCollateral,
      surplus: Math.max(this.balance - owed, 0),
      premiumAccrued: this.premiumAccrued,
      settledPayouts: this.settledPayouts
    };
  }

  seriesCollateral(seriesId: number): SeriesCollateralState {
    const series = this.mustSeries(seriesId);
    return {
      status: series.status,
      hasWriter: series.writer !== undefined,
      writer: series.writer,
      freeCollateral: series.freeCollateral,
      finalMarkBps: series.finalMarkBps
    };
  }

  liveSeriesCount(): number {
    return this.liveSeries;
  }

  seriesState(seriesId: number): SeriesState {
    return { ...this.mustSeries(seriesId) };
  }

  positionState(positionId: number): PositionState {
    return { ...this.mustPosition(positionId) };
  }

  // Custody holds exactly the reserved collateral plus the writers' free balances, plus any
  // direct transfer; the reservation is the sum of open positions' collateral.
  assertInvariant(): void {
    if (this.balance < 0 || this.reservedCollateral < 0 || this.writerFreeCollateral < 0) {
      throw new Error("options reserve invariant");
    }
    if (this.balance < this.reservedCollateral + this.writerFreeCollateral) {
      throw new Error("options reserve invariant");
    }
    const positionReserve = [...this.positions.values()]
      .filter((position) => position.status === "active")
      .reduce((total, position) => total + position.collateralLocked, 0);
    if (positionReserve !== this.reservedCollateral) {
      throw new Error("options collateral mismatch");
    }
    const writerBalances = [...this.series.values()].reduce((total, series) => total + series.freeCollateral, 0);
    if (writerBalances !== this.writerFreeCollateral) {
      throw new Error("options writer balance mismatch");
    }
    const live = [...this.series.values()].filter((series) => series.status !== "closed").length;
    if (live !== this.liveSeries) {
      throw new Error("options live series mismatch");
    }
  }

  static runScenario(): ReturnType<typeof writeTelemetrySnapshot>["payload"] {
    const options = new OptionsFactoryModel({ oracleStaleSlots: 4 });
    options.syncAutomation(8, false);
    options.heartbeat(2, false);
    options.exitWithdrawalOnly();
    options.syncSeries(1, {
      kind: "shout",
      maxNotional: 30_000,
      premiumBps: 450,
      collateralMultiplierBps: 10_000,
      expirySlot: 40,
      strikeBps: 10_200
    }, 10);
    options.syncSeries(2, {
      kind: "outperformance",
      maxNotional: 20_000,
      premiumBps: 600,
      collateralMultiplierBps: 10_000,
      expirySlot: 40,
      strikeBps: 10_000
    }, 10);
    options.fundSeriesCollateral("writer-a", 1, 10_000, 11);
    options.fundSeriesCollateral("writer-b", 2, 5_000, 11);

    const shoutPosition = options.buyShout("alice", 1, 6_000, 20);
    const outperformancePosition = options.buyOutperformance("bob", 2, 5_000, 20);
    options.publishShoutMark(shoutPosition, 11_400, 30, 301, 31);
    const shoutPayout = options.exerciseShoutPosition("alice", shoutPosition, 32);
    options.settleOutperformanceSeries(2, {
      finalMark: 18_000,
      finalQuoteMark: 10_500,
      baseReturnBps: 18_000,
      quoteReturnBps: 10_500,
      oracleSlot: 40,
      attestationHash: 402
    }, 40);
    const outperformancePayout = options.exerciseOutperformancePosition("bob", outperformancePosition, 40);

    const stalePosition = options.buyShout("carol", 1, 4_000, 35);
    let staleOracleRejected = false;
    try {
      options.publishShoutMark(stalePosition, 10_400, 30, 501, 39);
    } catch {
      staleOracleRejected = true;
    }
    options.publishShoutMark(stalePosition, 10_000, 39, 502, 39);
    options.exerciseShoutPosition("carol", stalePosition, 39);
    const writerBalances = {
      shout: options.seriesCollateral(1).freeCollateral,
      outperformance: options.seriesCollateral(2).freeCollateral
    };
    // After expiry the writers take everything back, which closes both series.
    options.withdrawSeriesCollateral("writer-a", 1, writerBalances.shout, 41);
    options.withdrawSeriesCollateral("writer-b", 2, writerBalances.outperformance, 41);
    options.assertInvariant();

    const payload = {
      shoutSeries: options.seriesState(1),
      outperformanceSeries: options.seriesState(2),
      shoutPosition: options.positionState(shoutPosition),
      outperformancePosition: options.positionState(outperformancePosition),
      shoutPayoff: {
        shoutFloorBps: options.positionState(shoutPosition).shoutFloorBps,
        payout: shoutPayout
      },
      outperformanceSettlement: {
        baseReturnBps: options.seriesState(2).finalBaseReturnBps,
        quoteReturnBps: options.seriesState(2).finalQuoteReturnBps,
        payout: outperformancePayout
      },
      writerBalances,
      liveSeries: options.liveSeriesCount(),
      staleOracleRejected,
      treasury: options.treasuryState()
    };

    writeTelemetrySnapshot("options_factory", payload);
    return payload;
  }

  private buyPosition(
    owner: string,
    seriesId: number,
    expectedKind: OptionKind,
    notional: number,
    currentSlot: number
  ): number {
    this.assertRiskOn();
    const series = this.assertSeriesOpen(seriesId, currentSlot);
    if (series.kind !== expectedKind) {
      throw new Error("position kind mismatch");
    }
    this.assertPositive(notional, "notional");
    const nextOpen = series.openNotional + notional;
    if (nextOpen > series.maxNotional) {
      throw new Error("series capacity");
    }
    const nextUtilisation = this.utilisationBps(series, nextOpen);
    if (nextUtilisation > series.pauseThresholdBps) {
      throw new Error("series paused by guard");
    }
    if (this.nextPositionId >= 1_000_000_000) {
      throw new Error("position limit");
    }
    const premium = this.requiredPremium(series, notional);
    const collateral = Math.floor((notional * series.collateralMultiplierBps) / 10_000);
    if (premium <= 0) {
      throw new Error("invalid premium");
    }
    if (collateral < notional) {
      throw new Error("invalid collateral");
    }
    // The writer's free collateral backs the position; the buyer pays the premium only, and
    // it is the writer's.
    this.debitWriter(series, collateral);
    this.reservedCollateral += collateral;
    this.balance += premium;
    this.creditWriter(series, premium);
    if (this.balance < this.reservedCollateral + this.writerFreeCollateral) {
      throw new Error("insufficient reserve");
    }

    const positionId = this.nextPositionId++;
    this.premiumAccrued += premium;
    series.openNotional = nextOpen;
    this.updateUtilisation(series, nextUtilisation);
    this.positions.set(positionId, {
      positionId,
      owner,
      seriesId,
      kind: expectedKind,
      notional,
      premiumPaid: premium,
      collateralLocked: collateral,
      status: "active",
      recordedPayout: 0,
      settlementReady: false,
      shoutFloorBps: 0,
      lastOracleMarkBps: 0,
      lastOracleSlot: -1,
      lastAttestationHash: 0
    });
    return positionId;
  }

  private applySeriesSettlement(
    seriesId: number,
    expectedKind: OptionKind,
    input: {
      finalMark: number;
      finalQuoteMark: number;
      baseReturnBps: number;
      quoteReturnBps: number;
      finalMarkBps: number;
      oracleSlot: number;
      attestationHash: number;
    },
    currentSlot: number
  ): void {
    const series = this.mustSeries(seriesId);
    if (currentSlot < series.expirySlot) {
      throw new Error("series not expired");
    }
    if (series.status !== "open" && series.status !== "expired") {
      throw new Error("series inactive");
    }
    if (input.finalMark < 0 || input.finalQuoteMark < 0 || input.finalMarkBps < 0) {
      throw new Error("invalid mark");
    }
    if (
      input.baseReturnBps < -1_000_000 || input.baseReturnBps > 1_000_000 ||
      input.quoteReturnBps < -1_000_000 || input.quoteReturnBps > 1_000_000
    ) {
      throw new Error("invalid mark");
    }
    this.assertOraclePublication(input.oracleSlot, series.oracleSlot, input.attestationHash, currentSlot);
    if (series.kind !== expectedKind) {
      throw new Error("position kind mismatch");
    }
    series.status = "settled";
    series.lastSettlementSlot = currentSlot;
    series.oracleSlot = input.oracleSlot;
    series.attestationHash = input.attestationHash;
    series.finalMark = input.finalMark;
    series.finalQuoteMark = input.finalQuoteMark;
    series.finalBaseReturnBps = input.baseReturnBps;
    series.finalQuoteReturnBps = input.quoteReturnBps;
    series.finalMarkBps = input.finalMarkBps;
    series.settlementReady = true;
  }

  private settleAtSeriesResult(position: PositionState, currentSlot: number): number {
    if (position.status !== "active") {
      throw new Error("position inactive");
    }
    const series = this.mustSeries(position.seriesId);
    if (!series.settlementReady) {
      throw new Error("series not expired");
    }
    if (position.kind === "outperformance") {
      const positiveDifference = Math.max(series.finalBaseReturnBps - series.finalQuoteReturnBps, 0);
      const desiredPayout = Math.floor(
        (position.notional * positiveDifference * series.collateralMultiplierBps) / 100_000_000
      );
      return this.closePosition(position, desiredPayout, currentSlot);
    }
    // A shout position is owed its best locked level or the final mark, whichever is higher,
    // over the strike.
    return this.closePosition(position, this.shoutPayout(position, series.finalMarkBps), currentSlot);
  }

  private shoutPayout(position: PositionState, markPriceBps: number): number {
    const series = this.mustSeries(position.seriesId);
    const intrinsicBps = Math.max(position.shoutFloorBps, markPriceBps) - series.strikeBps;
    return intrinsicBps <= 0 ? 0 : Math.floor((position.notional * intrinsicBps) / 10_000);
  }

  // A payout is capped at the position's collateral; the rest of the collateral goes back to
  // the writer's free balance.
  private closePosition(position: PositionState, desiredPayout: number, currentSlot: number): number {
    const collateral = position.collateralLocked;
    if (this.reservedCollateral < collateral) {
      throw new Error("reserve invariant");
    }
    const payout = Math.min(desiredPayout, collateral);
    if (this.balance < payout) {
      throw new Error("insufficient reserve");
    }
    const series = this.mustSeries(position.seriesId);
    this.balance -= payout;
    this.reservedCollateral -= collateral;
    this.creditWriter(series, collateral - payout);
    this.settledPayouts += payout;
    position.collateralLocked = 0;
    position.recordedPayout = payout;
    position.settlementReady = true;
    position.status = "closed";
    if (series.openNotional < position.notional) {
      throw new Error("series index corrupt");
    }
    series.openNotional -= position.notional;
    this.updateUtilisation(series, this.utilisationBps(series, series.openNotional));
    this.releaseIdleSeries(series, currentSlot);
    return payout;
  }

  private creditWriter(series: SeriesState, amount: number): void {
    series.freeCollateral += amount;
    this.writerFreeCollateral += amount;
  }

  private debitWriter(series: SeriesState, amount: number): void {
    if (series.freeCollateral < amount) {
      throw new Error("insufficient collateral");
    }
    if (this.writerFreeCollateral < amount) {
      throw new Error("reserve invariant");
    }
    series.freeCollateral -= amount;
    this.writerFreeCollateral -= amount;
  }

  // Pays the writer's whole free balance to the writer and vacates the seat.
  private refundWriter(series: SeriesState): void {
    const free = series.freeCollateral;
    if (free > 0) {
      this.debitWriter(series, free);
      this.balance -= free;
    }
    series.writer = undefined;
  }

  // A series with no open position and no writer balance has no writer; once it has also
  // expired it gives up its live slot.
  private releaseIdleSeries(series: SeriesState, currentSlot: number): void {
    if (series.openNotional > 0 || series.freeCollateral > 0) {
      return;
    }
    series.writer = undefined;
    if (series.status !== "closed" && currentSlot >= series.expirySlot) {
      if (this.liveSeries <= 0) {
        throw new Error("series index corrupt");
      }
      series.status = "closed";
      this.liveSeries -= 1;
    }
  }

  private updateUtilisation(series: SeriesState, utilisation: number): void {
    series.utilisationBps = utilisation;
    if (series.bumpActivateBps > 0 && utilisation >= series.bumpActivateBps) {
      series.bumpActive = true;
    } else if (series.bumpActivateBps === 0 || utilisation <= series.bumpDeactivateBps) {
      series.bumpActive = false;
    }
  }

  private requiredPremium(series: SeriesState, notional: number): number {
    const basePremium = Math.floor((notional * series.premiumBps) / 10_000);
    if (series.bumpActive) {
      return basePremium + Math.floor((basePremium * series.bumpPercentBps) / 10_000);
    }
    return basePremium;
  }

  private utilisationBps(series: SeriesState, openNotional: number): number {
    return Math.ceil((openNotional * 10_000) / series.maxNotional);
  }

  private assertSeriesOpen(seriesId: number, currentSlot: number): SeriesState {
    const series = this.mustSeries(seriesId);
    if (series.status !== "open") {
      throw new Error("series inactive");
    }
    if (currentSlot >= series.expirySlot) {
      throw new Error("series expired");
    }
    return series;
  }

  private assertOraclePublication(
    oracleSlot: number,
    priorOracleSlot: number,
    attestationHash: number,
    currentSlot: number
  ): void {
    if (attestationHash <= 0) {
      throw new Error("attestation missing");
    }
    this.assertOracleFresh(oracleSlot, currentSlot);
    if (oracleSlot <= priorOracleSlot) {
      throw new Error("oracle slot replay");
    }
  }

  private assertOracleFresh(oracleSlot: number, currentSlot: number): void {
    if (oracleSlot < 0 || currentSlot < oracleSlot) {
      throw new Error("invalid oracle slot");
    }
    if (currentSlot - oracleSlot > this.config.oracleStaleSlots) {
      throw new Error("oracle stale");
    }
  }

  private assertRiskOn(): void {
    if (this.withdrawalOnly) {
      throw new Error("withdrawal-only mode");
    }
    if (this.automationSafeMode || this.automationBacklog > this.automationBacklogCap) {
      throw new Error("options automation unsafe");
    }
  }

  private assertOwner(position: PositionState, owner: string): void {
    if (position.owner !== owner) {
      throw new Error("position owner mismatch");
    }
  }

  private assertPositive(value: number, name: string): void {
    if (!Number.isFinite(value) || value <= 0) {
      throw new Error(`${name} invalid`);
    }
  }

  private assertNonNegative(value: number, name: string): void {
    if (!Number.isFinite(value) || value < 0) {
      throw new Error(`${name} invalid`);
    }
  }

  private mustSeries(seriesId: number): SeriesState {
    const series = this.series.get(seriesId);
    if (!series) {
      throw new Error(`series ${seriesId} missing`);
    }
    return series;
  }

  private mustPosition(positionId: number): PositionState {
    const position = this.positions.get(positionId);
    if (!position) {
      throw new Error(`position ${positionId} missing`);
    }
    return position;
  }
}
