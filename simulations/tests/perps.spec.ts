import {
  MarketConfig,
  MarketOraclePublication,
  MarketUpdate,
  PerpsEngineModel,
  requiredInitialMargin,
  requiredMaintenanceMargin,
  unrealizedPnl
} from "../perps/engine";

const baseMarket: MarketConfig = {
  asset: "xor#universal",
  maxLeverageBps: 50_000,
  maintenanceMarginBps: 500,
  liquidationFeeBps: 500,
  openInterestCap: 1_000_000,
  fundingBps: 0,
  fundingIntervalSlots: 4,
  oracleStaleSlots: 4,
  backlogLimit: 0,
  utilisationClampBps: 0,
  liquidationStressLimit: 0
};

function oracle(slot: number, markPriceBps: number, indexPriceBps = markPriceBps): MarketOraclePublication {
  return {
    markPriceBps,
    indexPriceBps,
    confidenceBps: 10,
    oracleSlot: slot,
    currentSlot: slot,
    statusFlags: 0,
    attestationHash: 1_000 + slot
  };
}

function riskOnEngine(pool = 0): PerpsEngineModel {
  const engine = new PerpsEngineModel();
  engine.syncAutomation(10, false);
  engine.exitWithdrawalOnly();
  if (pool > 0) {
    engine.fundCollateralPool(pool);
  }
  return engine;
}

describe("Perps simulations", () => {
  test.each(["keeper", "native"])("%s visits the entire batch even when liquidations move the tail", (path) => {
    const engine = riskOnEngine();
    const marketId = engine.registerMarket(baseMarket, 0);
    engine.publishMarketOracle(marketId, oracle(1, 10_000));
    const ids = Array.from({ length: 4 }, () => engine.openPosition("alice", marketId, 1_000, 200, 0, 1));
    engine.publishMarketOracle(marketId, oracle(2, 8_200));
    const pass = (slot: number) => path === "keeper"
      ? engine.runLiquidationPass(marketId, 4, slot)
      : engine.runNativeLifecyclePass(marketId, 4, slot);
    expect(pass(2).queued).toBe(4);
    engine.addMargin("alice", ids[3], 21);
    expect(pass(3)).toEqual({ scanned: 4, queued: 0, recovered: 1, liquidated: 3 });
    expect(engine.position(ids[3])).toMatchObject({ status: "open", activeSlot: 0 });
    for (const id of ids.slice(0, 3)) {
      expect(engine.position(id)).toMatchObject({ status: "liquidated", lastKeeperReward: path === "keeper" ? 10 : 0 });
    }
    expect(engine.market(marketId)).toMatchObject({ openInterest: 1_000, queuedLiquidations: 0, scanCursor: 0 });
    engine.assertInvariant();
  });

  test("the next scan follows a moved position and wraps when its tail is closed", () => {
    const engine = riskOnEngine();
    const marketId = engine.registerMarket(baseMarket, 0);
    engine.publishMarketOracle(marketId, oracle(1, 10_000));
    const ids = Array.from({ length: 3 }, () => engine.openPosition("alice", marketId, 1_000, 200, 0, 1));
    expect(() => engine.runLiquidationPass(marketId, 1.5, 1)).toThrow("invalid scan size");
    expect(() => engine.runNativeLifecyclePass(marketId, NaN, 1)).toThrow("native scan size");
    expect(engine.market(marketId).scanCursor).toBe(0);
    engine.runLiquidationPass(marketId, 2, 1);
    engine.closePosition("alice", ids[0], 1);
    expect(engine.market(marketId).scanCursor).toBe(0);
    expect(engine.position(ids[2]).activeSlot).toBe(0);
    engine.runLiquidationPass(marketId, 1, 1);
    engine.closePosition("alice", ids[1], 1);
    expect(engine.market(marketId).scanCursor).toBe(0);
    engine.assertInvariant();
  });

  test.each(["remove", "modify"])("%s counts a partially paid receipt exactly once in equity", (path) => {
    const engine = riskOnEngine(10);
    const marketId = engine.registerMarket({ ...baseMarket, fundingBps: 1_000, fundingIntervalSlots: 0 }, 0);
    engine.publishMarketOracle(marketId, oracle(1, 10_000));
    const id = engine.openPosition("alice", marketId, 1_000, 220, 0, 1);
    engine.publishMarketOracle(marketId, oracle(2, 8_000, 12_000));
    engine.runNativeLifecyclePass(marketId, 4, 2);
    expect(engine.pendingFunding(id)).toBe(40);
    const withdraw = (amount: number) => path === "remove"
      ? engine.removeMargin("alice", id, amount, 2)
      : engine.modifyPosition("alice", id, 0, -amount, 0, 2);
    const before = engine.collateralPoolState();
    expect(() => withdraw(21)).toThrow("maintenance margin");
    expect(engine.collateralPoolState()).toEqual(before);
    expect(engine.position(id)).toMatchObject({ margin: 220, fundingAccrued: 0, fundingOwed: 0 });
    expect(withdraw(20).margin).toBe(210);
    expect(engine.position(id)).toMatchObject({ fundingAccrued: 10, fundingOwed: 30 });
    expect(engine.closePosition("alice", id, 2).payout).toBe(40);
    engine.assertInvariant();
  });

  test("an unsuccessful queued close leaves the funding payment pending", () => {
    const engine = riskOnEngine();
    const marketId = engine.registerMarket({ ...baseMarket, fundingBps: 1_000, fundingIntervalSlots: 0 }, 0);
    engine.publishMarketOracle(marketId, oracle(1, 10_000));
    const id = engine.openPosition("alice", marketId, 1_000, 200, 0, 1);
    engine.publishMarketOracle(marketId, oracle(2, 8_200, 7_200));
    expect(engine.runNativeLifecyclePass(marketId, 4, 2).queued).toBe(1);
    expect(() => engine.closePosition("alice", id, 2)).toThrow("position queued");
    expect(engine.pendingFunding(id)).toBe(-10);
    expect(engine.collateralPoolState()).toMatchObject({ reservedMargin: 200, fundingBalanceTotal: 0 });
    engine.addMargin("alice", id, 31);
    expect(engine.closePosition("alice", id, 2).payout).toBe(41);
    engine.assertInvariant();
  });

  test("a rejected order checks due terms but leaves them pending until a successful call", () => {
    const engine = riskOnEngine();
    const marketId = engine.registerMarket(baseMarket, 0);
    engine.updateMarket(marketId, { ...baseMarket, maxLeverageBps: 40_000, active: true, guardFlags: 0 }, 1);
    engine.publishMarketOracle(marketId, oracle(7_201, 10_000));
    expect(() => engine.openPosition("alice", marketId, 1_000, 200, 0, 7_201)).toThrow("initial margin");
    expect(engine.market(marketId)).toMatchObject({ maxLeverageBps: 50_000, pending: { activationSlot: 7_201 } });
    expect(engine.openPosition("alice", marketId, 1_000, 250, 0, 7_201)).toBe(1);
    expect(engine.market(marketId)).toMatchObject({ maxLeverageBps: 40_000, pending: { activationSlot: 0 } });
    engine.assertInvariant();
  });

  test("scenario covers stored oracle state, funding, liquidation, and local collateral accounting", () => {
    const payload = PerpsEngineModel.runScenario() as any;

    expect(payload.fundingCorrectness.fundingDeltaBps).toBe(15);
    // 1 bps by the open, then one slot in four at 15 bps. The long was open for the second only.
    expect(payload.fundingCorrectness.fundingIndex).toBe(4);
    // 8_000 * 15 / 10_000 = 12, owed by the long and settled out of its margin at the close.
    expect(payload.fundingCorrectness.fundingOwed).toBe(-3);
    expect(payload.fundingCorrectness.fundingSettled).toBe(-4);
    expect(payload.fundingCorrectness.payout).toBe(1_850 - 4 + 640);
    expect(payload.liquidationShock.queuePass.queued).toBe(1);
    expect(payload.liquidationShock.queuePass.liquidated).toBe(0);
    expect(payload.liquidationShock.recoverPass.recovered).toBe(1);
    expect(payload.liquidationShock.requeuePass.queued).toBe(1);
    expect(payload.liquidationShock.liquidationPass.liquidated).toBe(1);
    expect(payload.liquidationShock.reward).toBe(180);
    expect(payload.liquidationShock.ownerResidual).toBe(310);
    expect(payload.liquidationPosition.status).toBe("liquidated");
    expect(payload.markets.xor.queuedLiquidations).toBe(0);
    expect(payload.staleOracleRejected).toBe(true);
    expect(payload.collateralPool.reservedMargin).toBe(0);
    // No position is open, so no funding balance is owed to anyone.
    expect(payload.collateralPool.fundingBalanceTotal).toBe(0);
    expect(payload.collateralPool.balance).toBe(payload.collateralPool.surplus);
    expect(payload.collateralPool.balance).toBe(payload.collateralPool.generalSurplus);
  });

  test("publishes oracle state separately and guards risk when the automation backlog is unsafe", () => {
    const engine = new PerpsEngineModel();
    engine.syncAutomation(1, false);
    engine.exitWithdrawalOnly();
    engine.fundCollateralPool(15_000);
    const marketId = engine.registerMarket({
      asset: "xor#universal",
      maxLeverageBps: 40_000,
      maintenanceMarginBps: 800,
      liquidationFeeBps: 800,
      openInterestCap: 20_000,
      fundingBps: 100,
      fundingIntervalSlots: 3,
      oracleStaleSlots: 3,
      backlogLimit: 1,
      utilisationClampBps: 8_000,
      liquidationStressLimit: 2
    }, 0);
    const publication = (overrides: Partial<MarketOraclePublication> = {}): MarketOraclePublication => ({
      markPriceBps: 10_000,
      indexPriceBps: 9_900,
      confidenceBps: 90,
      oracleSlot: 8,
      currentSlot: 10,
      statusFlags: 0,
      attestationHash: 55,
      ...overrides
    });

    engine.publishMarketOracle(marketId, publication());
    engine.heartbeat(marketId, 2, false);
    expect(() => engine.openPosition("alice", marketId, 3_000, 900, 40_000, 10)).toThrow("engine backlog");

    engine.heartbeat(marketId, 0, false);
    expect(() => engine.publishMarketOracle(marketId, publication({
      oracleSlot: 9,
      currentSlot: 10,
      statusFlags: 1,
      attestationHash: 56
    }))).toThrow("oracle degraded");
    expect(engine.openPosition("alice", marketId, 3_000, 900, 40_000, 10)).toBe(1);
  });

  test("rejects market terms outside the contract bounds", () => {
    const engine = riskOnEngine();
    expect(() => engine.registerMarket({ ...baseMarket, maxLeverageBps: 10_000 }, 0)).toThrow("invalid leverage cap");
    // 2_000 * 50_000 = 100_000_000: maintenance must stay strictly below the initial margin
    // fraction of the leverage cap.
    expect(() => engine.registerMarket({ ...baseMarket, maintenanceMarginBps: 2_000, liquidationFeeBps: 0 }, 0))
      .toThrow("invalid maintenance margin");
    expect(engine.registerMarket({ ...baseMarket, maintenanceMarginBps: 1_999, liquidationFeeBps: 0 }, 0)).toBe(1);
    // The liquidation fee is at most the maintenance margin: 1_000 over 500 is refused.
    expect(() => engine.registerMarket({ ...baseMarket, liquidationFeeBps: 1_000 }, 0)).toThrow("invalid liquidation fee");
    expect(() => engine.registerMarket({ ...baseMarket, fundingBps: 10_001 }, 0)).toThrow("invalid funding rate");
  });

  test("margin requirements follow the notional at the mark, rounded up", () => {
    expect(requiredInitialMargin(1_000, 20_000, 50_000)).toBe(400);
    expect(requiredInitialMargin(1_001, 10_000, 30_000)).toBe(334);
    expect(requiredMaintenanceMargin(10_000, 8_490, 900)).toBe(765);
    expect(unrealizedPnl(3, 10_000, 10_001)).toBe(0);
    expect(unrealizedPnl(3, 10_000, 9_999)).toBe(-1);
    expect(unrealizedPnl(-3, 10_000, 10_001)).toBe(-1);

    const engine = riskOnEngine();
    const marketId = engine.registerMarket(baseMarket, 0);
    engine.publishMarketOracle(marketId, oracle(1, 20_000));
    // A size-only rule would ask 200; the notional at a mark of 2 asks 400.
    expect(() => engine.openPosition("alice", marketId, 1_000, 399, 0, 1)).toThrow("insufficient initial margin");
    expect(engine.openPosition("alice", marketId, 1_000, 400, 0, 1)).toBe(1);
  });

  test("a size reduction realises PnL: profit out of the general surplus and capped by it, loss out of the margin", () => {
    const engine = riskOnEngine(1_000);
    const marketId = engine.registerMarket(baseMarket, 0);
    engine.publishMarketOracle(marketId, oracle(1, 10_000));
    const longId = engine.openPosition("alice", marketId, 10_000, 2_000, 0, 1);

    engine.publishMarketOracle(marketId, oracle(2, 11_000));
    expect(engine.modifyPosition("alice", longId, -5_000, 0, 0, 2)).toEqual({ margin: 2_000, realizedPnl: 500 });
    expect(engine.position(longId)).toMatchObject({ size: 5_000, margin: 2_000, entryPriceBps: 10_000, realizedPnl: 500 });
    expect(engine.collateralPoolState()).toMatchObject({ balance: 2_500, reservedMargin: 2_000, generalSurplus: 500 });

    // 4_000 * 3_000 / 10_000 = 1_200 is owed, but only the 500 of general surplus is paid.
    engine.publishMarketOracle(marketId, oracle(3, 13_000));
    expect(engine.modifyPosition("alice", longId, -4_000, 0, 0, 3)).toEqual({ margin: 2_000, realizedPnl: 500 });
    expect(engine.collateralPoolState()).toMatchObject({ balance: 2_000, reservedMargin: 2_000, generalSurplus: 0 });
    expect(() => engine.modifyPosition("alice", longId, -1_000, 0, 0, 3)).toThrow("use close position");
    expect(() => engine.modifyPosition("alice", longId, -2_000, 0, 0, 3)).toThrow("use close position");

    const losses = riskOnEngine();
    const lossMarket = losses.registerMarket(baseMarket, 0);
    losses.publishMarketOracle(lossMarket, oracle(1, 10_000));
    const lossId = losses.openPosition("bob", lossMarket, 10_000, 3_000, 0, 1);
    losses.publishMarketOracle(lossMarket, oracle(2, 9_000));
    expect(losses.modifyPosition("bob", lossId, -5_000, 0, 0, 2)).toEqual({ margin: 2_500, realizedPnl: -500 });
    // The loss stays in the pool as surplus.
    expect(losses.collateralPoolState()).toMatchObject({ balance: 3_000, reservedMargin: 2_500, generalSurplus: 500 });
    losses.publishMarketOracle(lossMarket, oracle(3, 4_000));
    // 4_900 * -6_000 / 10_000 = -2_940 is more than the 2_500 margin.
    expect(() => losses.modifyPosition("bob", lossId, -4_900, 0, 0, 3)).toThrow("insufficient margin");
    losses.assertInvariant();
  });

  test("a size increase re-averages the entry against the trader", () => {
    const engine = riskOnEngine();
    const marketId = engine.registerMarket(baseMarket, 0);
    engine.publishMarketOracle(marketId, oracle(1, 10_000));
    const longId = engine.openPosition("alice", marketId, 3_000, 1_000, 0, 1);
    const shortId = engine.openPosition("bob", marketId, -3_000, 1_000, 0, 1);

    // (3_000 * 10_000 + 1_000 * 10_001) / 4_000 = 10_000.25
    engine.publishMarketOracle(marketId, oracle(2, 10_001));
    engine.modifyPosition("alice", longId, 1_000, 0, 0, 2);
    engine.modifyPosition("bob", shortId, -1_000, 0, 0, 2);
    expect(engine.position(longId)).toMatchObject({ size: 4_000, entryPriceBps: 10_001, realizedPnl: 0 });
    expect(engine.position(shortId)).toMatchObject({ size: -4_000, entryPriceBps: 10_000, realizedPnl: 0 });
    expect(engine.market(marketId).openInterest).toBe(8_000);
  });

  test("funding accrues for the slots passed, at most one interval, and positions settle it against the trader", () => {
    const engine = riskOnEngine();
    const marketId = engine.registerMarket({ ...baseMarket, fundingBps: 100 }, 0);
    engine.publishMarketOracle(marketId, oracle(1, 10_000));
    const longId = engine.openPosition("alice", marketId, 10_001, 2_100, 0, 1);
    const shortId = engine.openPosition("bob", marketId, -10_001, 2_200, 0, 1);

    // 100 bps of a 1_000 bps premium: the index rises 10 per interval of four slots.
    engine.publishMarketOracle(marketId, oracle(5, 11_000, 10_000));
    expect(engine.syncFunding(marketId, 5)).toBe(10);
    expect(engine.market(marketId).fundingIndex).toBe(0);
    engine.runNativeLifecyclePass(marketId, 4, 5);
    expect(engine.market(marketId).fundingIndex).toBe(10);
    engine.runNativeLifecyclePass(marketId, 4, 5);
    expect(engine.market(marketId).fundingIndex).toBe(10);
    // One slot is 2.5 bps. The half, two quarters, carries over: eight slots still add exactly 20.
    engine.runNativeLifecyclePass(marketId, 4, 6);
    expect(engine.market(marketId)).toMatchObject({ fundingIndex: 12, fundingRemainder: 2 });
    engine.runNativeLifecyclePass(marketId, 4, 9);
    expect(engine.market(marketId)).toMatchObject({ fundingIndex: 20, fundingRemainder: 0 });
    // A late tick charges one interval at most, not the whole gap.
    engine.publishMarketOracle(marketId, oracle(20, 11_000, 10_000));
    engine.runNativeLifecyclePass(marketId, 4, 20);
    expect(engine.market(marketId).fundingIndex).toBe(30);

    // 10_001 * 30 / 10_000 = 30.003: the long pays 31 and the short receives 30.
    expect(engine.pendingFunding(longId)).toBe(-31);
    expect(engine.pendingFunding(shortId)).toBe(30);

    engine.addMargin("alice", longId, 1);
    expect(engine.position(longId)).toMatchObject({ margin: 2_070, fundingAccrued: -31, fundingIndex: 30 });
    expect(engine.market(marketId).fundingBalance).toBe(31);

    const shortClose = engine.closePosition("bob", shortId, 20);
    // The receipt comes out of the funding balance; the short's PnL is -1_001 at 11_000.
    expect(shortClose.payout).toBe(2_200 + 30 - 1_001);
    expect(engine.position(shortId).fundingAccrued).toBe(30);
    expect(engine.market(marketId).fundingBalance).toBe(1);
    expect(engine.collateralPoolState().fundingBalanceTotal).toBe(1);

    engine.closePosition("alice", longId, 20);
    // Open interest is zero: nobody is owed the remaining balance and it returns to the
    // general surplus.
    expect(engine.market(marketId).fundingBalance).toBe(0);
    expect(engine.collateralPoolState()).toMatchObject({ reservedMargin: 0, fundingBalanceTotal: 0 });
    engine.assertInvariant();
  });

  test("a round trip around the tick earns no funding", () => {
    const engine = riskOnEngine(100_000);
    const marketId = engine.registerMarket({ ...baseMarket, fundingBps: 10_000 }, 0);
    engine.publishMarketOracle(marketId, oracle(1, 10_000));
    engine.openPosition("carol", marketId, 10_000, 2_000, 0, 1);
    engine.publishMarketOracle(marketId, oracle(5, 11_000, 10_000));
    // The interval that passed belongs to carol alone: bob opens and closes in the tick's slot.
    const shortId = engine.openPosition("bob", marketId, -10_000, 2_200, 0, 5);
    engine.runNativeLifecyclePass(marketId, 4, 5);
    expect(engine.pendingFunding(shortId)).toBe(0);
    expect(engine.closePosition("bob", shortId, 5).payout).toBe(2_200);
    engine.assertInvariant();
  });

  test("a paused market accrues no funding and its positions stay liquidatable", () => {
    const engine = riskOnEngine();
    const marketId = engine.registerMarket({ ...baseMarket, fundingBps: 10_000 }, 0);
    engine.publishMarketOracle(marketId, oracle(1, 10_000));
    engine.openPosition("alice", marketId, 10_000, 2_000, 0, 1);
    engine.updateMarket(marketId, { ...baseMarket, fundingBps: 10_000, guardFlags: 0, active: false }, 1);
    engine.publishMarketOracle(marketId, oracle(5, 8_100, 8_000));
    expect(engine.runNativeLifecyclePass(marketId, 4, 5)).toMatchObject({ scanned: 1, queued: 1 });
    expect(engine.runNativeLifecyclePass(marketId, 4, 6)).toMatchObject({ scanned: 1, liquidated: 1 });
    expect(engine.market(marketId)).toMatchObject({ fundingIndex: 0, openInterest: 0 });
    engine.assertInvariant();
  });

  test("a receipt neither the funding balance nor the general surplus covers stays owed until paid", () => {
    const engine = riskOnEngine();
    const marketId = engine.registerMarket({ ...baseMarket, fundingBps: 100 }, 0);
    engine.publishMarketOracle(marketId, oracle(1, 10_000));
    const shortId = engine.openPosition("bob", marketId, -10_000, 2_000, 0, 1);
    const longId = engine.openPosition("alice", marketId, 10_000, 2_000, 0, 1);
    engine.publishMarketOracle(marketId, oracle(5, 11_000, 10_000));
    engine.runNativeLifecyclePass(marketId, 4, 5);
    expect(engine.pendingFunding(shortId)).toBe(10);
    // The long has not paid yet and the pool has no surplus: the 10 stays owed.
    engine.addMargin("bob", shortId, 1);
    expect(engine.position(shortId)).toMatchObject({ margin: 2_001, fundingAccrued: 0, fundingIndex: 10, fundingOwed: 10 });
    expect(engine.pendingFunding(shortId)).toBe(10);
    // The long's payment pays it at the short's next settlement.
    engine.addMargin("alice", longId, 1);
    expect(engine.market(marketId).fundingBalance).toBe(10);
    engine.addMargin("bob", shortId, 1);
    expect(engine.position(shortId)).toMatchObject({ margin: 2_012, fundingAccrued: 10, fundingOwed: 0 });
    expect(engine.market(marketId).fundingBalance).toBe(0);
    engine.assertInvariant();
  });

  test("a receipt still owed at a close is claimed once the payer settles", () => {
    const engine = riskOnEngine();
    const marketId = engine.registerMarket({ ...baseMarket, fundingBps: 100 }, 0);
    engine.publishMarketOracle(marketId, oracle(1, 10_000));
    const shortId = engine.openPosition("bob", marketId, -10_000, 2_000, 0, 1);
    const longId = engine.openPosition("alice", marketId, 10_000, 2_000, 0, 1);
    engine.publishMarketOracle(marketId, oracle(5, 11_000, 10_000));
    engine.runNativeLifecyclePass(marketId, 4, 5);
    engine.publishMarketOracle(marketId, oracle(6, 10_000));
    expect(engine.closePosition("bob", shortId, 6).payout).toBe(2_000);
    expect(engine.position(shortId)).toMatchObject({ status: "closed", fundingOwed: 10 });
    expect(engine.collateralPoolState()).toMatchObject({ fundingOwedTotal: 10, ownerWithdrawable: 0 });
    expect(() => engine.claimFundingOwed(shortId)).toThrow("funding owed unfunded");
    expect(() => engine.claimFundingOwed(longId)).toThrow("position not closed");
    // The long pays 10 at its close; the emptied market keeps it for the receipt owed.
    expect(engine.closePosition("alice", longId, 6).payout).toBe(1_990);
    expect(engine.market(marketId).fundingBalance).toBe(10);
    expect(engine.claimFundingOwed(shortId)).toBe(10);
    expect(engine.position(shortId)).toMatchObject({ fundingOwed: 0, fundingAccrued: 10 });
    expect(engine.collateralPoolState()).toMatchObject({ balance: 0, fundingBalanceTotal: 0, fundingOwedTotal: 0 });
    expect(() => engine.claimFundingOwed(shortId)).toThrow("no funding owed");
    engine.assertInvariant();
  });

  test("the owner cannot withdraw a receipt still owed to a position", () => {
    const engine = riskOnEngine();
    const marketId = engine.registerMarket({ ...baseMarket, fundingBps: 100 }, 0);
    engine.publishMarketOracle(marketId, oracle(1, 10_000));
    const shortId = engine.openPosition("bob", marketId, -10_000, 2_000, 0, 1);
    const longId = engine.openPosition("alice", marketId, 10_000, 2_000, 0, 1);
    engine.publishMarketOracle(marketId, oracle(5, 11_000, 10_000));
    engine.runNativeLifecyclePass(marketId, 4, 5);
    engine.publishMarketOracle(marketId, oracle(6, 10_000));
    engine.closePosition("bob", shortId, 6);
    engine.fundCollateralPool(100);
    engine.enterWithdrawalOnly();
    expect(() => engine.withdrawCollateralSurplus(91)).toThrow("collateral pool settle");
    expect(engine.withdrawCollateralSurplus(90).balance).toBe(2_010);
    expect(engine.claimFundingOwed(shortId)).toBe(10);
    expect(engine.closePosition("alice", longId, 6).payout).toBe(1_990);
    expect(engine.collateralPoolState()).toMatchObject({ balance: 10, fundingBalanceTotal: 0, fundingOwedTotal: 0 });
    engine.assertInvariant();
  });

  test("a funding payment larger than the margin blocks withdrawals and changes until margin covers it", () => {
    const engine = riskOnEngine(5_000);
    const marketId = engine.registerMarket({ ...baseMarket, fundingBps: 10_000, fundingIntervalSlots: 0 }, 0);
    engine.publishMarketOracle(marketId, oracle(1, 10_000));
    const longId = engine.openPosition("alice", marketId, 10_000, 2_000, 0, 1);
    engine.publishMarketOracle(marketId, oracle(2, 13_000, 10_000));
    engine.runNativeLifecyclePass(marketId, 4, 2);
    expect(engine.pendingFunding(longId)).toBe(-3_000);
    expect(() => engine.removeMargin("alice", longId, 1, 2)).toThrow("insufficient margin");
    expect(() => engine.modifyPosition("alice", longId, -1_000, 0, 0, 2)).toThrow("insufficient margin");
    engine.addMargin("alice", longId, 1_500);
    expect(engine.position(longId)).toMatchObject({ margin: 500, fundingAccrued: -3_000 });
    expect(engine.market(marketId).fundingBalance).toBe(3_000);
    engine.assertInvariant();
  });

  test("a tightening change of terms waits for the change delay and a loosening one applies at once", () => {
    const engine = riskOnEngine();
    expect(() => engine.configureMarketChangeDelay(3_599)).toThrow("invalid change delay");
    const marketId = engine.registerMarket(baseMarket, 0);
    const update: MarketUpdate = { ...baseMarket, guardFlags: 0, active: true };

    engine.updateMarket(marketId, { ...update, maintenanceMarginBps: 600 }, 10);
    expect(engine.market(marketId).maintenanceMarginBps).toBe(500);
    expect(engine.market(marketId).pending).toMatchObject({ activationSlot: 7_210, maintenanceMarginBps: 600 });
    // Restating the pending terms keeps their slot.
    engine.updateMarket(marketId, { ...update, maintenanceMarginBps: 600 }, 20);
    expect(engine.market(marketId).pending.activationSlot).toBe(7_210);

    engine.publishMarketOracle(marketId, oracle(7_209, 10_000));
    engine.syncFunding(marketId, 7_209);
    expect(engine.market(marketId).maintenanceMarginBps).toBe(500);
    engine.publishMarketOracle(marketId, oracle(7_210, 10_000));
    engine.syncFunding(marketId, 7_210);
    expect(engine.market(marketId).maintenanceMarginBps).toBe(600);
    expect(engine.market(marketId).pending.activationSlot).toBe(0);

    // A higher fee tightens; then a request that tightens nothing applies at once and drops it.
    engine.updateMarket(marketId, { ...update, maintenanceMarginBps: 600, liquidationFeeBps: 600 }, 7_300);
    expect(engine.market(marketId).pending.activationSlot).toBe(7_300 + 7_200);
    engine.updateMarket(marketId, { ...update, maintenanceMarginBps: 400, liquidationFeeBps: 400 }, 7_301);
    expect(engine.market(marketId)).toMatchObject({ maintenanceMarginBps: 400, liquidationFeeBps: 400 });
    expect(engine.market(marketId).pending.activationSlot).toBe(0);

    engine.configureMarketChangeDelay(3_600);
    engine.updateMarket(marketId, { ...update, maxLeverageBps: 40_000 }, 8_000);
    expect(engine.market(marketId).pending.activationSlot).toBe(11_600);
  });

  test("withdrawal-only mode blocks new risk but keeps every exit open", () => {
    const engine = riskOnEngine(1_000);
    const marketId = engine.registerMarket(baseMarket, 0);
    engine.publishMarketOracle(marketId, oracle(1, 10_000));
    const longId = engine.openPosition("alice", marketId, 10_000, 3_000, 0, 1);
    engine.enterWithdrawalOnly();

    expect(() => engine.openPosition("bob", marketId, 1_000, 1_000, 0, 1)).toThrow("withdrawal-only mode");
    expect(() => engine.modifyPosition("alice", longId, 1_000, 0, 0, 1)).toThrow("withdrawal-only mode");
    expect(() => engine.modifyPosition("alice", longId, 0, -100, 0, 1)).toThrow("withdrawal-only mode");
    expect(() => engine.removeMargin("alice", longId, 100, 1)).toThrow("withdrawal-only mode");
    engine.addMargin("alice", longId, 100);
    engine.modifyPosition("alice", longId, -1_000, 50, 0, 1);
    expect(engine.position(longId)).toMatchObject({ size: 9_000, margin: 3_150 });
    expect(() => engine.withdrawCollateralSurplus(1_001)).toThrow("collateral pool settle");
    expect(engine.closePosition("alice", longId, 1).payout).toBe(3_150);
    expect(engine.withdrawCollateralSurplus(1_000).balance).toBe(0);
    engine.assertInvariant();
  });
});
