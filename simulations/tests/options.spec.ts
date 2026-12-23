import { OptionsFactoryModel } from "../options/factory";

function riskOnFactory(): OptionsFactoryModel {
  const options = new OptionsFactoryModel({ oracleStaleSlots: 4 });
  options.syncAutomation(5, false);
  options.exitWithdrawalOnly();
  return options;
}

const shoutTerms = {
  kind: "shout" as const,
  maxNotional: 10_000,
  premiumBps: 500,
  collateralMultiplierBps: 10_000,
  expirySlot: 30,
  strikeBps: 10_000
};

describe("Options factory simulations", () => {
  test("scenario covers typed shout marks, outperformance settlement, and writer-funded collateral", () => {
    const payload = OptionsFactoryModel.runScenario() as any;

    expect(payload.shoutPayoff.shoutFloorBps).toBe(11_400);
    expect(payload.shoutPayoff.payout).toBe(720);
    expect(payload.outperformanceSettlement.baseReturnBps).toBeGreaterThan(
      payload.outperformanceSettlement.quoteReturnBps
    );
    expect(payload.outperformanceSettlement.payout).toBe(3_750);
    expect(payload.staleOracleRejected).toBe(true);
    // Each writer is left its collateral plus premiums less payouts:
    // 10_000 + 270 + 180 - 720 and 5_000 + 300 - 3_750.
    expect(payload.writerBalances).toEqual({ shout: 9_730, outperformance: 1_550 });
    // Both writers withdrew after expiry, which closed both series.
    expect(payload.shoutSeries.status).toBe("closed");
    expect(payload.outperformanceSeries.status).toBe("closed");
    expect(payload.liveSeries).toBe(0);
    expect(payload.treasury).toEqual({
      balance: 0,
      reservedCollateral: 0,
      writerFreeCollateral: 0,
      surplus: 0,
      premiumAccrued: 750,
      settledPayouts: 4_470
    });
  });

  test("computes the premium and collateral in the factory and pauses a saturated series", () => {
    const options = riskOnFactory();
    options.syncSeries(1, { ...shoutTerms, premiumBps: 400 }, 10);
    options.fundSeriesCollateral("writer", 1, 10_000, 10);

    options.buyShout("alice", 1, 8_000, 20);
    const bumpedPosition = options.buyShout("bob", 1, 1_000, 20);
    expect(options.positionState(bumpedPosition)).toMatchObject({
      premiumPaid: 46,
      collateralLocked: 1_000
    });
    expect(() => options.buyShout("carol", 1, 1_000, 20)).toThrow("series paused by guard");
  });

  test("the premium bump stays active between the thresholds after an exercise", () => {
    const options = riskOnFactory();
    options.syncSeries(1, shoutTerms, 1);
    options.fundSeriesCollateral("writer", 1, 10_000, 2);
    const buy = (slot: number) => options.buyShout("alice", 1, 1_000, slot);
    const close = (position: number, slot: number) => {
      options.publishShoutMark(position, 10_000, slot, 400, slot);
      options.exerciseShoutPosition("alice", position, slot);
    };
    options.buyShout("alice", 1, 6_000, 2);
    const middle = buy(3);
    const crossing = buy(4);
    expect(options.positionState(crossing).premiumPaid).toBe(50);
    close(crossing, 5);
    const bumped = buy(6);
    expect(options.positionState(bumped).premiumPaid).toBe(57);
    close(middle, 7);
    close(bumped, 8);
    expect(options.positionState(buy(9)).premiumPaid).toBe(50);
    expect(options.treasuryState()).toMatchObject({ premiumAccrued: 507, surplus: 0 });
  });

  test("reconfiguring a guard reevaluates utilisation, including equal and disabled thresholds", () => {
    const options = riskOnFactory();
    options.syncSeries(1, shoutTerms, 1);
    options.fundSeriesCollateral("writer", 1, 10_000, 2);
    options.buyShout("alice", 1, 7_000, 3);
    const configure = (activate: number, deactivate: number) => {
      options.configureUtilisationGuard(1, {
        bumpActivateBps: activate, bumpDeactivateBps: deactivate,
        pauseThresholdBps: 9_500, bumpPercentBps: 1_500
      });
      return options.seriesState(1).bumpActive;
    };
    expect(configure(7_000, 7_000)).toBe(true);
    expect(configure(8_000, 6_000)).toBe(true);
    expect(configure(0, 0)).toBe(false);
    expect(configure(8_000, 6_000)).toBe(false);
  });

  test("the buyer pays 50, not 1_050, and the 900 the payout leaves returns to the writer", () => {
    const options = riskOnFactory();
    options.syncSeries(1, shoutTerms, 1);
    options.fundSeriesCollateral("writer", 1, 1_000, 2);
    expect(options.treasuryState()).toMatchObject({ balance: 1_000, writerFreeCollateral: 1_000 });

    const positionId = options.buyShout("alice", 1, 1_000, 3);
    expect(options.positionState(positionId)).toMatchObject({ premiumPaid: 50, collateralLocked: 1_000 });
    // The custody account received the premium only; the collateral came from the writer.
    expect(options.treasuryState()).toMatchObject({
      balance: 1_050,
      reservedCollateral: 1_000,
      writerFreeCollateral: 50,
      surplus: 0
    });
    expect(options.seriesCollateral(1)).toMatchObject({ hasWriter: true, writer: "writer", freeCollateral: 50 });

    options.publishShoutMark(positionId, 11_000, 4, 400, 4);
    expect(options.exerciseShoutPosition("alice", positionId, 5)).toBe(100);
    expect(options.treasuryState()).toMatchObject({
      balance: 950,
      reservedCollateral: 0,
      writerFreeCollateral: 950,
      settledPayouts: 100
    });
    expect(options.seriesCollateral(1).freeCollateral).toBe(50 + 900);
    options.assertInvariant();
  });

  test("one writer per round: others cannot fund or withdraw it and nobody spends more than it posted", () => {
    const options = riskOnFactory();
    options.syncSeries(1, shoutTerms, 1);
    expect(() => options.withdrawSeriesCollateral("writer", 1, 1, 2)).toThrow("writer mismatch");
    options.fundSeriesCollateral("writer", 1, 500, 2);
    expect(() => options.fundSeriesCollateral("mallory", 1, 500, 2)).toThrow("writer mismatch");
    expect(() => options.withdrawSeriesCollateral("mallory", 1, 1, 2)).toThrow("writer mismatch");
    expect(() => options.buyShout("alice", 1, 501, 3)).toThrow("insufficient collateral");
    expect(() => options.withdrawSeriesCollateral("writer", 1, 501, 3)).toThrow("insufficient collateral");

    // Withdrawals stay open in withdrawal-only mode; funding does not.
    options.enterWithdrawalOnly();
    expect(() => options.fundSeriesCollateral("writer", 1, 1, 3)).toThrow("withdrawal-only mode");
    expect(options.withdrawSeriesCollateral("writer", 1, 500, 3)).toBe(0);
    // An empty round before expiry has no writer but keeps its live slot.
    expect(options.seriesCollateral(1)).toMatchObject({ status: "open", hasWriter: false });
    expect(options.liveSeriesCount()).toBe(1);
    options.exitWithdrawalOnly();
    options.fundSeriesCollateral("other-writer", 1, 100, 4);
    expect(options.seriesCollateral(1).writer).toBe("other-writer");
  });

  test("a shout series settles at its final mark and anyone settles the open positions", () => {
    const options = riskOnFactory();
    options.syncSeries(1, shoutTerms, 1);
    options.fundSeriesCollateral("writer", 1, 2_000, 2);
    const locked = options.buyShout("alice", 1, 1_000, 3);
    const unlocked = options.buyShout("bob", 1, 1_000, 3);
    options.publishShoutMark(locked, 11_000, 10, 100, 10);
    options.publishShoutMark(unlocked, 10_000, 28, 102, 28);
    expect(() => options.publishShoutMark(locked, 12_000, 30, 101, 30)).toThrow("series expired");
    // The level locked at slot 28 is still fresh at expiry, but only settlement pays now.
    expect(() => options.exerciseShoutPosition("bob", unlocked, 30)).toThrow("series expired");
    expect(() => options.settleExpiredPosition(locked, 30)).toThrow("series not expired");
    expect(() => options.settleShoutSeries(1, { finalMarkBps: 10_500, oracleSlot: 29, attestationHash: 300 }, 29))
      .toThrow("series not expired");
    expect(() => options.settleOutperformanceSeries(1, {
      finalMark: 1,
      finalQuoteMark: 1,
      baseReturnBps: 0,
      quoteReturnBps: 0,
      oracleSlot: 30,
      attestationHash: 300
    }, 30)).toThrow("position kind mismatch");

    options.settleShoutSeries(1, { finalMarkBps: 10_500, oracleSlot: 30, attestationHash: 300 }, 30);
    expect(options.seriesCollateral(1)).toMatchObject({ status: "settled", finalMarkBps: 10_500 });
    expect(() => options.settleShoutSeries(1, { finalMarkBps: 10_600, oracleSlot: 31, attestationHash: 301 }, 31))
      .toThrow("series inactive");
    // The locked level beats the final mark for the first position; the second gets the mark.
    expect(options.settleExpiredPosition(locked, 31)).toBe(100);
    expect(options.settleExpiredPosition(unlocked, 31)).toBe(50);
    expect(() => options.settleExpiredPosition(unlocked, 31)).toThrow("position inactive");
    // 2_000 + 100 of premiums - 150 of payouts stays the writer's until it withdraws or the
    // series is closed.
    expect(options.seriesCollateral(1).freeCollateral).toBe(1_950);
    options.assertInvariant();
  });

  test("close_series refunds the writer of an expired series and frees its live slot", () => {
    const options = riskOnFactory();
    options.syncSeries(1, shoutTerms, 1);
    options.fundSeriesCollateral("writer", 1, 1_000, 2);
    const positionId = options.buyShout("alice", 1, 500, 3);
    expect(() => options.closeSeries(1, 29)).toThrow("series not expired");
    expect(() => options.closeSeries(1, 30)).toThrow("series capacity");
    options.settleShoutSeries(1, { finalMarkBps: 9_000, oracleSlot: 30, attestationHash: 300 }, 30);
    options.settleExpiredPosition(positionId, 30);
    expect(options.liveSeriesCount()).toBe(1);

    options.closeSeries(1, 31);
    expect(options.seriesCollateral(1)).toMatchObject({ status: "closed", hasWriter: false, freeCollateral: 0 });
    expect(options.treasuryState()).toMatchObject({ balance: 0, writerFreeCollateral: 0 });
    expect(options.liveSeriesCount()).toBe(0);
    expect(() => options.closeSeries(1, 32)).toThrow("series inactive");
  });

  test("at most 64 series are live and a new round keeps the oracle replay floor", () => {
    const options = riskOnFactory();
    for (let seriesId = 1; seriesId <= 64; seriesId += 1) {
      options.syncSeries(seriesId, shoutTerms, 1);
    }
    expect(() => options.syncSeries(65, shoutTerms, 1)).toThrow("series limit");
    // A new round of a live series takes no new slot.
    options.syncSeries(64, { ...shoutTerms, strikeBps: 10_100 }, 2);
    expect(options.liveSeriesCount()).toBe(64);

    options.fundSeriesCollateral("writer", 1, 1_000, 2);
    const positionId = options.buyShout("alice", 1, 1_000, 3);
    expect(() => options.syncSeries(1, { ...shoutTerms, expirySlot: 60 }, 3)).toThrow("series capacity");
    options.settleShoutSeries(1, { finalMarkBps: 10_000, oracleSlot: 30, attestationHash: 300 }, 30);
    options.settleExpiredPosition(positionId, 30);
    expect(options.seriesCollateral(1).freeCollateral).toBe(1_050);

    // The new round pays the previous writer and clears the previous result, but a result
    // at or below the previous round's oracle slot is refused.
    options.syncSeries(1, { ...shoutTerms, expirySlot: 32 }, 31);
    expect(options.seriesCollateral(1)).toMatchObject({ status: "open", hasWriter: false, freeCollateral: 0, finalMarkBps: 0 });
    expect(options.seriesState(1)).toMatchObject({ settlementReady: false, oracleSlot: 30 });
    expect(options.treasuryState().balance).toBe(0);
    expect(() => options.settleShoutSeries(1, { finalMarkBps: 10_000, oracleSlot: 30, attestationHash: 600 }, 32))
      .toThrow("oracle slot replay");

    // Closing an expired series frees a slot for a new one.
    options.closeSeries(2, 31);
    expect(options.liveSeriesCount()).toBe(63);
    options.syncSeries(65, { ...shoutTerms, expirySlot: 100 }, 31);
    expect(options.liveSeriesCount()).toBe(64);
    options.assertInvariant();
  });

  test("the owner withdraws only what custody holds above collateral and writer balances", () => {
    const options = riskOnFactory();
    options.syncSeries(1, shoutTerms, 1);
    options.fundSeriesCollateral("writer", 1, 1_000, 2);
    options.buyShout("alice", 1, 1_000, 3);
    expect(() => options.withdrawSurplus(1)).toThrow("insufficient reserve");
    options.receiveDirectTransfer(100);
    expect(() => options.withdrawSurplus(101)).toThrow("insufficient reserve");
    expect(options.withdrawSurplus(100)).toMatchObject({ balance: 1_050, surplus: 0 });
  });
});
