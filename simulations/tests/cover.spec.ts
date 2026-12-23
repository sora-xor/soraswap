import { CLAIM_WINDOW_SLOTS, CoverManagerModel, CoverPolicyInput, CoverProductTerms } from "../cover/manager";

const productTerms: CoverProductTerms = {
  minPremiumRateBps: 300,
  minTermSlots: 4,
  maxTermSlots: 100,
  minBreachDurationSlots: 2,
  minRequiredObservations: 2,
  minPayout: 100,
  minRangeWidthBps: 500
};

const policyInput: CoverPolicyInput = {
  lowerBound: 9_500,
  upperBound: 10_500,
  payoutAmount: 1_000,
  termSlots: 10,
  breachDurationSlots: 4,
  requiredObservations: 2,
  coveredNotional: 2_000,
  premiumPaid: 30
};

function openCover(reserve = 100_000): CoverManagerModel {
  const cover = new CoverManagerModel({ defaultRequiredObservations: 2, oracleStaleSlots: 4 });
  cover.syncAutomation(5, false);
  cover.exitWithdrawalOnly();
  cover.configureProductTerms(productTerms);
  cover.fundReserve(reserve);
  return cover;
}

// Records an attested observation published at `slot` and recorded in the same slot.
function observe(cover: CoverManagerModel, policyId: number, price: number, slot: number) {
  return cover.recordObservation(policyId, price, slot, 0, 1_000 + slot, slot);
}

describe("Cover simulations", () => {
  test("scenario covers typed Parisian observations and fully backed claim routing", () => {
    const payload = CoverManagerModel.runScenario() as any;

    expect(payload.resetState.status).toBe("active");
    expect(payload.resetState.armed).toBe(true);
    expect(payload.resetState.breachElapsedSlots).toBe(0);
    expect(payload.claimableState.status).toBe("claimable");
    expect(payload.claimableState.breachElapsedSlots).toBe(4);
    expect(payload.claimRouting.payout).toBe(2_800);
    expect(payload.finalPolicy.status).toBe("claimed");
    expect(payload.livePolicies).toBe(0);
    expect(payload.reserve.reservedPayout).toBe(0);
    expect(payload.reserve.settledPayouts).toBe(payload.claimRouting.payout);
  });

  test("safe mode blocks new policies but not observations, and degraded observations are rejected", () => {
    const cover = openCover(10_000);
    cover.heartbeat(0, true);
    expect(() => cover.registerPolicy("alice", policyInput, 0)).toThrow("cover automation unsafe");

    cover.heartbeat(0, false);
    // A backlog above the cap is recorded and stops new policies until it falls again.
    cover.heartbeat(6, false);
    expect(() => cover.registerPolicy("alice", policyInput, 0)).toThrow("cover automation unsafe");
    cover.heartbeat(0, false);
    const policyId = cover.registerPolicy("alice", policyInput, 0);
    expect(() => cover.recordObservation(policyId, 11_000, 1, 1, 100, 1)).toThrow("invalid status flags");
    cover.heartbeat(0, true);
    cover.enterWithdrawalOnly();
    expect(observe(cover, policyId, 10_000, 1).armed).toBe(true);
  });

  test("policies are sold only inside configured product terms", () => {
    const cover = new CoverManagerModel({ defaultRequiredObservations: 2, oracleStaleSlots: 4 });
    cover.syncAutomation(5, false);
    cover.exitWithdrawalOnly();
    cover.fundReserve(10_000);
    expect(() => cover.registerPolicy("alice", policyInput, 0)).toThrow("terms not configured");
    expect(() => cover.configureProductTerms({ ...productTerms, minPremiumRateBps: 0 })).toThrow("invalid policy terms");
    expect(() => cover.configureProductTerms({ ...productTerms, maxTermSlots: 3 })).toThrow("invalid policy terms");
    expect(() => cover.configureProductTerms({ ...productTerms, minRequiredObservations: 65 })).toThrow("invalid policy terms");
    expect(() => cover.configureProductTerms({ ...productTerms, minRangeWidthBps: 10_001 })).toThrow("invalid policy terms");
    cover.configureProductTerms(productTerms);

    // (10_500 - 9_976) * 10_000 = 5_240_000 is below 10_500 * 500 = 5_250_000.
    expect(() => cover.registerPolicy("alice", { ...policyInput, lowerBound: 9_976 }, 0)).toThrow("range too narrow");
    expect(() => cover.registerPolicy("alice", { ...policyInput, lowerBound: 9_975 }, 0)).not.toThrow();
    expect(() => cover.registerPolicy("alice", { ...policyInput, payoutAmount: 99 }, 0)).toThrow("invalid payout");
    expect(() => cover.registerPolicy("alice", { ...policyInput, coveredNotional: 0 }, 0)).toThrow("invalid notional");
    expect(() => cover.registerPolicy("alice", { ...policyInput, termSlots: 3 }, 0)).toThrow("invalid term slots");
    expect(() => cover.registerPolicy("alice", { ...policyInput, termSlots: 101 }, 0)).toThrow("invalid term slots");
    expect(() => cover.registerPolicy("alice", { ...policyInput, breachDurationSlots: 1 }, 0))
      .toThrow("invalid breach duration");
    // The breach duration cannot exceed the policy's own term.
    expect(() => cover.registerPolicy("alice", { ...policyInput, breachDurationSlots: 11 }, 0))
      .toThrow("invalid breach duration");
    expect(() => cover.registerPolicy("alice", { ...policyInput, requiredObservations: 1 }, 0))
      .toThrow("invalid required observations");
    // 1_001 * 300 / 10_000 = 30.03: the smallest premium is 31.
    expect(() => cover.registerPolicy("alice", { ...policyInput, payoutAmount: 1_001, premiumPaid: 30 }, 0))
      .toThrow("invalid premium");
    expect(() => cover.registerPolicy("alice", { ...policyInput, payoutAmount: 1_001, premiumPaid: 31 }, 0)).not.toThrow();
  });

  test("a policy must have room for both the arming observation and the breach start", () => {
    const cover = openCover();
    expect(() => cover.configureProductTerms({ ...productTerms, minTermSlots: 1 })).toThrow("invalid policy terms");
    cover.configureProductTerms({ ...productTerms, minTermSlots: 2, maxTermSlots: 2 });
    const policyId = cover.registerPolicy("alice", { ...policyInput, termSlots: 2, breachDurationSlots: 2 }, 10);
    observe(cover, policyId, 10_000, 11);
    observe(cover, policyId, 11_000, 12);
    expect(observe(cover, policyId, 11_000, 14).status).toBe("claimable");
    expect(cover.routeClaim("alice", policyId)).toBe(1_000);
  });

  test("payouts must be transferable in the settlement asset before premiums are collected", () => {
    const half = { ...policyInput, payoutAmount: 100.5, premiumPaid: 4 };
    const whole = openCover();
    const before = whole.reserveState();
    expect(() => whole.registerPolicy("alice", half, 10)).toThrow("invalid payout");
    expect(whole.reserveState()).toEqual(before);
    expect(whole.livePolicyCount()).toBe(0);

    const cents = new CoverManagerModel({ defaultRequiredObservations: 2, oracleStaleSlots: 4, settlementScale: 2 });
    cents.exitWithdrawalOnly();
    cents.configureProductTerms(productTerms);
    cents.fundReserve(1_000);
    expect(() => cents.registerPolicy("alice", { ...half, payoutAmount: 100.501 }, 10)).toThrow("invalid payout");
    const id = cents.registerPolicy("alice", half, 10);
    observe(cents, id, 10_000, 11);
    observe(cents, id, 11_000, 12);
    observe(cents, id, 11_000, 16);
    expect(cents.routeClaim("alice", id)).toBe(100.5);
    cents.assertInvariant();
  });

  test("reserve arithmetic preserves a single unit at the maximum settlement scale", () => {
    const cover = new CoverManagerModel({ defaultRequiredObservations: 2, oracleStaleSlots: 4, settlementScale: 28 });
    cover.fundReserve(1);
    cover.fundReserve(1e-28);
    expect(() => cover.fundReserve(1e-29)).toThrow("invalid payout");
    expect(cover.withdrawSurplus(1).balance).toBe(1e-28);
    expect(cover.withdrawSurplus(1e-28).balance).toBe(0);
  });

  test("fractional premiums can exactly back two policies and leave no residual reserve", () => {
    const cover = new CoverManagerModel({ defaultRequiredObservations: 2, oracleStaleSlots: 4, settlementScale: 2 });
    cover.exitWithdrawalOnly();
    cover.configureProductTerms(productTerms);
    cover.fundReserve(194.28);
    const first = cover.registerPolicy("alice", { ...policyInput, payoutAmount: 100.1, premiumPaid: 3.01 }, 10);
    const second = cover.registerPolicy("bob", { ...policyInput, payoutAmount: 100.2, premiumPaid: 3.01 }, 10);
    expect(cover.reserveState().surplus).toBe(0);
    expect(() => cover.withdrawSurplus(0.01)).toThrow("insufficient reserve");
    observe(cover, first, 10_000, 11);
    observe(cover, first, 11_000, 12);
    observe(cover, first, 11_000, 16);
    expect(cover.routeClaim("alice", first)).toBe(100.1);
    cover.assertInvariant();
    expect(cover.reserveState().reservedPayout).toBe(100.2);
    cover.expirePolicy(second, 25);
    expect(cover.withdrawSurplus(100.2)).toEqual({
      balance: 0, reservedPayout: 0, surplus: 0, premiumCollected: 6.02, settledPayouts: 100.1
    });
    cover.assertInvariant();
  });

  test("a breach starts only after an in-range observation and only from observations after registration", () => {
    const cover = openCover();
    const policyId = cover.registerPolicy("alice", policyInput, 10);
    expect(() => observe(cover, policyId, 11_000, 10)).toThrow("observation not after registration");

    // Out of range before the policy has been seen inside its range: nothing starts.
    expect(observe(cover, policyId, 11_000, 11)).toMatchObject({ armed: false, observationCount: 0 });
    expect(observe(cover, policyId, 11_000, 12)).toMatchObject({ armed: false, observationCount: 0 });
    expect(observe(cover, policyId, 10_000, 13)).toMatchObject({ armed: true, observationCount: 0 });
    expect(observe(cover, policyId, 11_000, 14)).toMatchObject({ breachStartSlot: 14, observationCount: 1 });
    expect(observe(cover, policyId, 11_000, 16)).toMatchObject({ breachElapsedSlots: 2, status: "active" });
    expect(observe(cover, policyId, 11_000, 18)).toMatchObject({ breachElapsedSlots: 4, status: "claimable" });
    expect(() => observe(cover, policyId, 11_000, 19)).toThrow("policy not active");
    expect(cover.routeClaim("alice", policyId)).toBe(1_000);
  });

  test("an unclaimed payout is pushed to the owner after the claim window and frees the slot", () => {
    const cover = openCover();
    const policyId = cover.registerPolicy("alice", policyInput, 10);
    observe(cover, policyId, 10_000, 13);
    observe(cover, policyId, 11_000, 14);
    expect(observe(cover, policyId, 11_000, 18)).toMatchObject({ status: "claimable", claimableSlot: 18 });
    expect(cover.livePolicyCount()).toBe(1);
    expect(() => cover.pushClaim(policyId, 18 + CLAIM_WINDOW_SLOTS - 1)).toThrow("claim window open");
    const before = cover.reserveState();
    expect(cover.pushClaim(policyId, 18 + CLAIM_WINDOW_SLOTS)).toEqual({ owner: "alice", payout: 1_000 });
    expect(cover.reserveState().balance).toBe(before.balance - 1_000);
    expect(cover.livePolicyCount()).toBe(0);
    expect(() => cover.pushClaim(policyId, 18 + CLAIM_WINDOW_SLOTS)).toThrow("policy not claimable");
    expect(() => cover.routeClaim("alice", policyId)).toThrow("policy not claimable");
    cover.assertInvariant();
  });

  test("a breach must start inside the term but may finish after it, and a stale gap restarts it", () => {
    const cover = openCover();
    const late = cover.registerPolicy("alice", policyInput, 0);
    observe(cover, late, 10_000, 1);
    // The term covers oracle slots 1..10: a breach seen first at 11 does not start.
    expect(observe(cover, late, 11_000, 11)).toMatchObject({ observationCount: 0, breachStartSlot: 0 });

    const finishing = cover.registerPolicy("bob", policyInput, 0);
    observe(cover, finishing, 10_000, 1);
    expect(observe(cover, finishing, 11_000, 10)).toMatchObject({ observationCount: 1, breachStartSlot: 10 });
    expect(observe(cover, finishing, 11_000, 14).status).toBe("claimable");

    const gapped = cover.registerPolicy("carol", policyInput, 0);
    observe(cover, gapped, 10_000, 1);
    observe(cover, gapped, 11_000, 2);
    // A gap of 5 slots is longer than the 4-slot stale window: the breach restarts at slot 7.
    expect(observe(cover, gapped, 11_000, 7)).toMatchObject({ breachStartSlot: 7, breachElapsedSlots: 0, observationCount: 1 });
    expect(observe(cover, gapped, 11_000, 11)).toMatchObject({ breachElapsedSlots: 4, status: "claimable" });
    cover.assertInvariant();
  });

  test("a policy expires only once no observation can change its outcome", () => {
    const cover = openCover();
    const unobserved = cover.registerPolicy("alice", policyInput, 0);
    // Term end 10 plus the stale window 4.
    expect(() => cover.expirePolicy(unobserved, 14)).toThrow("policy live");
    cover.expirePolicy(unobserved, 15);
    expect(cover.policy(unobserved).status).toBe("expired");
    expect(() => cover.expirePolicy(unobserved, 16)).toThrow("policy not active");

    const breaching = cover.registerPolicy("bob", policyInput, 0);
    observe(cover, breaching, 10_000, 1);
    observe(cover, breaching, 11_000, 10);
    // A breach in progress can be continued until twice the stale window after slot 10.
    expect(() => cover.expirePolicy(breaching, 18)).toThrow("policy live");
    cover.expirePolicy(breaching, 19);
    expect(cover.reserveState().reservedPayout).toBe(0);
    cover.assertInvariant();
  });

  test("at most 64 policies are live; a claim or an expiry frees a place and ids are never reused", () => {
    const cover = openCover();
    for (let index = 0; index < 64; index += 1) {
      cover.registerPolicy("alice", policyInput, 0);
    }
    expect(cover.livePolicyCount()).toBe(64);
    expect(() => cover.registerPolicy("alice", policyInput, 0)).toThrow("policy limit");

    cover.expirePolicy(1, 15);
    expect(cover.livePolicyCount()).toBe(63);
    expect(cover.registerPolicy("bob", policyInput, 15)).toBe(65);
    expect(() => cover.registerPolicy("bob", policyInput, 15)).toThrow("policy limit");
    cover.assertInvariant();
  });

  test("the stale window is at least one slot and cannot shrink while a policy is live", () => {
    const cover = openCover();
    expect(() => cover.configureOracleStaleSlots(0)).toThrow("invalid oracle stale slots");
    cover.configureOracleStaleSlots(2);
    const policyId = cover.registerPolicy("alice", policyInput, 0);
    expect(() => cover.configureOracleStaleSlots(1)).toThrow("oracle stale slots shrink while live");
    cover.configureOracleStaleSlots(6);
    cover.expirePolicy(policyId, 17);
    cover.configureOracleStaleSlots(1);

    // A cover created with a zero window sells nothing until the owner sets a real one.
    const zero = new CoverManagerModel({ defaultRequiredObservations: 2, oracleStaleSlots: 0 });
    zero.syncAutomation(5, false);
    zero.exitWithdrawalOnly();
    zero.configureProductTerms(productTerms);
    zero.fundReserve(10_000);
    expect(() => zero.registerPolicy("alice", policyInput, 0)).toThrow("invalid oracle stale slots");
  });
});
