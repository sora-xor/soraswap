import { writeTelemetrySnapshot } from "../shared/telemetry";

// Model of `contracts/cover/policy_manager.ko`. The owner sets the product terms and a buyer
// chooses a policy inside them. A policy's term is the span of oracle slots in which a breach
// may start; its breach duration is how long that breach must then last without a gap longer
// than the stale window. A breach starts only for a policy that has been seen inside its range
// since registration.

export type CoverManagerConfig = {
  defaultRequiredObservations: number;
  oracleStaleSlots: number;
  settlementScale?: number;
};

// `configure_product_terms`.
export type CoverProductTerms = {
  minPremiumRateBps: number;
  minTermSlots: number;
  maxTermSlots: number;
  minBreachDurationSlots: number;
  minRequiredObservations: number;
  minPayout: number;
  minRangeWidthBps: number;
};

export type CoverPolicyInput = {
  lowerBound: number;
  upperBound: number;
  payoutAmount: number;
  termSlots: number;
  breachDurationSlots: number;
  requiredObservations: number;
  coveredNotional: number;
  premiumPaid: number;
};

export type CoverReserveState = {
  balance: number;
  reservedPayout: number;
  surplus: number;
  premiumCollected: number;
  settledPayouts: number;
};

// 1 active, 2 claimable, 3 claimed, 4 expired in the contract.
type PolicyStatus = "active" | "claimable" | "claimed" | "expired";

type PolicyState = CoverPolicyInput & {
  policyId: number;
  owner: string;
  status: PolicyStatus;
  registrationSlot: number;
  // Set by the first in-range observation; a breach can start only after it.
  armed: boolean;
  breachStartSlot: number;
  breachElapsedSlots: number;
  observationCount: number;
  lastOracleSlot: number;
  lastObservedPrice: number;
  lastAttestationHash: number;
  claimPayout: number;
  // The slot the policy became claimable; zero until then.
  claimableSlot: number;
};

const MAX_LIVE_POLICIES = 64;
// `CLAIM_WINDOW_SLOTS`: the owner claims alone for this long, then anyone can push the payout
// to the owner.
export const CLAIM_WINDOW_SLOTS = 7_200;
const BPS = 10_000;

export class CoverManagerModel {
  // Policy ids are never reused; the live count bounds the policies that hold a reservation.
  private nextPolicyId = 1;
  private livePolicies = 0;
  private readonly policies = new Map<number, PolicyState>();
  private terms: CoverProductTerms | undefined;
  private oracleStaleSlots: number;
  private readonly settlementScale: number;
  private withdrawalOnly = true;
  private automationBacklogCap = 0;
  private automationBacklog = 0;
  private automationSafeMode = false;
  // Keep reserve arithmetic exact in the settlement asset's smallest units.
  private balance = 0n;
  private reservedPayout = 0n;
  private premiumCollected = 0n;
  private settledPayouts = 0n;

  constructor(config: CoverManagerConfig) {
    if (config.defaultRequiredObservations <= 0) {
      throw new Error("invalid required observations");
    }
    if (config.oracleStaleSlots < 0) {
      throw new Error("invalid oracle stale slots");
    }
    this.oracleStaleSlots = config.oracleStaleSlots;
    this.settlementScale = config.settlementScale ?? 0;
    if (!Number.isInteger(this.settlementScale) || this.settlementScale < 0 || this.settlementScale > 28) {
      throw new Error("invalid settlement scale");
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
    this.automationBacklogCap = backlogCap;
    this.automationSafeMode = safeMode;
  }

  // A backlog above the cap is recorded: `assertRiskOn` refuses new policies on it.
  heartbeat(backlog: number, safeMode: boolean): void {
    this.assertNonNegative(backlog, "automation backlog");
    this.automationBacklog = backlog;
    this.automationSafeMode = safeMode;
  }

  // `configure_oracle_stale_slots`: zero lets no breach continue, and a smaller window could
  // end a breach in progress, so neither is accepted while a policy is live.
  configureOracleStaleSlots(staleSlots: number): void {
    if (!Number.isSafeInteger(staleSlots) || staleSlots < 1) {
      throw new Error("invalid oracle stale slots");
    }
    if (this.livePolicies > 0 && staleSlots < this.oracleStaleSlots) {
      throw new Error("oracle stale slots shrink while live");
    }
    this.oracleStaleSlots = staleSlots;
  }

  // `configure_product_terms`: no policy can be bought before it; a change applies to
  // policies bought afterwards.
  configureProductTerms(terms: CoverProductTerms): void {
    if (
      !Number.isInteger(terms.minPremiumRateBps) || terms.minPremiumRateBps < 1 || terms.minPremiumRateBps > BPS ||
      terms.minTermSlots < 2 || terms.maxTermSlots < terms.minTermSlots ||
      terms.minBreachDurationSlots < 1 || terms.minBreachDurationSlots > terms.maxTermSlots ||
      terms.minRequiredObservations < 1 || terms.minRequiredObservations > 64 ||
      terms.minPayout <= 0 ||
      terms.minRangeWidthBps < 1 || terms.minRangeWidthBps > BPS
    ) {
      throw new Error("invalid policy terms");
    }
    this.terms = { ...terms };
  }

  fundReserve(amount: number): CoverReserveState {
    this.balance += this.settlementUnits(amount);
    return this.reserveState();
  }

  withdrawSurplus(amount: number): CoverReserveState {
    const units = this.settlementUnits(amount);
    if (this.balance < this.reservedPayout + units) {
      throw new Error("insufficient reserve");
    }
    this.balance -= units;
    return this.reserveState();
  }

  // `register_policy`, with the contract's checks in its order.
  registerPolicy(owner: string, input: CoverPolicyInput, currentSlot: number): number {
    this.assertRiskOn();
    const terms = this.terms;
    if (!terms) {
      throw new Error("terms not configured");
    }
    if (this.oracleStaleSlots < 1) {
      throw new Error("invalid oracle stale slots");
    }
    if (input.lowerBound < 0 || input.upperBound <= input.lowerBound) {
      throw new Error("invalid bounds");
    }
    // The width relative to the upper bound, compared without dividing.
    if ((input.upperBound - input.lowerBound) * BPS < input.upperBound * terms.minRangeWidthBps) {
      throw new Error("range too narrow");
    }
    const payout = this.settlementUnits(input.payoutAmount);
    if (input.payoutAmount < terms.minPayout) {
      throw new Error("invalid payout");
    }
    if (input.coveredNotional <= 0) {
      throw new Error("invalid notional");
    }
    if (input.termSlots < terms.minTermSlots || input.termSlots > terms.maxTermSlots) {
      throw new Error("invalid term slots");
    }
    if (input.breachDurationSlots < terms.minBreachDurationSlots || input.breachDurationSlots > input.termSlots) {
      throw new Error("invalid breach duration");
    }
    if (input.requiredObservations < terms.minRequiredObservations || input.requiredObservations > 64) {
      throw new Error("invalid required observations");
    }
    // premium >= payout * rate / 10_000 without dividing: the smallest accepted premium is
    // that product rounded up.
    const premium = this.settlementUnits(input.premiumPaid, "invalid premium");
    if (premium * BigInt(BPS) < payout * BigInt(terms.minPremiumRateBps)) {
      throw new Error("invalid premium");
    }
    if (this.livePolicies >= MAX_LIVE_POLICIES) {
      throw new Error("policy limit");
    }
    if (this.balance < this.reservedPayout) {
      throw new Error("insufficient reserve");
    }
    const nextReserved = this.reservedPayout + payout;
    if (this.balance + premium < nextReserved) {
      throw new Error("insufficient reserve");
    }

    const policyId = this.nextPolicyId++;
    this.balance += premium;
    this.reservedPayout = nextReserved;
    this.premiumCollected += premium;
    this.livePolicies += 1;
    this.policies.set(policyId, {
      policyId,
      owner,
      ...input,
      status: "active",
      registrationSlot: currentSlot,
      armed: false,
      breachStartSlot: 0,
      breachElapsedSlots: 0,
      observationCount: 0,
      lastOracleSlot: -1,
      lastObservedPrice: 0,
      lastAttestationHash: 0,
      claimPayout: 0,
      claimableSlot: 0
    });
    return policyId;
  }

  // `apply_oracle_observation`. Observations are recorded in every mode: they only move a
  // policy toward its outcome.
  recordObservation(
    policyId: number,
    observedPrice: number,
    oracleSlot: number,
    statusFlags: number,
    attestationHash: number,
    currentSlot: number
  ): PolicyState {
    const policy = this.mustPolicy(policyId);
    if (policy.status !== "active") {
      throw new Error("policy not active");
    }
    if (observedPrice < 0) {
      throw new Error("invalid observed price");
    }
    if (statusFlags !== 0) {
      throw new Error("invalid status flags");
    }
    if (attestationHash <= 0) {
      throw new Error("attestation missing");
    }
    if (oracleSlot < 0 || currentSlot < oracleSlot) {
      throw new Error("invalid oracle slot");
    }
    if (currentSlot - oracleSlot > this.oracleStaleSlots) {
      throw new Error("oracle stale");
    }
    if (oracleSlot <= policy.registrationSlot) {
      throw new Error("observation not after registration");
    }
    const priorSlot = policy.lastOracleSlot;
    if (oracleSlot <= priorSlot) {
      throw new Error("oracle slot replay");
    }

    const breached = observedPrice < policy.lowerBound || observedPrice > policy.upperBound;
    if (breached) {
      const count = policy.observationCount;
      if (count > 0 && oracleSlot - priorSlot <= this.oracleStaleSlots) {
        policy.breachElapsedSlots += oracleSlot - priorSlot;
        policy.observationCount = count + 1;
        if (
          policy.breachElapsedSlots >= policy.breachDurationSlots &&
          count + 1 >= policy.requiredObservations
        ) {
          policy.status = "claimable";
          policy.claimableSlot = currentSlot;
        }
      } else if (policy.armed && oracleSlot <= policy.registrationSlot + policy.termSlots) {
        policy.breachStartSlot = oracleSlot;
        policy.breachElapsedSlots = 0;
        policy.observationCount = 1;
      } else {
        this.resetBreach(policy);
      }
    } else {
      policy.armed = true;
      this.resetBreach(policy);
    }
    policy.lastOracleSlot = oracleSlot;
    policy.lastObservedPrice = observedPrice;
    policy.lastAttestationHash = attestationHash;
    return { ...policy };
  }

  routeClaim(owner: string, policyId: number): number {
    const policy = this.mustPolicy(policyId);
    if (policy.owner !== owner) {
      throw new Error("policy owner mismatch");
    }
    return this.payClaim(policy);
  }

  // `push_claim`: after the claim window anyone pays a claimable policy's payout to its owner,
  // which frees its live slot. The caller is paid nothing.
  pushClaim(policyId: number, currentSlot: number): { owner: string; payout: number } {
    const policy = this.mustPolicy(policyId);
    if (policy.status !== "claimable") {
      throw new Error("policy not claimable");
    }
    if (currentSlot < policy.claimableSlot + CLAIM_WINDOW_SLOTS) {
      throw new Error("claim window open");
    }
    return { owner: policy.owner, payout: this.payClaim(policy) };
  }

  private payClaim(policy: PolicyState): number {
    if (policy.status !== "claimable") {
      throw new Error("policy not claimable");
    }
    if (policy.claimPayout !== 0) {
      throw new Error("policy already claimed");
    }
    const payout = this.settlementUnits(policy.payoutAmount);
    if (this.balance < payout) {
      throw new Error("insufficient reserve");
    }
    this.closePolicy(policy, "claimed");
    this.balance -= payout;
    this.settledPayouts += payout;
    policy.claimPayout = policy.payoutAmount;
    return policy.claimPayout;
  }

  // `expire_policy`: anyone can expire an active policy once no observation can change its
  // outcome (`policy_expirable`); before that it is "policy live".
  expirePolicy(policyId: number, currentSlot: number): void {
    const policy = this.mustPolicy(policyId);
    if (policy.status !== "active") {
      throw new Error("policy not active");
    }
    if (!this.policyExpirable(policy, currentSlot)) {
      throw new Error("policy live");
    }
    this.closePolicy(policy, "expired");
  }

  livePolicyCount(): number {
    return this.livePolicies;
  }

  reserveState(): CoverReserveState {
    return {
      balance: this.settlementAmount(this.balance),
      reservedPayout: this.settlementAmount(this.reservedPayout),
      surplus: this.settlementAmount(this.balance > this.reservedPayout ? this.balance - this.reservedPayout : 0n),
      premiumCollected: this.settlementAmount(this.premiumCollected),
      settledPayouts: this.settlementAmount(this.settledPayouts)
    };
  }

  policy(policyId: number): PolicyState {
    return { ...this.mustPolicy(policyId) };
  }

  assertInvariant(): void {
    if (this.balance < 0n || this.reservedPayout < 0n || this.balance < this.reservedPayout) {
      throw new Error("cover reserve invariant");
    }
    const live = [...this.policies.values()].filter(
      (policy) => policy.status === "active" || policy.status === "claimable"
    );
    const reserved = live.reduce((total, policy) => total + this.settlementUnits(policy.payoutAmount), 0n);
    if (reserved !== this.reservedPayout) {
      throw new Error("cover reserved payout mismatch");
    }
    if (live.length !== this.livePolicies) {
      throw new Error("cover live policy mismatch");
    }
  }

  static runScenario(): ReturnType<typeof writeTelemetrySnapshot>["payload"] {
    const cover = new CoverManagerModel({ defaultRequiredObservations: 3, oracleStaleSlots: 4 });
    cover.syncAutomation(10, false);
    cover.heartbeat(1, false);
    cover.exitWithdrawalOnly();
    cover.configureProductTerms({
      minPremiumRateBps: 300,
      minTermSlots: 4,
      maxTermSlots: 64,
      minBreachDurationSlots: 2,
      minRequiredObservations: 2,
      minPayout: 100,
      minRangeWidthBps: 500
    });
    cover.fundReserve(15_000);

    const policyId = cover.registerPolicy("alice", {
      lowerBound: 9_500,
      upperBound: 10_500,
      payoutAmount: 2_800,
      termSlots: 20,
      breachDurationSlots: 4,
      requiredObservations: 3,
      coveredNotional: 4_000,
      premiumPaid: 120
    }, 8);

    // The first in-range observation arms the policy.
    cover.recordObservation(policyId, 10_000, 9, 0, 100, 9);
    cover.recordObservation(policyId, 11_000, 10, 0, 101, 10);
    cover.recordObservation(policyId, 11_200, 11, 0, 102, 11);
    cover.recordObservation(policyId, 10_100, 12, 0, 103, 12);
    const resetState = cover.policy(policyId);
    cover.recordObservation(policyId, 11_300, 13, 0, 104, 13);
    cover.recordObservation(policyId, 11_450, 15, 0, 105, 15);
    const claimableState = cover.recordObservation(policyId, 11_600, 17, 0, 106, 17);
    const payout = cover.routeClaim("alice", policyId);
    cover.assertInvariant();

    const payload = {
      policyId,
      resetState,
      claimableState,
      finalPolicy: cover.policy(policyId),
      claimRouting: { payout },
      oracleEvidence: {
        lastOracleSlot: cover.policy(policyId).lastOracleSlot,
        lastAttestationHash: cover.policy(policyId).lastAttestationHash
      },
      livePolicies: cover.livePolicyCount(),
      reserve: cover.reserveState()
    };

    writeTelemetrySnapshot("cover_manager", payload);
    return payload;
  }

  // `policy_expirable`: an observation is at most the stale window old when recorded, so one
  // that starts a breach inside the term can arrive until the term end plus that window, and
  // one that continues a breach until twice the window after the last observation.
  private policyExpirable(policy: PolicyState, currentSlot: number): boolean {
    if (policy.status !== "active") {
      return false;
    }
    if (currentSlot <= policy.registrationSlot + policy.termSlots + this.oracleStaleSlots) {
      return false;
    }
    if (policy.observationCount === 0) {
      return true;
    }
    return currentSlot > policy.lastOracleSlot + 2 * this.oracleStaleSlots;
  }

  // `close_policy`: the payout leaves the reservation and the live place is freed.
  private closePolicy(policy: PolicyState, status: "claimed" | "expired"): void {
    const payout = this.settlementUnits(policy.payoutAmount);
    if (this.reservedPayout < payout) {
      throw new Error("reserve invariant");
    }
    if (this.livePolicies <= 0) {
      throw new Error("index corrupt");
    }
    this.reservedPayout -= payout;
    this.livePolicies -= 1;
    policy.status = status;
  }

  private resetBreach(policy: PolicyState): void {
    policy.breachStartSlot = 0;
    policy.breachElapsedSlots = 0;
    policy.observationCount = 0;
  }

  private assertRiskOn(): void {
    if (this.withdrawalOnly) {
      throw new Error("withdrawal-only mode");
    }
    if (this.automationSafeMode || this.automationBacklog > this.automationBacklogCap) {
      throw new Error("cover automation unsafe");
    }
  }

  private settlementUnits(value: number, message = "invalid payout"): bigint {
    if (!Number.isFinite(value) || value <= 0) {
      throw new Error(message);
    }
    // Parse the decimal input directly, including scientific notation for small
    // amounts. Multiplication in floating point can lose a unit before conversion.
    const [coefficient, exponent = "0"] = value.toString().split("e");
    const [whole, fraction = ""] = coefficient.split(".");
    const shift = this.settlementScale + Number(exponent) - fraction.length;
    if (shift < 0) {
      throw new Error(message);
    }
    return BigInt(whole + fraction) * 10n ** BigInt(shift);
  }

  private settlementAmount(units: bigint): number {
    return Number(`${units}e-${this.settlementScale}`);
  }

  private assertNonNegative(value: number, name: string): void {
    if (!Number.isFinite(value) || value < 0) {
      throw new Error(`${name} invalid`);
    }
  }

  private mustPolicy(policyId: number): PolicyState {
    const policy = this.policies.get(policyId);
    if (!policy) {
      throw new Error(`policy ${policyId} missing`);
    }
    return policy;
  }
}
