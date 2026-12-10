type AssetBuckets = {
  usdt: number;
  usdc: number;
  kusd: number;
};

function isSafeInteger(value: number): boolean {
  return Number.isSafeInteger(value);
}

function requirePositiveSafeInteger(value: number, message: string): void {
  if (!isSafeInteger(value) || value <= 0) {
    throw new Error(message);
  }
}

function requireNonNegativeSafeInteger(value: number, message: string): void {
  if (!isSafeInteger(value) || value < 0) {
    throw new Error(message);
  }
}

class ProofBoundBridge {
  private readonly consumedInbound = new Set<string>();
  private readonly routes = new Map<string, { owner: string; governed: boolean; enabled: boolean; messageId: string }>();

  constructor(private proofAuthority: string) {}

  setProofAuthority(owner: string, caller: string, nextProofAuthority: string): void {
    if (caller !== owner) {
      throw new Error("bridge owner mismatch");
    }
    if (!nextProofAuthority) {
      throw new Error("invalid proof authority");
    }
    this.proofAuthority = nextProofAuthority;
  }

  activateRoute(route: string, caller: string): void {
    if (!route) {
      throw new Error("invalid route");
    }
    if (this.routes.has(route)) {
      throw new Error("route exists");
    }
    this.routes.set(route, { owner: caller, governed: false, enabled: true, messageId: route });
  }

  activateRouteGoverned(caller: string, route = "route", messageId = "message"): void {
    this.requireProofAuthority(caller);
    if (!route) {
      throw new Error("invalid route");
    }
    if (!messageId) {
      throw new Error("invalid governance message");
    }
    const existing = this.routes.get(route);
    if (existing && existing.messageId !== messageId) {
      throw new Error("route governance mismatch");
    }
    this.routes.set(route, { owner: caller, governed: true, enabled: true, messageId });
  }

  pauseRoute(caller: string, route: string): void {
    const state = this.mustRoute(route);
    if (state.owner !== caller) {
      throw new Error("route owner mismatch");
    }
    if (state.governed) {
      throw new Error("governed route is proof-managed");
    }
    state.enabled = false;
  }

  finalizeInbound(caller: string, route = "route", messageId = "message-1", amount = 1): void {
    this.requireProofAuthority(caller);
    this.mustRoute(route);
    if (!messageId) {
      throw new Error("invalid message");
    }
    requirePositiveSafeInteger(amount, "invalid amount");
    if (this.consumedInbound.has(messageId)) {
      throw new Error("message consumed");
    }
    this.consumedInbound.add(messageId);
  }

  private requireProofAuthority(caller: string): void {
    if (caller !== this.proofAuthority) {
      throw new Error("bridge proof authority mismatch");
    }
  }

  private mustRoute(route: string): { owner: string; governed: boolean; enabled: boolean; messageId: string } {
    const state = this.routes.get(route);
    if (!state) {
      throw new Error("route missing");
    }
    return state;
  }
}

function launchpadContribute(): number {
  throw new Error("use contribute_recorded");
}

type LaunchpadSale = {
  owner: string;
  unitPrice: number;
  softCap: number;
  hardCap: number;
  raised: number;
  closed: boolean;
  successful: boolean;
  claimInventory: number;
  claimStartSlot: number;
  claimEndSlot: number;
};

type LaunchpadAllocation = {
  sale: string;
  buyer: string;
  paymentAmount: number;
  saleAmount: number;
  claimed: number;
  refunded: boolean;
};

class LaunchpadFactoryModel {
  private owner: string | undefined;
  private readonly sales = new Map<string, LaunchpadSale>();
  private readonly allocations = new Map<string, LaunchpadAllocation>();

  initFactory(caller: string): void {
    if (this.owner) {
      throw new Error("factory initialized");
    }
    this.owner = caller;
  }

  initSale(
    caller: string,
    sale: string,
    config: { unitPrice: number; softCap: number; hardCap: number; claimStartSlot: number; claimEndSlot: number }
  ): void {
    this.requireOwner(caller);
    if (this.sales.has(sale)) {
      throw new Error("sale exists");
    }
    requirePositiveSafeInteger(config.unitPrice, "invalid unit price");
    requirePositiveSafeInteger(config.softCap, "invalid cap");
    requireNonNegativeSafeInteger(config.hardCap, "invalid cap");
    requireNonNegativeSafeInteger(config.claimStartSlot, "invalid claim window");
    requireNonNegativeSafeInteger(config.claimEndSlot, "invalid claim window");
    if (config.hardCap < config.softCap) {
      throw new Error("invalid cap");
    }
    if (config.claimEndSlot < config.claimStartSlot) {
      throw new Error("invalid claim window");
    }
    this.sales.set(sale, {
      owner: caller,
      unitPrice: config.unitPrice,
      softCap: config.softCap,
      hardCap: config.hardCap,
      raised: 0,
      closed: false,
      successful: false,
      claimInventory: 0,
      claimStartSlot: config.claimStartSlot,
      claimEndSlot: config.claimEndSlot
    });
  }

  contributeRecorded(caller: string, saleId: string, allocationId: string, paymentAmount: number): number {
    const sale = this.mustSale(saleId);
    if (this.allocations.has(allocationId)) {
      throw new Error("allocation exists");
    }
    requirePositiveSafeInteger(paymentAmount, "invalid payment");
    if (sale.closed) {
      throw new Error("sale closed");
    }
    const nextRaised = sale.raised + paymentAmount;
    if (nextRaised > sale.hardCap) {
      throw new Error("hard cap");
    }
    const saleAmount = Math.floor(paymentAmount / sale.unitPrice);
    if (saleAmount <= 0) {
      throw new Error("zero sale output");
    }
    sale.raised = nextRaised;
    this.allocations.set(allocationId, {
      sale: saleId,
      buyer: caller,
      paymentAmount,
      saleAmount,
      claimed: 0,
      refunded: false
    });
    return saleAmount;
  }

  closeSale(caller: string, saleId: string): void {
    const sale = this.mustSale(saleId);
    if (sale.owner !== caller) {
      throw new Error("sale owner mismatch");
    }
    if (sale.closed) {
      throw new Error("sale closed");
    }
    sale.closed = true;
    sale.successful = sale.raised >= sale.softCap;
  }

  depositClaimInventory(caller: string, saleId: string, amount: number): void {
    const sale = this.mustSale(saleId);
    if (sale.owner !== caller) {
      throw new Error("sale owner mismatch");
    }
    requirePositiveSafeInteger(amount, "invalid amount");
    sale.claimInventory += amount;
  }

  claimAllocation(caller: string, allocationId: string, blockHeight: number): number {
    const allocation = this.mustAllocation(allocationId);
    const sale = this.mustSale(allocation.sale);
    requireNonNegativeSafeInteger(blockHeight, "invalid block height");
    if (allocation.buyer !== caller) {
      throw new Error("buyer mismatch");
    }
    if (!sale.closed) {
      throw new Error("sale open");
    }
    if (!sale.successful) {
      throw new Error("sale failed");
    }
    if (allocation.refunded) {
      throw new Error("allocation refunded");
    }
    const claimable = this.vestedClaimable(allocation.saleAmount, sale.claimStartSlot, sale.claimEndSlot, blockHeight);
    if (claimable <= allocation.claimed) {
      throw new Error("nothing claimable");
    }
    const amount = claimable - allocation.claimed;
    if (sale.claimInventory < amount) {
      throw new Error("insufficient claim inventory");
    }
    allocation.claimed += amount;
    sale.claimInventory -= amount;
    return amount;
  }

  refundAllocation(caller: string, allocationId: string): number {
    const allocation = this.mustAllocation(allocationId);
    const sale = this.mustSale(allocation.sale);
    if (allocation.buyer !== caller) {
      throw new Error("buyer mismatch");
    }
    if (!sale.closed) {
      throw new Error("sale open");
    }
    if (sale.successful) {
      throw new Error("sale successful");
    }
    if (allocation.claimed > 0) {
      throw new Error("allocation claimed");
    }
    if (allocation.refunded) {
      throw new Error("allocation refunded");
    }
    allocation.refunded = true;
    return allocation.paymentAmount;
  }

  private requireOwner(caller: string): void {
    if (!this.owner) {
      throw new Error("factory not initialized");
    }
    if (this.owner !== caller) {
      throw new Error("factory owner mismatch");
    }
  }

  private vestedClaimable(totalAmount: number, claimStartSlot: number, claimEndSlot: number, blockHeight: number): number {
    if (blockHeight < claimStartSlot) {
      return 0;
    }
    if (claimEndSlot <= claimStartSlot || blockHeight >= claimEndSlot) {
      return totalAmount;
    }
    return Math.floor((totalAmount * (blockHeight - claimStartSlot)) / (claimEndSlot - claimStartSlot));
  }

  private mustSale(sale: string): LaunchpadSale {
    const state = this.sales.get(sale);
    if (!state) {
      throw new Error("sale missing");
    }
    return state;
  }

  private mustAllocation(allocation: string): LaunchpadAllocation {
    const state = this.allocations.get(allocation);
    if (!state) {
      throw new Error("allocation missing");
    }
    return state;
  }
}

function dlmmSwapExactIn(inputAmount: number, availableFill: number, routerPath: boolean): { used: number; output: number } {
  if (!isSafeInteger(inputAmount) || inputAmount <= 0) {
    throw new Error("invalid amount");
  }
  if (!isSafeInteger(availableFill)) {
    throw new Error("invalid fill");
  }
  const used = Math.min(inputAmount, availableFill);
  if (used <= 0) {
    throw new Error("insufficient input used");
  }
  if (routerPath && used !== inputAmount) {
    throw new Error("router partial fill");
  }
  return { used, output: used };
}

class N3xFeeReserveModel {
  basket: AssetBuckets = { usdt: 0, usdc: 0, kusd: 0 };
  feeReserves: AssetBuckets = { usdt: 0, usdc: 0, kusd: 0 };
  totalN3x = 0;

  // Basis points of each coin in the basket, summing to 10_000, and the deviation a deposit may
  // leave (`set_target_tolerance_bps`, 0 until the owner sets it).
  private targetToleranceBps = 0;

  constructor(
    private readonly mintFeeBps: number,
    private readonly redeemFeeBps: number,
    private readonly targets: AssetBuckets = { usdt: 5_000, usdc: 2_500, kusd: 2_500 }
  ) {
    this.validateFee(mintFeeBps);
    this.validateFee(redeemFeeBps);
    if (Object.values(targets).some((bps) => !isSafeInteger(bps) || bps < 0) || this.sum(targets) !== 10_000) {
      throw new Error("invalid target");
    }
  }

  setTargetTolerance(caller: string, toleranceBps: number, owner = "owner"): void {
    if (caller !== owner) {
      throw new Error("hub owner mismatch");
    }
    if (!isSafeInteger(toleranceBps) || toleranceBps < 0 || toleranceBps > 10_000) {
      throw new Error("invalid target tolerance");
    }
    this.targetToleranceBps = toleranceBps;
  }

  mint(input: AssetBuckets): number {
    for (const [asset, amount] of Object.entries(input)) {
      if (!isSafeInteger(amount)) {
        throw new Error(`invalid ${asset}`);
      }
      if (amount < 0) {
        throw new Error(`negative ${asset}`);
      }
    }
    const fees = this.fees(input, this.mintFeeBps);
    const net = this.subtract(input, fees);
    if (!this.depositOnTarget(net)) {
      throw new Error("deposit off target");
    }
    const minted = this.sum(net);
    if (minted <= 0) {
      throw new Error("zero mint");
    }
    this.addTo(this.basket, net);
    this.addTo(this.feeReserves, fees);
    this.totalN3x += minted;
    return minted;
  }

  redeem(n3xAmount: number): { paid: AssetBuckets; fees: AssetBuckets } {
    if (!isSafeInteger(n3xAmount) || n3xAmount <= 0) {
      throw new Error("invalid n3x_amount");
    }
    if (n3xAmount > this.totalN3x) {
      throw new Error("insufficient supply");
    }
    const gross = {
      usdt: Math.floor((this.basket.usdt * n3xAmount) / this.totalN3x),
      usdc: Math.floor((this.basket.usdc * n3xAmount) / this.totalN3x),
      kusd: Math.floor((this.basket.kusd * n3xAmount) / this.totalN3x)
    };
    const fees = this.fees(gross, this.redeemFeeBps);
    const paid = this.subtract(gross, fees);
    if (this.sum(paid) <= 0) {
      throw new Error("zero redemption");
    }
    this.subtractFrom(this.basket, gross);
    this.addTo(this.feeReserves, fees);
    this.totalN3x -= n3xAmount;
    return { paid, fees };
  }

  claimFees(): AssetBuckets {
    return this.claimFeesAs("owner");
  }

  claimFeesAs(caller: string, owner = "owner"): AssetBuckets {
    if (caller !== owner) {
      throw new Error("hub owner mismatch");
    }
    const claimed = { ...this.feeReserves };
    if (this.sum(claimed) <= 0) {
      throw new Error("no fees");
    }
    this.feeReserves = { usdt: 0, usdc: 0, kusd: 0 };
    return claimed;
  }

  redeemableBacking(): number {
    return this.sum(this.basket);
  }

  vaultBacking(): number {
    return this.sum(this.basket) + this.sum(this.feeReserves);
  }

  // `deposit_on_target`: the largest deviation after the deposit is within the tolerance, or
  // no larger than the largest deviation before it. Cross-multiplied, so nothing is divided.
  // An empty basket's first deposit has to be within the tolerance.
  private depositOnTarget(net: AssetBuckets): boolean {
    const before = { ...this.basket };
    const after = { usdt: before.usdt + net.usdt, usdc: before.usdc + net.usdc, kusd: before.kusd + net.kusd };
    const totalBefore = this.sum(before);
    const totalAfter = this.sum(after);
    const gapAfter = this.largestTargetGap(after);
    if (gapAfter <= this.targetToleranceBps * totalAfter) {
      return true;
    }
    if (totalBefore === 0) {
      return false;
    }
    return gapAfter * totalBefore <= this.largestTargetGap(before) * totalAfter;
  }

  // |10_000 * coin / total - target| * total for the coin furthest from its target.
  private largestTargetGap(basket: AssetBuckets): number {
    const total = this.sum(basket);
    return Math.max(
      Math.abs(10_000 * basket.usdt - this.targets.usdt * total),
      Math.abs(10_000 * basket.usdc - this.targets.usdc * total),
      Math.abs(10_000 * basket.kusd - this.targets.kusd * total)
    );
  }

  private validateFee(feeBps: number): void {
    if (!Number.isSafeInteger(feeBps) || feeBps < 0 || feeBps >= 10_000) {
      throw new Error("invalid fee");
    }
  }

  private fees(input: AssetBuckets, feeBps: number): AssetBuckets {
    return {
      usdt: Math.floor((input.usdt * feeBps) / 10_000),
      usdc: Math.floor((input.usdc * feeBps) / 10_000),
      kusd: Math.floor((input.kusd * feeBps) / 10_000)
    };
  }

  private subtract(input: AssetBuckets, fees: AssetBuckets): AssetBuckets {
    return {
      usdt: input.usdt - fees.usdt,
      usdc: input.usdc - fees.usdc,
      kusd: input.kusd - fees.kusd
    };
  }

  private addTo(target: AssetBuckets, delta: AssetBuckets): void {
    target.usdt += delta.usdt;
    target.usdc += delta.usdc;
    target.kusd += delta.kusd;
  }

  private subtractFrom(target: AssetBuckets, delta: AssetBuckets): void {
    target.usdt -= delta.usdt;
    target.usdc -= delta.usdc;
    target.kusd -= delta.kusd;
  }

  private sum(input: AssetBuckets): number {
    return input.usdt + input.usdc + input.kusd;
  }
}

class IntentSettlementModel {
  private readonly intents = new Map<string, { owner: string; minOut: number; deadlineSlot: number; status: number; fillSlot: number }>();

  openIntent(caller: string, intentId: string, minOut: number, deadlineSlot: number): void {
    if (this.intents.has(intentId)) {
      throw new Error("intent exists");
    }
    requirePositiveSafeInteger(minOut, "invalid min out");
    requireNonNegativeSafeInteger(deadlineSlot, "invalid deadline");
    this.intents.set(intentId, { owner: caller, minOut, deadlineSlot, status: 1, fillSlot: 0 });
  }

  fillIntent(caller: string, intentId: string, amountOut: number, blockHeight: number): void {
    const intent = this.mustIntent(intentId);
    requireNonNegativeSafeInteger(blockHeight, "invalid block height");
    if (intent.status !== 1) {
      throw new Error("intent not open");
    }
    if (amountOut < intent.minOut) {
      throw new Error("insufficient output");
    }
    if (blockHeight > intent.deadlineSlot) {
      throw new Error("intent expired");
    }
    intent.status = 2;
    intent.fillSlot = blockHeight;
    void caller;
  }

  state(intentId: string): { status: number; fillSlot: number } {
    const intent = this.mustIntent(intentId);
    return { status: intent.status, fillSlot: intent.fillSlot };
  }

  private mustIntent(intentId: string): { owner: string; minOut: number; deadlineSlot: number; status: number; fillSlot: number } {
    const intent = this.intents.get(intentId);
    if (!intent) {
      throw new Error("intent missing");
    }
    return intent;
  }
}

// `contracts/vaults/manager.ko`: shares are bearer tokens minted one for one with the assets
// paid in; whoever holds them may redeem. A redemption's claim slot is the request's block
// height plus the vault's delay (none for a synchronous vault, 1 by default for an async one).
class VaultManagerModel {
  private readonly vaults = new Map<string, {
    owner: string;
    shareAsset: string;
    custody: string;
    asyncRedeem: boolean;
    redeemDelaySlots: number | undefined;
    totalShares: number;
    pendingAssets: number;
  }>();
  private readonly vaultByShareAsset = new Map<string, string>();
  private readonly underlyingAssets = new Set<string>();
  private readonly shareBalances = new Map<string, number>();
  private readonly requests = new Map<string, { owner: string; vault: string; shares: number; claimSlot: number; status: number }>();

  registerVault(
    caller: string,
    vaultId: string,
    underlyingAsset: string,
    shareAsset: string,
    custody: string,
    asyncRedeem: boolean
  ): void {
    if (this.vaults.has(vaultId)) {
      throw new Error("vault exists");
    }
    // A share token is the whole claim on a vault, so it names one vault only.
    if (this.vaultByShareAsset.has(shareAsset)) {
      throw new Error("share asset already bound");
    }
    // Minting an asset a vault holds as backing would create it from nothing.
    if (shareAsset === underlyingAsset || this.underlyingAssets.has(shareAsset)) {
      throw new Error("share asset is underlying");
    }
    this.vaultByShareAsset.set(shareAsset, vaultId);
    this.underlyingAssets.add(underlyingAsset);
    this.vaults.set(vaultId, {
      owner: caller,
      shareAsset,
      custody,
      asyncRedeem,
      redeemDelaySlots: undefined,
      totalShares: 0,
      pendingAssets: 0
    });
  }

  setRedeemDelay(caller: string, vaultId: string, delaySlots: number): void {
    const vault = this.requireVault(vaultId);
    if (vault.owner !== caller) {
      throw new Error("vault owner mismatch");
    }
    if (!vault.asyncRedeem || !isSafeInteger(delaySlots) || delaySlots < 1 || delaySlots > 1_000_000) {
      throw new Error("invalid redeem delay");
    }
    vault.redeemDelaySlots = delaySlots;
  }

  deposit(caller: string, vaultId: string, amount: number): void {
    const vault = this.requireVault(vaultId);
    requirePositiveSafeInteger(amount, "invalid deposit");
    // A transfer from the custody account to itself moves nothing.
    if (caller === vault.custody) {
      throw new Error("self transfer");
    }
    this.creditShares(caller, vault.shareAsset, amount);
    vault.totalShares += amount;
  }

  transferShares(from: string, to: string, vaultId: string, amount: number): void {
    const vault = this.requireVault(vaultId);
    this.debitShares(from, vault.shareAsset, amount);
    this.creditShares(to, vault.shareAsset, amount);
  }

  requestRedeem(caller: string, vaultId: string, requestId: string, shares: number, blockHeight: number): number {
    const vault = this.requireVault(vaultId);
    if (this.requests.has(requestId)) {
      throw new Error("request exists");
    }
    requirePositiveSafeInteger(shares, "invalid shares");
    if (vault.totalShares < shares) {
      throw new Error("insufficient shares");
    }
    this.debitShares(caller, vault.shareAsset, shares);
    vault.totalShares -= shares;
    vault.pendingAssets += shares;
    const delay = vault.asyncRedeem ? vault.redeemDelaySlots ?? 1 : 0;
    const claimSlot = blockHeight + delay;
    this.requests.set(requestId, { owner: caller, vault: vaultId, shares, claimSlot, status: 1 });
    return claimSlot;
  }

  claimRedeem(caller: string, requestId: string, blockHeight: number): number {
    const request = this.requests.get(requestId);
    if (!request) {
      throw new Error("request missing");
    }
    if (request.owner !== caller) {
      throw new Error("request owner mismatch");
    }
    if (request.status !== 1 && request.status !== 3) {
      throw new Error("request not open");
    }
    if (request.status === 1 && blockHeight < request.claimSlot) {
      throw new Error("claim not ready");
    }
    this.requireVault(request.vault).pendingAssets -= request.shares;
    request.status = 2;
    return request.shares;
  }

  shareBalance(holder: string, vaultId: string): number {
    return this.shareBalances.get(`${holder}/${this.requireVault(vaultId).shareAsset}`) ?? 0;
  }

  private creditShares(holder: string, shareAsset: string, amount: number): void {
    const key = `${holder}/${shareAsset}`;
    this.shareBalances.set(key, (this.shareBalances.get(key) ?? 0) + amount);
  }

  // The ledger refuses to burn or move more share tokens than the holder has.
  private debitShares(holder: string, shareAsset: string, amount: number): void {
    const key = `${holder}/${shareAsset}`;
    const balance = this.shareBalances.get(key) ?? 0;
    if (balance < amount) {
      throw new Error("insufficient share balance");
    }
    this.shareBalances.set(key, balance - amount);
  }

  private requireVault(vaultId: string) {
    const vault = this.vaults.get(vaultId);
    if (!vault) {
      throw new Error("vault missing");
    }
    return vault;
  }
}

// `contracts/margin/portfolio_margin.ko`: an account belongs to the market of its first
// deposit. Only that market's owner locks and releases exposure, and only up to what the
// account owner approved.
class PortfolioMarginModel {
  private readonly marketOwner = new Map<string, string>();
  private readonly accountOwner = new Map<string, string>();
  private readonly accountMarket = new Map<string, string>();
  private readonly collateral = new Map<string, number>();
  private readonly exposure = new Map<string, number>();
  private readonly approval = new Map<string, number>();

  registerMarket(caller: string, marketId: string): void {
    if (this.marketOwner.has(marketId)) {
      throw new Error("market exists");
    }
    this.marketOwner.set(marketId, caller);
  }

  depositCollateral(caller: string, marketId: string, accountKey: string, amount: number): void {
    if (!this.marketOwner.has(marketId)) {
      throw new Error("market missing");
    }
    requirePositiveSafeInteger(amount, "invalid collateral");
    if (this.accountOwner.has(accountKey)) {
      this.requireAccountOwner(caller, accountKey);
      this.requireAccountMarket(marketId, accountKey);
    } else {
      this.accountOwner.set(accountKey, caller);
      this.accountMarket.set(accountKey, marketId);
    }
    this.collateral.set(accountKey, (this.collateral.get(accountKey) ?? 0) + amount);
  }

  // The account owner's consent: the most the market owner may lock. It can be lowered to the
  // exposure already locked, not below.
  approveExposure(caller: string, marketId: string, accountKey: string, maxExposure: number): void {
    this.requireAccountOwner(caller, accountKey);
    this.requireAccountMarket(marketId, accountKey);
    if (maxExposure < (this.exposure.get(accountKey) ?? 0)) {
      throw new Error("approval below locked exposure");
    }
    this.approval.set(accountKey, maxExposure);
  }

  lockExposure(caller: string, marketId: string, accountKey: string, exposureDelta: number): void {
    this.requireMarketOwner(caller, marketId);
    this.requireAccount(accountKey);
    this.requireAccountMarket(marketId, accountKey);
    requirePositiveSafeInteger(exposureDelta, "invalid exposure");
    const next = (this.exposure.get(accountKey) ?? 0) + exposureDelta;
    if (next > (this.approval.get(accountKey) ?? 0)) {
      throw new Error("exposure not approved");
    }
    this.exposure.set(accountKey, next);
  }

  releaseExposure(caller: string, marketId: string, accountKey: string, exposureDelta: number): void {
    this.requireMarketOwner(caller, marketId);
    this.requireAccount(accountKey);
    this.requireAccountMarket(marketId, accountKey);
    requirePositiveSafeInteger(exposureDelta, "invalid exposure");
    const current = this.exposure.get(accountKey) ?? 0;
    if (current < exposureDelta) {
      throw new Error("insufficient exposure");
    }
    this.exposure.set(accountKey, current - exposureDelta);
  }

  healthBps(accountKey: string): number {
    const exposure = this.exposure.get(accountKey) ?? 0;
    if (exposure === 0) {
      return 10_000;
    }
    return Math.floor(((this.collateral.get(accountKey) ?? 0) * 10_000) / exposure);
  }

  private requireMarketOwner(caller: string, marketId: string): void {
    const owner = this.marketOwner.get(marketId);
    if (!owner) {
      throw new Error("market missing");
    }
    if (owner !== caller) {
      throw new Error("market owner mismatch");
    }
  }

  private requireAccount(accountKey: string): void {
    if (!this.accountOwner.has(accountKey)) {
      throw new Error("account missing");
    }
  }

  private requireAccountOwner(caller: string, accountKey: string): void {
    this.requireAccount(accountKey);
    if (this.accountOwner.get(accountKey) !== caller) {
      throw new Error("account owner mismatch");
    }
  }

  private requireAccountMarket(marketId: string, accountKey: string): void {
    this.requireAccount(accountKey);
    if (this.accountMarket.get(accountKey) !== marketId) {
      throw new Error("account market mismatch");
    }
  }
}

describe("Audit fix simulations", () => {
  test("bridge settlement and governed activation require the proof authority", () => {
    const bridge = new ProofBoundBridge("proof-authority");
    expect(() => bridge.finalizeInbound("deployer")).toThrow("bridge proof authority mismatch");
    expect(() => bridge.activateRouteGoverned("route-owner")).toThrow("bridge proof authority mismatch");

    bridge.activateRouteGoverned("proof-authority", "route", "governance-message");
    bridge.finalizeInbound("proof-authority", "route", "message-1", 1);
    expect(() => bridge.setProofAuthority("owner", "attacker", "attacker")).toThrow("bridge owner mismatch");
    bridge.setProofAuthority("owner", "owner", "next-proof-authority");
    expect(() => bridge.finalizeInbound("proof-authority", "route", "message-2", 1)).toThrow("bridge proof authority mismatch");
    bridge.activateRouteGoverned("next-proof-authority", "route", "governance-message");
  });

  test("bridge rejects inbound replay, invalid settlement amounts, and owner control of proof-managed routes", () => {
    const bridge = new ProofBoundBridge("proof-authority");

    expect(() => bridge.finalizeInbound("proof-authority", "missing-route", "inbound-0", 1)).toThrow("route missing");
    bridge.activateRoute("direct-route", "route-owner");
    expect(() => bridge.finalizeInbound("proof-authority", "direct-route", "inbound-0", 0)).toThrow("invalid amount");
    bridge.finalizeInbound("proof-authority", "direct-route", "inbound-1", 100);
    expect(() => bridge.finalizeInbound("proof-authority", "direct-route", "inbound-1", 100)).toThrow("message consumed");

    bridge.pauseRoute("route-owner", "direct-route");
    bridge.activateRouteGoverned("proof-authority", "governed-route", "governance-message-1");
    expect(() => bridge.pauseRoute("route-owner", "governed-route")).toThrow("route owner mismatch");
    expect(() => bridge.pauseRoute("proof-authority", "governed-route")).toThrow("governed route is proof-managed");
    expect(() => bridge.activateRouteGoverned("proof-authority", "governed-route", "governance-message-2")).toThrow(
      "route governance mismatch"
    );
  });

  test("bridge inbound message ids are globally consumed across routes", () => {
    const bridge = new ProofBoundBridge("proof-authority");
    bridge.activateRoute("route-a", "owner-a");
    bridge.activateRoute("route-b", "owner-b");

    bridge.finalizeInbound("proof-authority", "route-a", "shared-message", 10);
    expect(() => bridge.finalizeInbound("proof-authority", "route-b", "shared-message", 10)).toThrow(
      "message consumed"
    );
    bridge.finalizeInbound("proof-authority", "route-b", "route-b-message", 10);
  });

  test("bridge proof authority rotation cannot be bypassed by stale signers", () => {
    const bridge = new ProofBoundBridge("proof-authority");
    bridge.activateRoute("direct-route", "route-owner");
    expect(() => bridge.setProofAuthority("owner", "owner", "")).toThrow("invalid proof authority");
    bridge.setProofAuthority("owner", "owner", "next-proof-authority");

    expect(() => bridge.finalizeInbound("proof-authority", "direct-route", "stale-finalize", 1)).toThrow(
      "bridge proof authority mismatch"
    );
    expect(() => bridge.activateRouteGoverned("proof-authority", "governed-route", "message")).toThrow(
      "bridge proof authority mismatch"
    );
    bridge.activateRouteGoverned("next-proof-authority", "governed-route", "message");
    bridge.finalizeInbound("next-proof-authority", "direct-route", "fresh-finalize", 1);
  });

  test("bridge rejects malformed route governance and settlement values without consuming messages", () => {
    const bridge = new ProofBoundBridge("proof-authority");
    expect(() => bridge.activateRoute("", "route-owner")).toThrow("invalid route");
    expect(() => bridge.activateRouteGoverned("proof-authority", "", "message")).toThrow("invalid route");
    expect(() => bridge.activateRouteGoverned("proof-authority", "route", "")).toThrow(
      "invalid governance message"
    );

    bridge.activateRoute("route", "route-owner");
    expect(() => bridge.finalizeInbound("proof-authority", "route", "", 1)).toThrow("invalid message");
    expect(() => bridge.finalizeInbound("proof-authority", "route", "fractional", 1.5)).toThrow("invalid amount");
    expect(() =>
      bridge.finalizeInbound("proof-authority", "route", "unsafe", Number.MAX_SAFE_INTEGER + 1)
    ).toThrow("invalid amount");
    bridge.finalizeInbound("proof-authority", "route", "fractional", 1);
    bridge.finalizeInbound("proof-authority", "route", "unsafe", 1);
  });

  test("only the market owner locks exposure, and only up to what the account owner approved", () => {
    const margin = new PortfolioMarginModel();
    margin.registerMarket("market-controller", "perps");
    margin.registerMarket("spot-controller", "spot");
    margin.depositCollateral("alice", "perps", "alice-margin", 500);
    // The first deposit binds the account to its market.
    expect(() => margin.depositCollateral("alice", "spot", "alice-margin", 1)).toThrow("account market mismatch");

    expect(() => margin.lockExposure("attacker", "perps", "alice-margin", 10_000)).toThrow("market owner mismatch");
    // The account owner cannot lock exposure on its own account either.
    expect(() => margin.lockExposure("alice", "perps", "alice-margin", 500)).toThrow("market owner mismatch");
    expect(() => margin.lockExposure("market-controller", "perps", "missing-margin", 10)).toThrow("account missing");
    expect(() => margin.lockExposure("spot-controller", "spot", "alice-margin", 10)).toThrow("account market mismatch");
    expect(() => margin.lockExposure("market-controller", "perps", "alice-margin", 2_500)).toThrow("exposure not approved");

    expect(() => margin.approveExposure("attacker", "perps", "alice-margin", 3_000)).toThrow("account owner mismatch");
    expect(() => margin.approveExposure("alice", "spot", "alice-margin", 3_000)).toThrow("account market mismatch");
    margin.approveExposure("alice", "perps", "alice-margin", 3_000);
    margin.lockExposure("market-controller", "perps", "alice-margin", 2_500);
    expect(margin.healthBps("alice-margin")).toBe(2_000);
    expect(() => margin.lockExposure("market-controller", "perps", "alice-margin", 501)).toThrow("exposure not approved");
    margin.lockExposure("market-controller", "perps", "alice-margin", 500);
    expect(margin.healthBps("alice-margin")).toBe(1_666);

    expect(() => margin.approveExposure("alice", "perps", "alice-margin", 2_999)).toThrow("approval below locked exposure");
    expect(() => margin.releaseExposure("alice", "perps", "alice-margin", 1_000)).toThrow("market owner mismatch");
    expect(() => margin.releaseExposure("market-controller", "perps", "alice-margin", 3_001)).toThrow("insufficient exposure");
    margin.releaseExposure("market-controller", "perps", "alice-margin", 1_000);
    expect(margin.healthBps("alice-margin")).toBe(2_500);
    margin.approveExposure("alice", "perps", "alice-margin", 2_000);
  });

  test("a vault never mints its own or another vault's underlying asset", () => {
    const vault = new VaultManagerModel();
    expect(() => vault.registerVault("owner", "launch", "n3x", "n3x", "custody", true)).toThrow("share asset is underlying");
    vault.registerVault("owner", "launch", "n3x", "vn3x", "custody", true);
    expect(() => vault.registerVault("owner", "usdt-vault", "usdt", "n3x", "custody", true)).toThrow("share asset is underlying");
    // A vault of launch vault share tokens still mints only its own token.
    vault.registerVault("owner", "wrapped", "vn3x", "wvn3x", "custody", false);
  });

  test("vault shares are bearer tokens bound to one vault, and claim slots come from the vault's delay", () => {
    const vault = new VaultManagerModel();
    vault.registerVault("owner", "vault-a", "n3x", "share-a", "custody-a", true);
    expect(() => vault.registerVault("owner", "vault-b", "n3x", "share-a", "custody-b", true)).toThrow("share asset already bound");
    vault.registerVault("owner", "vault-sync", "n3x", "share-sync", "custody-sync", false);

    expect(() => vault.deposit("custody-a", "vault-a", 1)).toThrow("self transfer");
    vault.deposit("alice", "vault-a", 100);
    expect(vault.shareBalance("alice", "vault-a")).toBe(100);

    // Whoever holds the tokens may redeem them.
    vault.transferShares("alice", "bob", "vault-a", 30);
    expect(vault.requestRedeem("bob", "vault-a", "redeem-bob", 30, 5)).toBe(6);
    expect(() => vault.requestRedeem("carol", "vault-a", "redeem-carol", 10, 5)).toThrow("insufficient share balance");
    expect(() => vault.requestRedeem("alice", "vault-a", "redeem-bob", 10, 5)).toThrow("request exists");
    expect(() => vault.requestRedeem("alice", "vault-a", "redeem-too-many", 71, 5)).toThrow("insufficient shares");

    expect(() => vault.setRedeemDelay("alice", "vault-a", 10)).toThrow("vault owner mismatch");
    expect(() => vault.setRedeemDelay("owner", "vault-a", 0)).toThrow("invalid redeem delay");
    expect(() => vault.setRedeemDelay("owner", "vault-a", 1_000_001)).toThrow("invalid redeem delay");
    expect(() => vault.setRedeemDelay("owner", "vault-sync", 10)).toThrow("invalid redeem delay");
    vault.setRedeemDelay("owner", "vault-a", 10);
    expect(vault.requestRedeem("alice", "vault-a", "redeem-a", 40, 10)).toBe(20);
    expect(vault.shareBalance("alice", "vault-a")).toBe(30);
    expect(() => vault.claimRedeem("alice", "redeem-a", 19)).toThrow("claim not ready");
    expect(() => vault.claimRedeem("bob", "redeem-a", 20)).toThrow("request owner mismatch");
    expect(() => vault.claimRedeem("alice", "missing", 20)).toThrow("request missing");
    expect(vault.claimRedeem("alice", "redeem-a", 20)).toBe(40);
    expect(() => vault.claimRedeem("alice", "redeem-a", 21)).toThrow("request not open");
    // The earlier request keeps the claim slot it was given.
    expect(vault.claimRedeem("bob", "redeem-bob", 6)).toBe(30);

    // A synchronous vault's redemption is claimable in the same block.
    vault.deposit("alice", "vault-sync", 50);
    expect(vault.requestRedeem("alice", "vault-sync", "redeem-sync", 50, 7)).toBe(7);
    expect(vault.claimRedeem("alice", "redeem-sync", 7)).toBe(50);
  });

  test("intent fills use block height for expiry and recorded fill slot", () => {
    const intents = new IntentSettlementModel();
    intents.openIntent("alice", "intent-expired", 90, 10);
    expect(() => intents.fillIntent("solver", "intent-expired", 95, 11)).toThrow("intent expired");

    intents.openIntent("alice", "intent-live", 90, 20);
    expect(() => intents.fillIntent("solver", "intent-live", 89, 12)).toThrow("insufficient output");
    intents.fillIntent("solver", "intent-live", 95, 20);
    expect(intents.state("intent-live")).toEqual({ status: 2, fillSlot: 20 });
  });

  test("launchpad requires explicit factory init, allocation-only buys, and block-height vesting", () => {
    expect(() => launchpadContribute()).toThrow("use contribute_recorded");

    const factory = new LaunchpadFactoryModel();
    expect(() =>
      factory.initSale("owner", "sale-a", {
        unitPrice: 10,
        softCap: 100,
        hardCap: 1_000,
        claimStartSlot: 10,
        claimEndSlot: 20
      })
    ).toThrow("factory not initialized");
    factory.initFactory("owner");
    expect(() => factory.initFactory("owner")).toThrow("factory initialized");
    expect(() =>
      factory.initSale("attacker", "sale-a", {
        unitPrice: 10,
        softCap: 100,
        hardCap: 1_000,
        claimStartSlot: 10,
        claimEndSlot: 20
      })
    ).toThrow("factory owner mismatch");
    expect(() =>
      factory.initSale("owner", "bad-window", {
        unitPrice: 10,
        softCap: 100,
        hardCap: 1_000,
        claimStartSlot: 20,
        claimEndSlot: 10
      })
    ).toThrow("invalid claim window");
    factory.initSale("owner", "sale-a", {
      unitPrice: 10,
      softCap: 100,
      hardCap: 1_000,
      claimStartSlot: 10,
      claimEndSlot: 20
    });
    expect(() =>
      factory.initSale("owner", "sale-a", {
        unitPrice: 10,
        softCap: 100,
        hardCap: 1_000,
        claimStartSlot: 10,
        claimEndSlot: 20
      })
    ).toThrow("sale exists");

    expect(factory.contributeRecorded("alice", "sale-a", "alloc-a", 250)).toBe(25);
    expect(() => factory.contributeRecorded("alice", "sale-a", "alloc-a", 250)).toThrow("allocation exists");
    expect(() => factory.contributeRecorded("dust", "sale-a", "alloc-dust", 9)).toThrow("zero sale output");
    expect(() => factory.contributeRecorded("bob", "sale-a", "alloc-b", 1_000)).toThrow("hard cap");
    expect(factory.contributeRecorded("bob", "sale-a", "alloc-b", 750)).toBe(75);
    expect(() => factory.claimAllocation("alice", "alloc-a", 15)).toThrow("sale open");

    factory.closeSale("owner", "sale-a");
    expect(() => factory.closeSale("owner", "sale-a")).toThrow("sale closed");
    expect(() => factory.depositClaimInventory("attacker", "sale-a", 25)).toThrow("sale owner mismatch");
    factory.depositClaimInventory("owner", "sale-a", 25);
    expect(() => factory.claimAllocation("bob", "alloc-a", 20)).toThrow("buyer mismatch");
    expect(() => factory.claimAllocation("alice", "alloc-a", 9)).toThrow("nothing claimable");
    expect(factory.claimAllocation("alice", "alloc-a", 15)).toBe(12);
    expect(factory.claimAllocation("alice", "alloc-a", 20)).toBe(13);
    expect(() => factory.claimAllocation("alice", "alloc-a", 21)).toThrow("nothing claimable");
    expect(() => factory.claimAllocation("bob", "alloc-b", 20)).toThrow("insufficient claim inventory");
  });

  test("launchpad failed-sale refunds cannot be replayed or mixed with claims", () => {
    const factory = new LaunchpadFactoryModel();
    factory.initFactory("owner");
    factory.initSale("owner", "sale-failed", {
      unitPrice: 10,
      softCap: 500,
      hardCap: 1_000,
      claimStartSlot: 1,
      claimEndSlot: 1
    });
    expect(factory.contributeRecorded("alice", "sale-failed", "alloc-failed", 100)).toBe(10);
    expect(() => factory.refundAllocation("alice", "alloc-failed")).toThrow("sale open");
    factory.closeSale("owner", "sale-failed");
    expect(() => factory.claimAllocation("alice", "alloc-failed", 1)).toThrow("sale failed");
    expect(() => factory.refundAllocation("bob", "alloc-failed")).toThrow("buyer mismatch");
    expect(factory.refundAllocation("alice", "alloc-failed")).toBe(100);
    expect(() => factory.refundAllocation("alice", "alloc-failed")).toThrow("allocation refunded");

    factory.initSale("owner", "sale-success", {
      unitPrice: 10,
      softCap: 100,
      hardCap: 1_000,
      claimStartSlot: 1,
      claimEndSlot: 1
    });
    expect(factory.contributeRecorded("carol", "sale-success", "alloc-success", 100)).toBe(10);
    factory.closeSale("owner", "sale-success");
    expect(() => factory.refundAllocation("carol", "alloc-success")).toThrow("sale successful");
  });

  test("launchpad rejects invalid config, missing ids, and cross-sale allocation collisions", () => {
    const factory = new LaunchpadFactoryModel();
    factory.initFactory("owner");

    expect(() =>
      factory.initSale("owner", "bad-price", {
        unitPrice: 0,
        softCap: 100,
        hardCap: 1_000,
        claimStartSlot: 0,
        claimEndSlot: 10
      })
    ).toThrow("invalid unit price");
    expect(() =>
      factory.initSale("owner", "bad-cap", {
        unitPrice: 10,
        softCap: 0,
        hardCap: 1_000,
        claimStartSlot: 0,
        claimEndSlot: 10
      })
    ).toThrow("invalid cap");
    expect(() =>
      factory.initSale("owner", "negative-window", {
        unitPrice: 10,
        softCap: 100,
        hardCap: 1_000,
        claimStartSlot: -1,
        claimEndSlot: 10
      })
    ).toThrow("invalid claim window");
    expect(() => factory.contributeRecorded("alice", "missing-sale", "missing-alloc", 100)).toThrow("sale missing");
    expect(() => factory.claimAllocation("alice", "missing-alloc", 10)).toThrow("allocation missing");
    expect(() => factory.refundAllocation("alice", "missing-alloc")).toThrow("allocation missing");

    factory.initSale("owner", "sale-a", {
      unitPrice: 10,
      softCap: 100,
      hardCap: 200,
      claimStartSlot: 0,
      claimEndSlot: 10
    });
    factory.initSale("owner", "sale-b", {
      unitPrice: 10,
      softCap: 100,
      hardCap: 200,
      claimStartSlot: 0,
      claimEndSlot: 10
    });
    expect(() => factory.contributeRecorded("alice", "sale-a", "alloc-zero", 0)).toThrow("invalid payment");
    expect(() => factory.contributeRecorded("alice", "sale-a", "alloc-negative", -1)).toThrow("invalid payment");
    expect(() => factory.depositClaimInventory("owner", "sale-a", 0)).toThrow("invalid amount");
    expect(() => factory.closeSale("attacker", "sale-a")).toThrow("sale owner mismatch");

    expect(factory.contributeRecorded("alice", "sale-a", "shared-alloc", 100)).toBe(10);
    expect(() => factory.contributeRecorded("bob", "sale-b", "shared-alloc", 100)).toThrow("allocation exists");
  });

  test("launchpad rejects fractional slot, cap, payment, and post-close contribution abuse", () => {
    const factory = new LaunchpadFactoryModel();
    factory.initFactory("owner");
    expect(() =>
      factory.initSale("owner", "fractional-price", {
        unitPrice: 10.5,
        softCap: 100,
        hardCap: 1_000,
        claimStartSlot: 0,
        claimEndSlot: 10
      })
    ).toThrow("invalid unit price");
    expect(() =>
      factory.initSale("owner", "fractional-cap", {
        unitPrice: 10,
        softCap: 100,
        hardCap: 1_000.5,
        claimStartSlot: 0,
        claimEndSlot: 10
      })
    ).toThrow("invalid cap");
    expect(() =>
      factory.initSale("owner", "fractional-slot", {
        unitPrice: 10,
        softCap: 100,
        hardCap: 1_000,
        claimStartSlot: 0,
        claimEndSlot: 10.5
      })
    ).toThrow("invalid claim window");

    factory.initSale("owner", "sale", {
      unitPrice: 10,
      softCap: 100,
      hardCap: 1_000,
      claimStartSlot: 10,
      claimEndSlot: 20
    });
    expect(() => factory.contributeRecorded("alice", "sale", "fractional-payment", 100.5)).toThrow("invalid payment");
    expect(factory.contributeRecorded("alice", "sale", "alloc-a", 100)).toBe(10);
    factory.closeSale("owner", "sale");
    expect(() => factory.contributeRecorded("bob", "sale", "alloc-b", 100)).toThrow("sale closed");
    factory.depositClaimInventory("owner", "sale", 10);
    expect(() => factory.claimAllocation("alice", "alloc-a", 10.5)).toThrow("invalid block height");
    expect(() => factory.claimAllocation("alice", "alloc-a", -1)).toThrow("invalid block height");
  });

  test("launchpad failed contributions and claims do not reserve ids or mutate inventory", () => {
    const factory = new LaunchpadFactoryModel();
    factory.initFactory("owner");
    factory.initSale("owner", "sale", {
      unitPrice: 10,
      softCap: 100,
      hardCap: 150,
      claimStartSlot: 0,
      claimEndSlot: 10
    });

    expect(() => factory.contributeRecorded("alice", "sale", "reusable", 200)).toThrow("hard cap");
    expect(factory.contributeRecorded("alice", "sale", "reusable", 100)).toBe(10);
    factory.closeSale("owner", "sale");
    factory.depositClaimInventory("owner", "sale", 5);
    expect(() => factory.claimAllocation("bob", "reusable", 10)).toThrow("buyer mismatch");
    expect(() => factory.claimAllocation("alice", "reusable", 10)).toThrow("insufficient claim inventory");
    factory.depositClaimInventory("owner", "sale", 5);
    expect(factory.claimAllocation("alice", "reusable", 10)).toBe(10);
  });

  test("DLMM direct partial fills remain allowed while router paths revert before retaining dust", () => {
    expect(dlmmSwapExactIn(100, 70, false)).toEqual({ used: 70, output: 70 });
    expect(() => dlmmSwapExactIn(100, 70, true)).toThrow("router partial fill");
    expect(() => dlmmSwapExactIn(100, 0, true)).toThrow("insufficient input used");
    expect(() => dlmmSwapExactIn(0, 100, true)).toThrow("invalid amount");
  });

  test("DLMM router exact fills succeed while malformed liquidity cannot spend", () => {
    expect(dlmmSwapExactIn(100, 100, true)).toEqual({ used: 100, output: 100 });
    expect(dlmmSwapExactIn(100, 150, true)).toEqual({ used: 100, output: 100 });
    expect(() => dlmmSwapExactIn(100, -1, false)).toThrow("insufficient input used");
    expect(() => dlmmSwapExactIn(-1, 100, true)).toThrow("invalid amount");
    expect(() => dlmmSwapExactIn(1.5, 100, true)).toThrow("invalid amount");
    expect(() => dlmmSwapExactIn(100, 99.5, true)).toThrow("invalid fill");
  });

  test("n3x fee reserves are excluded from redeemable basket backing and can be claimed independently", () => {
    const n3x = new N3xFeeReserveModel(100, 100);
    expect(() => n3x.claimFees()).toThrow("no fees");
    expect(() => n3x.mint({ usdt: -1, usdc: 0, kusd: 0 })).toThrow("negative usdt");
    expect(() => n3x.mint({ usdt: 0, usdc: 0, kusd: 0 })).toThrow("zero mint");
    const minted = n3x.mint({ usdt: 10_000, usdc: 5_000, kusd: 5_000 });
    expect(minted).toBe(19_800);
    expect(n3x.redeemableBacking()).toBe(19_800);
    expect(n3x.vaultBacking()).toBe(20_000);
    expect(() => n3x.claimFeesAs("attacker")).toThrow("hub owner mismatch");
    expect(() => n3x.redeem(minted + 1)).toThrow("insufficient supply");
    expect(() => n3x.redeem(0)).toThrow("invalid n3x_amount");

    const redeemed = n3x.redeem(minted);
    expect(redeemed.fees).toEqual({ usdt: 99, usdc: 49, kusd: 49 });
    expect(n3x.redeemableBacking()).toBe(0);
    expect(n3x.vaultBacking()).toBe(397);

    const claimed = n3x.claimFees();
    expect(claimed).toEqual({ usdt: 199, usdc: 99, kusd: 99 });
    expect(n3x.redeemableBacking()).toBe(0);
    expect(n3x.vaultBacking()).toBe(0);
    expect(() => n3x.claimFees()).toThrow("no fees");
  });

  test("n3x partial redemptions cannot drain fee reserves as basket backing", () => {
    const n3x = new N3xFeeReserveModel(100, 100, { usdt: 10_000, usdc: 0, kusd: 0 });
    const minted = n3x.mint({ usdt: 10_000, usdc: 0, kusd: 0 });
    expect(minted).toBe(9_900);
    expect(n3x.redeemableBacking()).toBe(9_900);
    expect(n3x.vaultBacking()).toBe(10_000);

    const firstRedeem = n3x.redeem(4_950);
    expect(firstRedeem.paid).toEqual({ usdt: 4_901, usdc: 0, kusd: 0 });
    expect(firstRedeem.fees).toEqual({ usdt: 49, usdc: 0, kusd: 0 });
    expect(n3x.redeemableBacking()).toBe(4_950);
    expect(n3x.vaultBacking()).toBe(5_099);

    const secondRedeem = n3x.redeem(4_950);
    expect(secondRedeem.paid).toEqual({ usdt: 4_901, usdc: 0, kusd: 0 });
    expect(secondRedeem.fees).toEqual({ usdt: 49, usdc: 0, kusd: 0 });
    expect(n3x.redeemableBacking()).toBe(0);
    expect(n3x.claimFees()).toEqual({ usdt: 198, usdc: 0, kusd: 0 });
    expect(n3x.vaultBacking()).toBe(0);
  });

  test("n3x rejects invalid fee settings and zero-output dust redemptions without mutating backing", () => {
    expect(() => new N3xFeeReserveModel(-1, 0)).toThrow("invalid fee");
    expect(() => new N3xFeeReserveModel(0, 10_000)).toThrow("invalid fee");
    expect(() => new N3xFeeReserveModel(0.5, 0)).toThrow("invalid fee");

    const n3x = new N3xFeeReserveModel(0, 0, { usdt: 5_000, usdc: 5_000, kusd: 0 });
    expect(n3x.mint({ usdt: 1, usdc: 1, kusd: 0 })).toBe(2);
    expect(() => n3x.redeem(1)).toThrow("zero redemption");
    expect(n3x.redeemableBacking()).toBe(2);
    expect(n3x.vaultBacking()).toBe(2);
    expect(n3x.redeem(2).paid).toEqual({ usdt: 1, usdc: 1, kusd: 0 });
  });

  test("n3x rejects fractional and unsafe amounts without moving basket or reserves", () => {
    const n3x = new N3xFeeReserveModel(100, 100, { usdt: 10_000, usdc: 0, kusd: 0 });
    expect(() => n3x.mint({ usdt: 1.5, usdc: 0, kusd: 0 })).toThrow("invalid usdt");
    expect(() => n3x.mint({ usdt: Number.MAX_SAFE_INTEGER + 1, usdc: 0, kusd: 0 })).toThrow("invalid usdt");
    expect(n3x.redeemableBacking()).toBe(0);
    expect(n3x.vaultBacking()).toBe(0);

    const minted = n3x.mint({ usdt: 10_000, usdc: 0, kusd: 0 });
    expect(() => n3x.redeem(1.5)).toThrow("invalid n3x_amount");
    expect(() => n3x.redeem(Number.MAX_SAFE_INTEGER + 1)).toThrow("invalid n3x_amount");
    expect(n3x.redeemableBacking()).toBe(9_900);
    expect(n3x.vaultBacking()).toBe(10_000);
    expect(n3x.redeem(minted).paid).toEqual({ usdt: 9_801, usdc: 0, kusd: 0 });
  });

  test("n3x deposits must stay within the target tolerance or move the basket toward its targets", () => {
    expect(() => new N3xFeeReserveModel(0, 0, { usdt: 5_000, usdc: 2_500, kusd: 2_499 })).toThrow("invalid target");
    const n3x = new N3xFeeReserveModel(0, 0, { usdt: 5_000, usdc: 2_500, kusd: 2_500 });
    expect(() => n3x.mint({ usdt: 100, usdc: 200, kusd: 300 })).toThrow("deposit off target");
    // 499 and 501 are 5 bps off their targets: refused at the default tolerance of zero.
    expect(() => n3x.mint({ usdt: 1_000, usdc: 499, kusd: 501 })).toThrow("deposit off target");
    expect(() => n3x.setTargetTolerance("attacker", 10)).toThrow("hub owner mismatch");
    expect(() => n3x.setTargetTolerance("owner", 10_001)).toThrow("invalid target tolerance");
    n3x.setTargetTolerance("owner", 10);
    expect(n3x.mint({ usdt: 1_000, usdc: 499, kusd: 501 })).toBe(2_000);
    expect(() => n3x.mint({ usdt: 0, usdc: 0, kusd: 100 })).toThrow("deposit off target");

    // With no tolerance, a deposit that narrows the largest deviation is still accepted.
    n3x.setTargetTolerance("owner", 0);
    expect(n3x.mint({ usdt: 0, usdc: 1, kusd: 0 })).toBe(1);
    expect(() => n3x.mint({ usdt: 0, usdc: 0, kusd: 1 })).toThrow("deposit off target");
    expect(n3x.redeemableBacking()).toBe(2_001);
  });

  test("n3x failed fee claims and invalid per-asset deposits leave reserves intact", () => {
    const n3x = new N3xFeeReserveModel(100, 100, { usdt: 0, usdc: 10_000, kusd: 0 });
    expect(() => n3x.mint({ usdt: 0, usdc: -1, kusd: 0 })).toThrow("negative usdc");
    expect(() => n3x.mint({ usdt: 0, usdc: 0, kusd: 1.5 })).toThrow("invalid kusd");
    expect(n3x.mint({ usdt: 0, usdc: 10_000, kusd: 0 })).toBe(9_900);
    expect(() => n3x.claimFeesAs("attacker")).toThrow("hub owner mismatch");
    expect(n3x.vaultBacking()).toBe(10_000);
    expect(n3x.claimFees()).toEqual({ usdt: 0, usdc: 100, kusd: 0 });
    expect(n3x.vaultBacking()).toBe(9_900);
  });
});
