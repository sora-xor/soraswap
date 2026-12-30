const DEFAULT_VISIBLE_FILL_LIMIT = 120;
const DEFAULT_GAS_LIMIT = 1500000;
const DEFAULT_UNIFIED_ACTIVITY_LIMIT = 28;
const DEFAULT_CANDLE_LIMIT = 96;
const DEFAULT_CANDLE_BUCKET_SECS = 900;
const DEFAULT_MODULE_ACTIVITY_LIMIT = 12;
const LIVE_FALLBACK_REFRESH_INTERVAL_MS = 15000;
const LIVE_EVENT_REFRESH_DEBOUNCE_MS = 1500;
const LIVE_RECONNECT_DELAY_MS = 2500;
const DEFAULT_TRANSACTION_POLL_INTERVAL_MS = 1000;
const DEFAULT_TRANSACTION_POLL_TIMEOUT_MS = 45000;
// A TWAMM order must start at or after the block that includes it and at most the hook
// manager's maximum wait (7200 slots by default) after it. The default start slot is this many
// blocks past the last committed height, which covers the blocks committed before inclusion.
const TWAMM_START_LEAD_SLOTS = 12;
const STORAGE_KEYS = {
  selectedEnvironment: "soraswap.trader.selectedEnvironment.v1",
  authorityByEnvironment: "soraswap.trader.authorityByEnvironment.v1",
  liveModeEnabled: "soraswap.trader.liveModeEnabled.v1",
};
const PENDING_TRADES_KEY = "soraswap.trader.pendingTrades.v1";
const TRANSACTION_HASH = /^(?!0{64}$)[0-9a-f]{64}$/;
const FAILURE_STATUSES = new Set(["Rejected", "Expired"]);
const TAIRA_XOR_ALIAS = "xor#universal";
const TAIRA_XOR_ASSET_DEFINITION_ID = "6TEAJqbb8oEPmLncoNiMRbLEK6tw";
const TAIRA_XOR_SCALE = 9;
const TAIRA_CHAIN_ID = "fc56984b-2be7-431d-840e-21514d1883f0";
const CURRENT_PIPELINE_STATUSES = new Set([
  "Queued",
  "Approved",
  "Committed",
  "Applied",
  ...FAILURE_STATUSES,
]);
const PRODUCT_DEFINITIONS = [
  { key: "swaps", label: "Swaps", contractKey: "dlmm.dlmm_router" },
  { key: "batchAuction", label: "Batch Auction", contractKey: "batch_amm.epoch_auction" },
  { key: "n3x", label: "n3x", contractKey: "n3x.n3x_hub" },
  { key: "perps", label: "Perps", contractKey: "perps.perps_engine" },
  { key: "farms", label: "Farms", contractKey: "farms.farm" },
  { key: "launchpad", label: "Launchpad", contractKey: "launchpad.sale_factory" },
  { key: "options", label: "Options", contractKey: "options.factory" },
  { key: "cover", label: "Cover", contractKey: "cover.policy_manager" },
  { key: "intents", label: "Intents", contractKey: "intents.settlement_router" },
  { key: "vaults", label: "Vaults", contractKey: "vaults.manager" },
  { key: "escrow", label: "Escrow", contractKey: "escrow.conditional_escrow" },
  { key: "operators", label: "Operators", contractKey: "operators.registry" },
  { key: "margin", label: "Margin", contractKey: "margin.portfolio_margin" },
  { key: "rwa", label: "RWA", contractKey: "rwa.market" },
  { key: "dlmmHooks", label: "DLMM Hooks", contractKey: "dlmm_hooks.hook_manager" },
];
const ACTION_RAILS = {
  swaps: {
    title: "Route Swap",
    copy: "Submit directly against the deployed router using the rollup-backed journal and candle surfaces.",
    actions: [
      {
        key: "swap_buy",
        label: "Buy Quote",
        submitLabel: "Submit Buy",
        entrypoint: "route_swap",
        fields: [
          { key: "amount_in", label: "Spend Base Amount", type: "number", min: 1, step: 1, defaultValue: 100, assetScale: "base" },
          { key: "min_out", label: "Minimum Quote Out", type: "number", min: 0, step: 1, defaultValue: 95, assetScale: "quote" },
        ],
        buildPayload: (draft) => ({
          amount_in: normalizeInteger(draft.amount_in),
          input_is_base: 1,
          min_out: normalizeInteger(draft.min_out),
        }),
      },
      {
        key: "swap_sell",
        label: "Sell Quote",
        submitLabel: "Submit Sell",
        entrypoint: "route_swap",
        fields: [
          { key: "amount_in", label: "Sell Quote Amount", type: "number", min: 1, step: 1, defaultValue: 60, assetScale: "quote" },
          { key: "min_out", label: "Minimum Base Out", type: "number", min: 0, step: 1, defaultValue: 64, assetScale: "base" },
        ],
        buildPayload: (draft) => ({
          amount_in: normalizeInteger(draft.amount_in),
          input_is_base: 0,
          min_out: normalizeInteger(draft.min_out),
        }),
      },
    ],
  },
  batchAuction: {
    title: "Epoch Auction",
    copy: "Submit, cancel, and settle xor/n3x batch auction orders against the trigger-closed epoch.",
    actions: [
      {
        key: "auction_bid",
        label: "Bid",
        submitLabel: "Submit Bid",
        entrypoint: "submit_order",
        fields: [
          { key: "order_id", label: "Order ID", type: "text", defaultValue: "bid-1" },
          { key: "amount", label: "Quote Amount", type: "number", min: 1, step: 1, defaultValue: 100 },
          { key: "limit_tick", label: "Limit Tick", type: "number", min: 1, step: 1, defaultValue: 1_000_000 },
        ],
        buildPayload: (draft) => ({
          order_id: String(draft.order_id ?? "").trim(),
          side: 1,
          amount: normalizeInteger(draft.amount),
          limit_tick: normalizeInteger(draft.limit_tick),
        }),
      },
      {
        key: "auction_ask",
        label: "Ask",
        submitLabel: "Submit Ask",
        entrypoint: "submit_order",
        fields: [
          { key: "order_id", label: "Order ID", type: "text", defaultValue: "ask-1" },
          { key: "amount", label: "Base Amount", type: "number", min: 1, step: 1, defaultValue: 100 },
          { key: "limit_tick", label: "Limit Tick", type: "number", min: 1, step: 1, defaultValue: 1_000_000 },
        ],
        buildPayload: (draft) => ({
          order_id: String(draft.order_id ?? "").trim(),
          side: 2,
          amount: normalizeInteger(draft.amount),
          limit_tick: normalizeInteger(draft.limit_tick),
        }),
      },
      {
        key: "auction_cancel",
        label: "Cancel",
        submitLabel: "Cancel Order",
        entrypoint: "cancel_order",
        fields: [
          { key: "order_id", label: "Order ID", type: "text", defaultValue: "bid-1" },
        ],
        buildPayload: (draft) => ({
          order_id: String(draft.order_id ?? "").trim(),
        }),
      },
      {
        key: "auction_settle",
        label: "Settle",
        submitLabel: "Settle Order",
        entrypoint: "settle_order",
        fields: [
          { key: "order_id", label: "Order ID", type: "text", defaultValue: "bid-1" },
        ],
        buildPayload: (draft) => ({
          order_id: String(draft.order_id ?? "").trim(),
        }),
      },
    ],
  },
  n3x: {
    title: "n3x Rails",
    copy: "Mint and redeem the stable basket from the same cockpit used for wallet-level trader activity. A mint must not move the basket further from its target weights, so the default deposit follows the 3334 / 3333 / 3333 bps targets.",
    actions: [
      {
        key: "n3x_mint",
        label: "Mint",
        submitLabel: "Submit Mint",
        entrypoint: "deposit_and_mint",
        fields: [
          { key: "usdt_in", label: "USDT In", type: "number", min: 0, step: 1, defaultValue: 3334 },
          { key: "usdc_in", label: "USDC In", type: "number", min: 0, step: 1, defaultValue: 3333 },
          { key: "kusd_in", label: "KUSD In", type: "number", min: 0, step: 1, defaultValue: 3333 },
        ],
        buildPayload: (draft) => ({
          usdt_in: normalizeInteger(draft.usdt_in),
          usdc_in: normalizeInteger(draft.usdc_in),
          kusd_in: normalizeInteger(draft.kusd_in),
        }),
      },
      {
        key: "n3x_redeem",
        label: "Redeem",
        submitLabel: "Submit Redeem",
        entrypoint: "burn_and_redeem",
        fields: [
          { key: "n3x_amount", label: "n3x Amount", type: "number", min: 1, step: 1, defaultValue: 180 },
        ],
        buildPayload: (draft) => ({
          n3x_amount: normalizeInteger(draft.n3x_amount),
        }),
      },
    ],
  },
  perps: {
    title: "Perps Rails",
    copy: "Trade against the universal-dataspace collateral pool with account-authorized oracle pricing.",
    actions: [
      {
        key: "perps_open",
        label: "Open",
        submitLabel: "Open Position",
        entrypoint: "open_position",
        fields: [
          { key: "market_id", label: "Market ID", type: "number", min: 1, step: 1, defaultValue: 1 },
          { key: "size", label: "Signed Size", type: "number", signed: true, nonzero: true, step: 1, defaultValue: 520 },
          { key: "margin", label: "Margin", type: "number", min: 1, step: 1, defaultValue: 140 },
          { key: "requested_leverage_bps", label: "Requested Leverage (bps)", type: "number", min: 0, step: 1, defaultValue: 40000 },
        ],
        buildPayload: (draft) => ({
          market_id: normalizeInteger(draft.market_id),
          size: normalizeInteger(draft.size),
          margin: normalizeInteger(draft.margin),
          requested_leverage_bps: normalizeInteger(draft.requested_leverage_bps),
        }),
      },
      {
        key: "perps_modify",
        label: "Modify",
        submitLabel: "Submit Modify",
        entrypoint: "modify_position",
        fields: [
          { key: "position_id", label: "Position ID", type: "number", min: 1, step: 1, defaultValue: 7 },
          { key: "size_delta", label: "Signed Size Delta", type: "number", signed: true, step: 1, defaultValue: 40 },
          { key: "margin_delta", label: "Signed Margin Delta", type: "number", signed: true, step: 1, defaultValue: 10 },
          { key: "requested_leverage_bps", label: "Requested Leverage (bps)", type: "number", min: 0, step: 1, defaultValue: 40000 },
        ],
        buildPayload: (draft) => ({
          position_id: normalizeInteger(draft.position_id),
          size_delta: normalizeInteger(draft.size_delta),
          margin_delta: normalizeInteger(draft.margin_delta),
          requested_leverage_bps: normalizeInteger(draft.requested_leverage_bps),
        }),
      },
      {
        key: "perps_add_margin",
        label: "Add Margin",
        submitLabel: "Add Margin",
        entrypoint: "add_margin",
        fields: [
          { key: "position_id", label: "Position ID", type: "number", min: 1, step: 1, defaultValue: 7 },
          { key: "amount", label: "Margin Amount", type: "number", min: 1, step: 1, defaultValue: 24 },
        ],
        buildPayload: (draft) => ({
          position_id: normalizeInteger(draft.position_id),
          amount: normalizeInteger(draft.amount),
        }),
      },
      {
        key: "perps_remove_margin",
        label: "Remove Margin",
        submitLabel: "Remove Margin",
        entrypoint: "remove_margin",
        fields: [
          { key: "position_id", label: "Position ID", type: "number", min: 1, step: 1, defaultValue: 7 },
          { key: "amount", label: "Margin Amount", type: "number", min: 1, step: 1, defaultValue: 12 },
        ],
        buildPayload: (draft) => ({
          position_id: normalizeInteger(draft.position_id),
          amount: normalizeInteger(draft.amount),
        }),
      },
      {
        key: "perps_close",
        label: "Close",
        submitLabel: "Close Position",
        entrypoint: "close_position",
        fields: [
          { key: "position_id", label: "Position ID", type: "number", min: 1, step: 1, defaultValue: 7 },
        ],
        buildPayload: (draft) => ({
          position_id: normalizeInteger(draft.position_id),
        }),
      },
      {
        key: "perps_claim_funding",
        label: "Claim Funding",
        submitLabel: "Claim Funding",
        entrypoint: "claim_funding_owed",
        fields: [
          {
            key: "position_id", label: "Position ID", type: "number", min: 1, step: 1, defaultValue: "",
            help: "Pays available funding to the owner of a closed or liquidated position. Any unpaid balance remains claimable.",
          },
        ],
        buildPayload: (draft) => ({ position_id: draft.position_id }),
      },
    ],
  },
  farms: {
    title: "Farm Rails",
    copy: "Stake, unwind, and claim from the live farm surface without leaving the trading frame.",
    actions: [
      {
        key: "farms_stake",
        label: "Stake",
        submitLabel: "Submit Stake",
        entrypoint: "stake",
        fields: [
          { key: "position", label: "Position", type: "text", defaultValue: "yield-alpha" },
          { key: "amount", label: "Amount", type: "number", min: 1, step: 1, defaultValue: 120 },
        ],
        buildPayload: (draft) => ({
          position: String(draft.position || "").trim(),
          amount: normalizeInteger(draft.amount),
        }),
      },
      {
        key: "farms_unstake",
        label: "Unstake",
        submitLabel: "Submit Unstake",
        entrypoint: "unstake",
        fields: [
          { key: "position", label: "Position", type: "text", defaultValue: "yield-alpha" },
          { key: "amount", label: "Amount", type: "number", min: 1, step: 1, defaultValue: 80 },
        ],
        buildPayload: (draft) => ({
          position: String(draft.position || "").trim(),
          amount: normalizeInteger(draft.amount),
        }),
      },
      {
        key: "farms_claim",
        label: "Claim",
        submitLabel: "Claim Rewards",
        entrypoint: "claim",
        fields: [
          { key: "position", label: "Position", type: "text", defaultValue: "yield-alpha" },
        ],
        buildPayload: (draft) => ({
          position: String(draft.position || "").trim(),
        }),
      },
    ],
  },
  launchpad: {
    title: "Launchpad",
    copy: "Enter the allocation ID from your contribution to check what you can claim or recover. Anyone can close a sale from its first claim block.",
    actions: [
      {
        key: "launchpad_contribute",
        label: "Contribute",
        submitLabel: "Submit Contribution",
        entrypoint: "contribute_recorded",
        reviewTerms: launchpadSaleTerms,
        fields: [
          { key: "sale", label: "Sale", type: "text", defaultValue: "seed-alpha" },
          { key: "allocation", label: "Allocation", type: "text", defaultValue: "alloc-alpha" },
          { key: "payment_amount", label: "Payment Amount", type: "number", min: 1, step: 1, defaultValue: 260 },
        ],
        buildPayload: (draft) => ({
          sale: String(draft.sale || "").trim(),
          allocation: String(draft.allocation || "").trim(),
          payment_amount: draft.payment_amount,
        }),
      },
      {
        key: "launchpad_claim",
        label: "Claim",
        submitLabel: "Claim Allocation",
        entrypoint: "claim_allocation",
        reviewTerms: launchpadAllocationTerms,
        fields: [
          { key: "allocation", label: "Allocation", type: "text", defaultValue: "alloc-alpha" },
        ],
        buildPayload: (draft) => ({
          allocation: String(draft.allocation || "").trim(),
        }),
      },
      {
        key: "launchpad_refund",
        label: "Refund",
        submitLabel: "Refund Allocation",
        entrypoint: "refund_allocation",
        reviewTerms: launchpadAllocationTerms,
        fields: [
          { key: "allocation", label: "Allocation", type: "text", defaultValue: "alloc-alpha" },
        ],
        buildPayload: (draft) => ({
          allocation: String(draft.allocation || "").trim(),
        }),
      },
      {
        key: "launchpad_close_due",
        label: "Close Due",
        submitLabel: "Close Due Sale",
        entrypoint: "close_due_sale",
        reviewTerms: launchpadSaleTerms,
        fields: [
          { key: "sale", label: "Sale", type: "text", defaultValue: "seed-alpha" },
        ],
        buildPayload: (draft) => ({
          sale: String(draft.sale || "").trim(),
        }),
      },
    ],
  },
  options: {
    title: "Options Rails",
    copy: "Write, buy, exercise and settle from the self-contained options factory. A series' writer funds its collateral and earns the premiums; a buyer pays the premium only. Oracle marks and final results are published by the configured oracle account.",
    actions: [
      {
        key: "options_buy_shout",
        label: "Buy Shout",
        submitLabel: "Buy Shout",
        entrypoint: "buy_shout",
        fields: [
          { key: "series_id", label: "Series ID", type: "number", min: 1, step: 1, defaultValue: 12 },
          { key: "notional", label: "Notional", type: "number", min: 1, step: 1, defaultValue: 220 },
        ],
        buildPayload: (draft) => ({
          series_id: normalizeInteger(draft.series_id),
          notional: normalizeInteger(draft.notional),
        }),
      },
      {
        key: "options_buy_outperformance",
        label: "Buy Outperformance",
        submitLabel: "Buy Outperformance",
        entrypoint: "buy_outperformance",
        fields: [
          { key: "series_id", label: "Series ID", type: "number", min: 1, step: 1, defaultValue: 12 },
          { key: "notional", label: "Notional", type: "number", min: 1, step: 1, defaultValue: 240 },
        ],
        buildPayload: (draft) => ({
          series_id: normalizeInteger(draft.series_id),
          notional: normalizeInteger(draft.notional),
        }),
      },
      {
        key: "options_exercise_shout",
        label: "Exercise Shout",
        submitLabel: "Exercise Shout",
        entrypoint: "exercise_shout_position",
        fields: [
          { key: "position_id", label: "Position ID", type: "number", min: 1, step: 1, defaultValue: 77 },
        ],
        buildPayload: (draft) => ({
          position_id: normalizeInteger(draft.position_id),
        }),
      },
      {
        key: "options_exercise_outperformance",
        label: "Exercise Outperformance",
        submitLabel: "Exercise Outperformance",
        entrypoint: "exercise_outperformance_position",
        fields: [
          { key: "position_id", label: "Position ID", type: "number", min: 1, step: 1, defaultValue: 80 },
        ],
        buildPayload: (draft) => ({
          position_id: normalizeInteger(draft.position_id),
        }),
      },
      {
        key: "options_settle_expired",
        label: "Settle Expired",
        submitLabel: "Settle Expired Position",
        entrypoint: "settle_expired_position",
        fields: [
          { key: "position_id", label: "Position ID", type: "number", min: 1, step: 1, defaultValue: 77 },
        ],
        buildPayload: (draft) => ({
          position_id: normalizeInteger(draft.position_id),
        }),
      },
      {
        key: "options_fund_collateral",
        label: "Write",
        submitLabel: "Fund Series Collateral",
        entrypoint: "fund_series_collateral",
        fields: [
          { key: "series_id", label: "Series ID", type: "number", min: 1, step: 1, defaultValue: 12 },
          { key: "amount", label: "Collateral Amount", type: "number", min: 1, step: 1, defaultValue: 1000 },
        ],
        buildPayload: (draft) => ({
          series_id: normalizeInteger(draft.series_id),
          amount: normalizeInteger(draft.amount),
        }),
      },
      {
        key: "options_withdraw_collateral",
        label: "Withdraw Collateral",
        submitLabel: "Withdraw Series Collateral",
        entrypoint: "withdraw_series_collateral",
        fields: [
          { key: "series_id", label: "Series ID", type: "number", min: 1, step: 1, defaultValue: 12 },
          { key: "amount", label: "Withdraw Amount", type: "number", min: 1, step: 1, defaultValue: 100 },
        ],
        buildPayload: (draft) => ({
          series_id: normalizeInteger(draft.series_id),
          amount: normalizeInteger(draft.amount),
        }),
      },
      {
        key: "options_close_series",
        label: "Close Series",
        submitLabel: "Close Series",
        entrypoint: "close_series",
        fields: [
          { key: "series_id", label: "Series ID", type: "number", min: 1, step: 1, defaultValue: 12 },
        ],
        buildPayload: (draft) => ({
          series_id: normalizeInteger(draft.series_id),
        }),
      },
    ],
  },
  cover: {
    title: "Cover Rails",
    copy: "Open policies and route claims from the same trader frame used for market activity. A breach may start within the term and must last the breach duration; the premium must reach the owner's minimum rate of the payout.",
    actions: [
      {
        key: "cover_register",
        label: "Register",
        submitLabel: "Open Policy",
        entrypoint: "register_policy",
        fields: [
          { key: "lower_bound", label: "Lower Bound", type: "number", min: 0, step: 1, defaultValue: 9000 },
          { key: "upper_bound", label: "Upper Bound", type: "number", min: 1, step: 1, defaultValue: 11000 },
          { key: "payout_amount", label: "Payout Amount", type: "number", min: 1, step: 1, defaultValue: 260 },
          { key: "term_slots", label: "Term (slots)", type: "number", min: 2, step: 1, defaultValue: 7200 },
          { key: "breach_duration_slots", label: "Breach Duration (slots)", type: "number", min: 1, step: 1, defaultValue: 10 },
          { key: "required_observations", label: "Required Observations", type: "number", min: 1, step: 1, defaultValue: 2 },
          { key: "covered_notional", label: "Covered Notional", type: "number", min: 1, step: 1, defaultValue: 1100 },
          { key: "premium_paid", label: "Premium Paid", type: "number", min: 1, step: 1, defaultValue: 32 },
        ],
        buildPayload: (draft) => ({
          lower_bound: normalizeInteger(draft.lower_bound),
          upper_bound: normalizeInteger(draft.upper_bound),
          payout_amount: normalizeInteger(draft.payout_amount),
          term_slots: normalizeInteger(draft.term_slots),
          breach_duration_slots: normalizeInteger(draft.breach_duration_slots),
          required_observations: normalizeInteger(draft.required_observations),
          covered_notional: normalizeInteger(draft.covered_notional),
          premium_paid: normalizeInteger(draft.premium_paid),
        }),
      },
      {
        key: "cover_claim",
        label: "Claim",
        submitLabel: "Route Claim",
        entrypoint: "route_claim",
        fields: [
          { key: "policy_id", label: "Policy ID", type: "number", min: 1, step: 1, defaultValue: 5 },
        ],
        buildPayload: (draft) => ({
          policy_id: normalizeInteger(draft.policy_id),
        }),
      },
    ],
  },
  intents: {
    title: "Intent Rails",
    copy: "Open, cancel, and fill solver intents from the trader cockpit.",
    actions: [
      {
        key: "intent_open",
        label: "Open",
        submitLabel: "Open Intent",
        entrypoint: "open_intent",
        fields: [
          { key: "intent_id", label: "Intent ID", type: "text", defaultValue: "intent-1" },
          { key: "amount_in", label: "Amount In", type: "number", min: 1, step: 1, defaultValue: 100 },
          { key: "min_out", label: "Minimum Out", type: "number", min: 1, step: 1, defaultValue: 97 },
          { key: "solver_fee_bps", label: "Solver Fee BPS", type: "number", min: 0, step: 1, defaultValue: 25 },
        ],
        buildPayload: (draft) => ({
          intent_id: String(draft.intent_id ?? ""),
          input_asset: "xor#universal",
          output_asset: "usdt#soraswap.universal",
          amount_in: normalizeInteger(draft.amount_in),
          min_out: normalizeInteger(draft.min_out),
          solver_fee_bps: normalizeInteger(draft.solver_fee_bps),
          deadline_slot: 1_000_000_000,
          nonce: 1,
        }),
      },
      {
        key: "intent_fill",
        label: "Fill",
        submitLabel: "Fill Intent",
        entrypoint: "fill_intent",
        fields: [
          { key: "intent_id", label: "Intent ID", type: "text", defaultValue: "intent-1" },
          { key: "amount_out", label: "Amount Out", type: "number", min: 1, step: 1, defaultValue: 99 },
        ],
        buildPayload: (draft) => ({
          intent_id: String(draft.intent_id ?? ""),
          amount_out: normalizeInteger(draft.amount_out),
        }),
      },
    ],
  },
  vaults: {
    title: "Vault Rails",
    copy: "Deposit for vault share tokens, burn them for a redemption, and claim it from the claim slot the vault sets.",
    actions: [
      {
        key: "vault_deposit",
        label: "Deposit",
        submitLabel: "Deposit",
        entrypoint: "deposit",
        fields: [
          { key: "vault_id", label: "Vault ID", type: "text", defaultValue: "n3x-savings" },
          { key: "amount", label: "Amount", type: "number", min: 1, step: 1, defaultValue: 250 },
        ],
        buildPayload: (draft) => ({
          vault_id: String(draft.vault_id ?? ""),
          amount: normalizeInteger(draft.amount),
        }),
      },
      {
        key: "vault_redeem",
        label: "Redeem",
        submitLabel: "Request Redeem",
        entrypoint: "request_redeem",
        fields: [
          { key: "vault_id", label: "Vault ID", type: "text", defaultValue: "n3x-savings" },
          { key: "request_id", label: "Request ID", type: "text", defaultValue: "redeem-1" },
          { key: "shares", label: "Shares", type: "number", min: 1, step: 1, defaultValue: 40 },
        ],
        buildPayload: (draft) => ({
          vault_id: String(draft.vault_id ?? ""),
          request_id: String(draft.request_id ?? ""),
          shares: normalizeInteger(draft.shares),
        }),
      },
      {
        key: "vault_claim",
        label: "Claim",
        submitLabel: "Claim Redemption",
        entrypoint: "claim_redeem",
        fields: [
          { key: "request_id", label: "Request ID", type: "text", defaultValue: "redeem-1" },
        ],
        buildPayload: (draft) => ({
          request_id: String(draft.request_id ?? ""),
        }),
      },
    ],
  },
  escrow: {
    title: "Conditional Escrow",
    copy: "Open, accept, cancel, and refund trigger-resident escrow agreements.",
    actions: [
      {
        key: "escrow_open",
        label: "Open",
        submitLabel: "Open Escrow",
        entrypoint: "open_escrow",
        fields: [
          { key: "escrow_id", label: "Escrow ID", type: "text", defaultValue: "escrow-1" },
          { key: "taker", label: "Taker", type: "text", defaultValue: "i105fixturetaker@universal" },
          { key: "asset", label: "Asset", type: "text", defaultValue: "n3x#soraswap.universal" },
          { key: "amount", label: "Amount", type: "number", min: 1, step: 1, defaultValue: 100 },
          { key: "expiry_slot", label: "Expiry Slot", type: "number", min: 0, step: 1, defaultValue: 1_000_000 },
          { key: "condition_code", label: "Condition Code", type: "number", min: 1, step: 1, defaultValue: 7 },
        ],
        buildPayload: (draft) => ({
          escrow_id: String(draft.escrow_id ?? "").trim(),
          taker: String(draft.taker || "").trim(),
          asset: String(draft.asset || "").trim(),
          amount: normalizeInteger(draft.amount),
          expiry_slot: normalizeInteger(draft.expiry_slot),
          condition_code: normalizeInteger(draft.condition_code),
        }),
      },
      {
        key: "escrow_accept",
        label: "Accept",
        submitLabel: "Accept Escrow",
        entrypoint: "accept_escrow",
        fields: [
          { key: "escrow_id", label: "Escrow ID", type: "text", defaultValue: "escrow-1" },
          { key: "condition_code", label: "Condition Code", type: "number", min: 1, step: 1, defaultValue: 7 },
        ],
        buildPayload: (draft) => ({
          escrow_id: String(draft.escrow_id ?? "").trim(),
          condition_code: normalizeInteger(draft.condition_code),
        }),
      },
      {
        key: "escrow_cancel",
        label: "Cancel",
        submitLabel: "Cancel Escrow",
        entrypoint: "cancel_escrow",
        fields: [
          { key: "escrow_id", label: "Escrow ID", type: "text", defaultValue: "escrow-1" },
        ],
        buildPayload: (draft) => ({
          escrow_id: String(draft.escrow_id ?? "").trim(),
        }),
      },
      {
        key: "escrow_refund",
        label: "Refund",
        submitLabel: "Refund Expired",
        entrypoint: "refund_expired",
        fields: [
          { key: "escrow_id", label: "Escrow ID", type: "text", defaultValue: "escrow-1" },
        ],
        buildPayload: (draft) => ({
          escrow_id: String(draft.escrow_id ?? "").trim(),
        }),
      },
    ],
  },
  operators: {
    title: "Operator Rails",
    copy: "Register bonded operators, post bond, heartbeat, and claim fees.",
    actions: [
      {
        key: "operator_bond",
        label: "Bond",
        submitLabel: "Post Bond",
        entrypoint: "bond",
        fields: [
          { key: "service", label: "Service", type: "text", defaultValue: "solver" },
          { key: "amount", label: "Amount", type: "number", min: 1, step: 1, defaultValue: 1000 },
        ],
        buildPayload: (draft) => ({
          service: String(draft.service ?? ""),
          amount: normalizeInteger(draft.amount),
        }),
      },
      {
        key: "operator_heartbeat",
        label: "Heartbeat",
        submitLabel: "Heartbeat",
        entrypoint: "heartbeat",
        fields: [
          { key: "service", label: "Service", type: "text", defaultValue: "solver" },
          { key: "health_bps", label: "Health BPS", type: "number", min: 0, step: 1, defaultValue: 9700 },
        ],
        buildPayload: (draft) => ({
          service: String(draft.service ?? ""),
          slot: 1,
          health_bps: normalizeInteger(draft.health_bps),
        }),
      },
    ],
  },
  margin: {
    title: "Margin Rails",
    copy: "Deposit collateral, approve the exposure your market's owner may lock, and route liquidation checks.",
    actions: [
      {
        key: "margin_deposit",
        label: "Deposit",
        submitLabel: "Deposit Collateral",
        entrypoint: "deposit_collateral",
        fields: [
          { key: "market_id", label: "Market ID", type: "text", defaultValue: "perps-btc" },
          { key: "account_key", label: "Account Key", type: "text", defaultValue: "alice" },
          { key: "amount", label: "Amount", type: "number", min: 1, step: 1, defaultValue: 500 },
        ],
        buildPayload: (draft) => ({
          market_id: String(draft.market_id ?? ""),
          account_key: String(draft.account_key ?? ""),
          amount: normalizeInteger(draft.amount),
        }),
      },
      {
        key: "margin_approve",
        label: "Approve",
        submitLabel: "Approve Exposure",
        entrypoint: "approve_exposure",
        fields: [
          { key: "market_id", label: "Market ID", type: "text", defaultValue: "perps-btc" },
          { key: "account_key", label: "Account Key", type: "text", defaultValue: "alice" },
          { key: "max_exposure", label: "Max Exposure", type: "number", min: 0, step: 1, defaultValue: 300 },
        ],
        buildPayload: (draft) => ({
          market_id: String(draft.market_id ?? ""),
          account_key: String(draft.account_key ?? ""),
          max_exposure: normalizeInteger(draft.max_exposure),
        }),
      },
      {
        key: "margin_liquidate",
        label: "Liquidate",
        submitLabel: "Liquidate",
        entrypoint: "liquidate_account",
        fields: [
          { key: "account_key", label: "Account Key", type: "text", defaultValue: "alice" },
        ],
        buildPayload: (draft) => ({
          account_key: String(draft.account_key ?? ""),
        }),
      },
    ],
  },
  rwa: {
    title: "RWA Rails",
    copy: "Issue markets, report NAV, request redemptions, and settle controller actions.",
    actions: [
      {
        key: "rwa_issue",
        label: "Issue",
        submitLabel: "Issue Lot",
        entrypoint: "issue_lot",
        fields: [
          { key: "market_id", label: "Market ID", type: "text", defaultValue: "tbill-1" },
          { key: "initial_nav_per_share", label: "NAV", type: "number", min: 1, step: 1, defaultValue: 101 },
          { key: "total_shares", label: "Shares", type: "number", min: 1, step: 1, defaultValue: 10000 },
        ],
        buildPayload: (draft) => ({
          market_id: String(draft.market_id ?? ""),
          share_asset: "rwa_tbill#soraswap.universal",
          nav_asset: "usdt#soraswap.universal",
          initial_nav_per_share: normalizeInteger(draft.initial_nav_per_share),
          total_shares: normalizeInteger(draft.total_shares),
        }),
      },
      {
        key: "rwa_redeem",
        label: "Redeem",
        submitLabel: "Request Redemption",
        entrypoint: "request_redemption",
        fields: [
          { key: "market_id", label: "Market ID", type: "text", defaultValue: "tbill-1" },
          { key: "redemption_id", label: "Redemption ID", type: "text", defaultValue: "r-1" },
          { key: "shares", label: "Shares", type: "number", min: 1, step: 1, defaultValue: 250 },
          { key: "min_payout", label: "Min Payout", type: "number", min: 1, step: 1, defaultValue: 25250 },
        ],
        buildPayload: (draft) => ({
          market_id: String(draft.market_id ?? ""),
          redemption_id: String(draft.redemption_id ?? ""),
          shares: normalizeInteger(draft.shares),
          min_payout: normalizeInteger(draft.min_payout),
        }),
      },
    ],
  },
  dlmmHooks: {
    title: "DLMM Hook Rails",
    copy: "Place limit and TWAMM orders for the DLMM surface. A TWAMM order skipped more often than the skip limit can be removed by anyone; its unrouted input returns to its owner.",
    actions: [
      {
        key: "hook_limit",
        label: "Limit",
        submitLabel: "Place Limit",
        entrypoint: "place_limit_order",
        fields: [
          { key: "order_id", label: "Order ID", type: "text", defaultValue: "order-1" },
          { key: "hook_id", label: "Hook ID", type: "text", defaultValue: "limit" },
          { key: "amount_in", label: "Amount In", type: "number", min: 1, step: 1, defaultValue: 100 },
          { key: "min_out", label: "Min Out", type: "number", min: 1, step: 1, defaultValue: 99 },
        ],
        buildPayload: (draft) => ({
          order_id: String(draft.order_id ?? ""),
          hook_id: String(draft.hook_id ?? ""),
          amount_in: normalizeInteger(draft.amount_in),
          min_out: normalizeInteger(draft.min_out),
        }),
      },
      {
        key: "hook_twamm",
        label: "TWAMM",
        submitLabel: "Schedule TWAMM",
        entrypoint: "schedule_twamm",
        fields: [
          { key: "order_id", label: "Order ID", type: "text", defaultValue: "twamm-1" },
          { key: "input_is_base", label: "Input Is Base", type: "number", min: 0, step: 1, defaultValue: 1 },
          { key: "total_in", label: "Total In", type: "number", min: 1, step: 1, defaultValue: 1_000 },
          { key: "slice_in", label: "Slice In", type: "number", min: 1, step: 1, defaultValue: 100 },
          { key: "min_total_out", label: "Min Total Out", type: "number", min: 0, step: 1, defaultValue: 950 },
          { key: "interval_slots", label: "Interval Slots", type: "number", min: 1, step: 1, defaultValue: 2 },
          {
            key: "start_slot",
            label: "Start Slot",
            type: "number",
            min: 0,
            step: 1,
            defaultValue: "",
            help: `Follows the chain: ${TWAMM_START_LEAD_SLOTS} blocks after the current height until edited.`,
          },
        ],
        buildPayload: (draft) => ({
          order_id: String(draft.order_id ?? "").trim(),
          input_is_base: normalizeInteger(draft.input_is_base),
          total_in: normalizeInteger(draft.total_in),
          slice_in: normalizeInteger(draft.slice_in),
          min_total_out: normalizeInteger(draft.min_total_out),
          interval_slots: normalizeInteger(draft.interval_slots),
          start_slot: normalizeInteger(draft.start_slot),
        }),
      },
      {
        key: "hook_twamm_cancel",
        label: "Cancel TWAMM",
        submitLabel: "Cancel TWAMM",
        entrypoint: "cancel_twamm",
        fields: [
          { key: "order_id", label: "Order ID", type: "text", defaultValue: "twamm-1" },
        ],
        buildPayload: (draft) => ({
          order_id: String(draft.order_id ?? "").trim(),
        }),
      },
      {
        key: "hook_twamm_claim",
        label: "Claim TWAMM",
        submitLabel: "Claim TWAMM",
        entrypoint: "claim_twamm",
        fields: [
          { key: "order_id", label: "Order ID", type: "text", defaultValue: "twamm-1" },
        ],
        buildPayload: (draft) => ({
          order_id: String(draft.order_id ?? "").trim(),
        }),
      },
      {
        key: "hook_twamm_remove_stale",
        label: "Remove Stale",
        submitLabel: "Remove Stale TWAMM",
        entrypoint: "remove_stale_twamm",
        fields: [
          { key: "order_id", label: "Order ID", type: "text", defaultValue: "twamm-1" },
        ],
        buildPayload: (draft) => ({
          order_id: String(draft.order_id ?? "").trim(),
        }),
      },
    ],
  },
};

const state = {
  catalog: null,
  catalogReady: false,
  environments: [],
  currentEnvironment: null,
  currentContract: null,
  selectedActionKey: "swap_buy",
  tradeDrafts: {},
  tradeDraftScope: null,
  tradeSessions: new Map(),
  tradeStorageIssue: "",
  selectedModuleKey: "swaps",
  activityFilterKey: "all",
  liveModeEnabled: loadStorage(STORAGE_KEYS.liveModeEnabled, true) !== false,
  liveConnectionState: "connecting",
  lastRefreshMs: null,
  refreshToken: 0,
  workspaceRefresh: null,
  workspaceReady: false,
  workspace: null,
  // The last committed height read for an environment, and the start slot the TWAMM draft was
  // last given from it.
  chainHeight: null,
  autoTwammStartSlot: "",
  local: {
    selectedEnvironment: loadStorage(STORAGE_KEYS.selectedEnvironment, ""),
    authorityByEnvironment: loadStorage(STORAGE_KEYS.authorityByEnvironment, {}),
  },
  live: {
    eventSource: null,
    debounceTimer: null,
    fallbackTimer: null,
    reconnectTimer: null,
    streamKey: "",
  },
};

const environmentSelect = document.querySelector("#environment-select");
const authorityInput = document.querySelector("#authority-input");
const refreshWorkspaceButton = document.querySelector("#refresh-workspace");
const clearTraderStateButton = document.querySelector("#clear-trader-state");
const clearTraderWarning = document.querySelector("#clear-trader-warning");
const statusBanner = document.querySelector("#status-banner");
const liveStatus = document.querySelector("#live-status");
const liveDetail = document.querySelector("#live-detail");
const lastRefreshDisplay = document.querySelector("#last-refresh");
const liveToggle = document.querySelector("#live-toggle");

const routerContractLabel = document.querySelector("#router-contract-label");
const routerAddress = document.querySelector("#router-address");
const routerTorii = document.querySelector("#router-torii");
const routerCallAccess = document.querySelector("#router-call-access");
const historyHeadDisplay = document.querySelector("#history-head");
const historyCountDisplay = document.querySelector("#history-count");
const recentFills = document.querySelector("#recent-fills");
const moduleRadar = document.querySelector("#module-radar");

const pairSymbol = document.querySelector("#pair-symbol");
const pairCopy = document.querySelector("#pair-copy");
const metricAvgEntry = document.querySelector("#metric-avg-entry");
const metricAvgExit = document.querySelector("#metric-avg-exit");
const metricOpenPosition = document.querySelector("#metric-open-position");
const metricRealizedPnl = document.querySelector("#metric-realized-pnl");
const metricTotalPnl = document.querySelector("#metric-total-pnl");

const chartFrame = document.querySelector("#chart-frame");
const priceChart = document.querySelector("#price-chart");
const chartTip = document.querySelector("#chart-tip");
const chartEmpty = document.querySelector("#chart-empty");
const moduleGrid = document.querySelector("#module-grid");
const focusTitle = document.querySelector("#focus-title");
const focusCopy = document.querySelector("#focus-copy");
const focusArt = document.querySelector("#focus-art");
const focusHero = document.querySelector("#focus-hero");
const focusContract = document.querySelector("#focus-contract");
const focusMetrics = document.querySelector("#focus-metrics");
const focusFeedCount = document.querySelector("#focus-feed-count");
const focusFeed = document.querySelector("#focus-feed");
const journalBody = document.querySelector("#journal-body");
const activityFilterBar = document.querySelector("#activity-filter-bar");
const activityBody = document.querySelector("#activity-body");

const tradeKicker = document.querySelector("#trade-kicker");
const tradeTitle = document.querySelector("#trade-title");
const tradeCopy = document.querySelector("#trade-copy");
const tradeModeBar = document.querySelector("#trade-mode-bar");
const tradeFields = document.querySelector("#trade-fields");
const tradeGasLimitInput = document.querySelector("#trade-gas-limit-input");
const tradePreview = document.querySelector("#trade-preview");
const tradeValidation = document.querySelector("#trade-validation");
const tradeStorageWarning = document.querySelector("#trade-storage-warning");
const tradeSubmit = document.querySelector("#trade-submit");
const tradeResult = document.querySelector("#trade-result");
const earlierTrades = document.querySelector("#earlier-trades");
const signedConfirmationDialog = document.querySelector("#signed-confirmation-dialog");
const confirmationDetailList = document.querySelector("#confirmation-detail-list");
const confirmationWarning = document.querySelector("#confirmation-warning");
const confirmationPayload = document.querySelector("#confirmation-payload");

const insightLastPrice = document.querySelector("#insight-last-price");
const insightUnrealizedPnl = document.querySelector("#insight-unrealized-pnl");
const insightWinRate = document.querySelector("#insight-win-rate");
const insightCushion = document.querySelector("#insight-cushion");
const insightBaseSpent = document.querySelector("#insight-base-spent");
const insightBaseRealized = document.querySelector("#insight-base-realized");
const insightNote = document.querySelector("#insight-note");

function loadStorage(key, fallback) {
  try {
    const raw = localStorage.getItem(key);
    if (!raw) {
      return fallback;
    }
    return JSON.parse(raw);
  } catch (error) {
    console.warn(`failed to load ${key}`, error);
    return fallback;
  }
}

function saveStorage(key, value) {
  try {
    localStorage.setItem(key, JSON.stringify(value));
  } catch (error) {
    console.warn(`failed to store ${key}`, error);
  }
}

function clearStorage(key) {
  try {
    localStorage.removeItem(key);
    return true;
  } catch (error) {
    console.warn(`failed to clear ${key}`, error);
    return false;
  }
}

function setBanner(element, text, kind = "muted") {
  element.textContent = text;
  element.className = `banner ${kind}`;
}

const SENSITIVE_JSON_KEYS = new Set([
  "privatekey",
  "secret",
  "mnemonic",
  "token",
  "accesstoken",
  "refreshtoken",
  "apitoken",
  "apikey",
  "authorization",
  "bearertoken",
  "clientsecret",
  "password",
  "passphrase",
]);

function isSensitiveJsonKey(key) {
  return SENSITIVE_JSON_KEYS.has(String(key).toLowerCase().replace(/[^a-z0-9]/g, ""));
}

function sanitizeJsonForDisplay(value) {
  if (Array.isArray(value)) {
    return value.map((entry) => sanitizeJsonForDisplay(entry));
  }
  if (value && typeof value === "object") {
    return Object.fromEntries(
      Object.entries(value)
        .filter(([key]) => !isSensitiveJsonKey(key))
        .map(([key, entry]) => [key, sanitizeJsonForDisplay(entry)]),
    );
  }
  return value;
}

function confirmationValue(value) {
  if (value === undefined || value === null || value === "") {
    return "-";
  }
  return String(value);
}

function renderConfirmationDetails(rows) {
  confirmationDetailList.replaceChildren();
  rows.forEach(([label, value]) => {
    const term = document.createElement("dt");
    term.textContent = label;
    const detail = document.createElement("dd");
    detail.textContent = confirmationValue(value);
    confirmationDetailList.append(term, detail);
  });
}

function confirmSignedMutation(details) {
  const terms = details.terms || [];
  if (!signedConfirmationDialog || typeof signedConfirmationDialog.showModal !== "function") {
    return Promise.resolve(window.confirm(["Confirm signed call?", ...terms.map((row) => row.join(" · ")), details.warningText].filter(Boolean).join("\n")));
  }

  renderConfirmationDetails([
    ["Environment", details.environment],
    ["Authority", details.authority],
    ["Contract", details.contract],
    ["Address", details.contractAddress],
    ["Action", details.action],
    ["Entrypoint", details.entrypoint],
    ...terms,
    [details.requestPath ? "Request Path" : "Gas Limit", details.requestPath || details.gasLimit],
  ]);
  confirmationPayload.textContent = JSON.stringify(sanitizeJsonForDisplay(details.payload ?? {}), null, 2);
  if (details.warningText) {
    confirmationWarning.textContent = details.warningText;
    confirmationWarning.hidden = false;
  } else {
    confirmationWarning.textContent = "";
    confirmationWarning.hidden = true;
  }

  signedConfirmationDialog.returnValue = "";
  return new Promise((resolve) => {
    const handleClose = () => {
      signedConfirmationDialog.removeEventListener("close", handleClose);
      resolve(signedConfirmationDialog.returnValue === "confirm");
    };
    signedConfirmationDialog.addEventListener("close", handleClose);
    signedConfirmationDialog.showModal();
  });
}

function renderLiveStatus() {
  const stateClass =
    state.liveConnectionState === "live"
      ? "live-live"
      : state.liveConnectionState === "paused"
        ? "live-paused"
        : state.liveConnectionState === "error"
          ? "live-error"
          : "";
  liveStatus.className = stateClass;
  const labelMap = {
    live: "Live",
    paused: "Paused",
    connecting: "Connecting…",
    error: "Reconnecting…",
  };
  liveStatus.textContent = labelMap[state.liveConnectionState] || "Connecting…";
  if (!state.liveModeEnabled) {
    liveDetail.textContent = "Live follow is paused. The workspace will only change on manual refresh or signed actions.";
    liveToggle.textContent = "Resume Live";
  } else if (state.liveConnectionState === "live") {
    liveDetail.textContent = "Following Torii events and refreshing the cockpit when the chain moves.";
    liveToggle.textContent = "Pause Live";
  } else if (state.liveConnectionState === "error") {
    liveDetail.textContent = "Event stream dropped. A slower polling fallback is active until the stream reconnects.";
    liveToggle.textContent = "Pause Live";
  } else {
    liveDetail.textContent = "Opening Torii event stream.";
    liveToggle.textContent = "Pause Live";
  }

  if (Number.isFinite(state.lastRefreshMs)) {
    lastRefreshDisplay.textContent = `Last refresh ${formatTimestamp(state.lastRefreshMs, "-")}`;
  } else {
    lastRefreshDisplay.textContent = "No refresh yet.";
  }
}

function buildUrl(path, params = {}) {
  const url = new URL(path, window.location.origin);
  Object.entries(params).forEach(([key, value]) => {
    if (value === undefined || value === null || value === "") {
      return;
    }
    url.searchParams.set(key, String(value));
  });
  return url.toString();
}

async function requestJson(url, options = {}) {
  const response = await fetch(url, options);
  const text = await response.text();
  let payload = null;
  if (text) {
    try {
      payload = JSON.parse(text);
    } catch (error) {
      throw new Error(`expected JSON from ${url} but received: ${text.slice(0, 200)}`);
    }
  }
  if (!response.ok) {
    const message =
      payload?.error
      || payload?.message
      || payload?.response_text
      || `request to ${url} failed with status ${response.status}`;
    const error = new Error(message);
    error.attemptedTxHash = payload?.attempted_tx_hash;
    error.beforeSubmission = payload?.ok === false && !payload.submitted
      && !("attempted_tx_hash" in payload) && !("tx_hash_hex" in payload)
      && ([400, 403].includes(response.status) || ["call-simulate", "call-prepare"].includes(payload.mode)
        || ["contract_call_simulation_failed", "contract_call_detached_signing_failed"].includes(payload.error_code));
    throw error;
  }
  return payload;
}

function clearLiveTimer(timerName) {
  const timer = state.live[timerName];
  if (timer) {
    window.clearTimeout(timer);
    window.clearInterval(timer);
    state.live[timerName] = null;
  }
}

function closeLiveEventSource() {
  if (state.live.eventSource) {
    state.live.eventSource.close();
    state.live.eventSource = null;
  }
}

function stopLiveInfrastructure() {
  clearLiveTimer("debounceTimer");
  clearLiveTimer("fallbackTimer");
  clearLiveTimer("reconnectTimer");
  closeLiveEventSource();
  state.live.streamKey = "";
}

function scheduleRefreshFromLive() {
  if (!state.liveModeEnabled || !state.currentEnvironment || !currentAuthority()) {
    return;
  }
  clearLiveTimer("debounceTimer");
  state.live.debounceTimer = window.setTimeout(() => {
    state.live.debounceTimer = null;
    refreshWorkspace({ reloadCatalog: false });
  }, LIVE_EVENT_REFRESH_DEBOUNCE_MS);
}

function startLiveFallbackPolling(streamKey) {
  clearLiveTimer("fallbackTimer");
  state.live.fallbackTimer = window.setInterval(() => {
    if (!state.liveModeEnabled || state.live.streamKey !== streamKey || !state.currentEnvironment || !currentAuthority()) {
      return;
    }
    refreshWorkspace({ reloadCatalog: false });
  }, LIVE_FALLBACK_REFRESH_INTERVAL_MS);
}

function ensureLiveFollow() {
  const environmentName = state.currentEnvironment?.name || "";
  const authority = currentAuthority();
  const streamKey = `${environmentName}|${authority}`;

  if (!state.liveModeEnabled || !environmentName || !authority) {
    stopLiveInfrastructure();
    state.liveConnectionState = state.liveModeEnabled ? "connecting" : "paused";
    renderLiveStatus();
    return;
  }

  if (state.live.streamKey === streamKey && state.live.eventSource) {
    return;
  }

  stopLiveInfrastructure();
  state.live.streamKey = streamKey;
  state.liveConnectionState = "connecting";
  renderLiveStatus();

  startLiveFallbackPolling(streamKey);

  if (typeof EventSource !== "function") {
    state.liveConnectionState = "error";
    renderLiveStatus();
    return;
  }

  const url = buildUrl("/api/contracts/events/sse", {
    environment: environmentName,
  });
  const source = new EventSource(url);
  state.live.eventSource = source;

  source.onopen = () => {
    if (state.live.streamKey !== streamKey) {
      source.close();
      return;
    }
    state.liveConnectionState = "live";
    renderLiveStatus();
  };

  source.onmessage = () => {
    if (state.live.streamKey !== streamKey) {
      return;
    }
    scheduleRefreshFromLive();
  };
  source.addEventListener("pipeline", () => {
    if (state.live.streamKey !== streamKey) {
      return;
    }
    scheduleRefreshFromLive();
  });

  source.onerror = () => {
    if (state.live.streamKey !== streamKey) {
      return;
    }
    closeLiveEventSource();
    state.liveConnectionState = "error";
    renderLiveStatus();
    clearLiveTimer("reconnectTimer");
    state.live.reconnectTimer = window.setTimeout(() => {
      state.live.reconnectTimer = null;
      if (state.liveModeEnabled && state.live.streamKey === streamKey) {
        ensureLiveFollow();
      }
    }, LIVE_RECONNECT_DELAY_MS);
  };
}

function requireProxySuccess(result, label) {
  if (result?.ok === true && result?.incomplete !== true) {
    return result;
  }
  const message =
    result?.error
    || result?.response_json?.error
    || result?.response_text
    || `${label} failed`;
  throw new Error(message);
}

function unwrapProxyValue(value) {
  if (
    value
    && typeof value === "object"
    && !Array.isArray(value)
    && Object.prototype.hasOwnProperty.call(value, "result")
  ) {
    return value.result;
  }
  return value;
}

async function fetchCatalog() {
  return requestJson("/api/catalog");
}

async function fetchProxyGet(path, params, signal) {
  return requestJson(buildUrl(path, params), { signal });
}

function isCanonicalTairaEnvironment(environment) {
  return environment?.chain_fingerprint?.chain === TAIRA_CHAIN_ID;
}

function validateAssetDefinition(result, selector, { isBase, isTaira, launchpadRole }) {
  const label = launchpadRole || (isBase ? "Base" : "Quote");
  const definition = requireProxySuccess(result, `${label} asset definition`).response_json;
  if (!definition || typeof definition !== "object" || Array.isArray(definition)) {
    throw new Error(`${label} asset definition response_json must be an object.`);
  }
  const spec = definition.spec;
  if (
    !spec
    || typeof spec !== "object"
    || Array.isArray(spec)
    || Object.keys(spec).length !== 1
    || !Object.prototype.hasOwnProperty.call(spec, "scale")
    || (!Number.isInteger(spec.scale) && !(launchpadRole && spec.scale === null))
    || spec.scale < 0
    || spec.scale > 28
  ) {
    throw new Error(`${label} asset definition spec.scale must be the exact JSON integer from 0 through 28.`);
  }
  if (launchpadRole && (typeof definition.id !== "string" || !definition.id || definition.id.trim() !== definition.id)) {
    throw new Error(`${label} asset definition is missing a valid ID.`);
  }
  const binding = definition.alias_binding;
  const activeAlias = typeof definition.alias === "string"
    && definition.alias.includes("#")
    && binding?.alias === definition.alias
    && ["permanent", "leased_active"].includes(binding.status)
    ? definition.alias
    : null;
  if (selector.includes("#")) {
    if (activeAlias !== selector) {
      throw new Error(`${label} asset definition is not actively bound to ${selector}.`);
    }
  } else if (definition.id !== selector) {
    throw new Error(`${label} asset definition id does not match ${selector}.`);
  }
  if (
    isTaira
    && (isBase || activeAlias === TAIRA_XOR_ALIAS || definition.id === TAIRA_XOR_ASSET_DEFINITION_ID)
    && (
      definition.id !== TAIRA_XOR_ASSET_DEFINITION_ID
      || activeAlias !== TAIRA_XOR_ALIAS
      || binding?.status !== "permanent"
      || spec.scale !== TAIRA_XOR_SCALE
    )
  ) {
    throw new Error(`${label} Taira XOR must resolve to its exact permanent asset definition with scale 9.`);
  }
  // The sale factory defaults an explicitly unrestricted asset to scale 28.
  return { id: definition.id, scale: spec.scale ?? MANIFEST_MAX_SCALE, symbol: assetTicker(activeAlias || selector) };
}

async function fetchAssetDefinition(environment, selector, { isBase, launchpadRole, signal }) {
  const environmentName = environment?.name || "";
  const result = await fetchProxyGet(
    `/api/assets/definitions/${encodeURIComponent(selector)}`,
    { environment: environmentName },
    signal,
  );
  return validateAssetDefinition(result, selector, {
    isBase,
    launchpadRole,
    isTaira: isCanonicalTairaEnvironment(environment),
  });
}

async function fetchViewBatch(environment, authority, items, gasLimit = DEFAULT_GAS_LIMIT) {
  return requestJson("/api/view/batch", {
    method: "POST",
    headers: {
      "Content-Type": "application/json",
    },
    body: JSON.stringify({
      environment,
      authority,
      gas_limit: gasLimit,
      items: items.map((item) => ({
        ...item,
        ...(item.payload === undefined
          ? {}
          : {
            payload: canonicalizeManifestPayload(
              environment,
              item.contract_address,
              item.entrypoint,
              item.payload,
            ),
          }),
      })),
    }),
  });
}

async function fetchProxyPost(path, payload, signal) {
  return requestJson(path, {
    method: "POST",
    signal,
    headers: {
      "Content-Type": "application/json",
    },
    body: JSON.stringify(payload),
  });
}

async function callView(environment, contractAddress, authority, entrypoint, payload, signal) {
  const result = requireProxySuccess(
    await fetchProxyPost("/api/view", {
      environment,
      authority,
      contract_address: contractAddress,
      entrypoint,
      payload: canonicalizeManifestPayload(environment, contractAddress, entrypoint, payload),
    }, signal),
    `view ${entrypoint}`,
  );
  return unwrapProxyValue(result.response_json);
}

async function listContractActivity(environment, contractAddress, authority, options = {}) {
  const result = requireProxySuccess(
    await fetchProxyGet("/api/contracts/events", {
      environment,
      authority,
      contract_address: contractAddress,
      event_kind: options.contractEntrypoint,
      result_ok: true,
      limit: options.limit ?? DEFAULT_VISIBLE_FILL_LIMIT * 2,
    }),
    "contract events",
  );
  const payload = unwrapProxyValue(result.response_json) || {};
  return Array.isArray(payload.items) ? payload.items.slice() : [];
}

async function fetchTransactionStatus(environment, txHashHex, signal) {
  const result = await fetchProxyGet("/api/pipeline/transactions/status", {
    environment,
    hash: txHashHex,
    scope: "global",
  }, signal);
  if (result?.upstream_status === 404 && result.status_kind === "NotFound" && result.status_scope === "global") {
    return null;
  }
  requireProxySuccess(result, "transaction status");
  const kind = requireCurrentPipelineStatusKind(result);
  const dto = result.response_json;
  if (result.upstream_status !== 200 || result.status_scope !== "global" || dto?.scope !== "global"
      || dto.hash !== txHashHex || dto.status?.kind !== kind || dto.resolved_from !== result.status_resolved_from) {
    throw new Error("The global transaction status did not match this transaction.");
  }
  if (FAILURE_STATUSES.has(kind)) return { kind };
  if (kind === "Applied" && dto.resolved_from === "state" && Number.isSafeInteger(result.status_block_height)
      && result.status_block_height > 0 && result.status_block_height === dto.status.block_height) {
    return { kind, blockHeight: result.status_block_height };
  }
  return null;
}

function requireCurrentPipelineStatusKind(result) {
  const statusKind = result?.status_kind;
  if (typeof statusKind !== "string" || !CURRENT_PIPELINE_STATUSES.has(statusKind)) {
    throw new Error("Transaction status proxy did not return a current status_kind.");
  }
  return statusKind;
}

function requireCurrentTransactionHash(result) {
  const txHashHex = result?.tx_hash_hex;
  if (typeof txHashHex !== "string" || !TRANSACTION_HASH.test(txHashHex)) {
    throw new Error("Contract call proxy did not return a current tx_hash_hex.");
  }
  return txHashHex;
}

function normalizeInteger(value) {
  if (typeof value === "number" && Number.isFinite(value)) {
    return Math.trunc(value);
  }
  if (typeof value === "string" && value.trim()) {
    const parsed = Number(value);
    if (Number.isFinite(parsed)) {
      return Math.trunc(parsed);
    }
  }
  return null;
}

function canonicalIntegerArgument(value) {
  if (typeof value === "number") {
    return Number.isSafeInteger(value) ? String(value) : null;
  }
  if (typeof value !== "string") {
    return null;
  }
  const trimmed = value.trim();
  if (!/^-?\d+$/.test(trimmed)) {
    return null;
  }
  const canonical = trimmed.replace(/^(-?)0+(?=\d)/, "$1");
  return canonical === "-0" ? "0" : canonical;
}

function canonicalFixedPointArgument(value, { unsigned = false } = {}) {
  if (typeof value === "number") {
    if (!Number.isFinite(value)) {
      return null;
    }
    value = String(value);
  }
  if (typeof value !== "string") {
    return null;
  }
  const match = /^([+-]?)(\d+)(?:\.(\d+))?$/.exec(value.trim());
  if (!match) {
    return null;
  }
  const [, sign, integerDigits, fractionDigits = ""] = match;
  const integer = integerDigits.replace(/^0+(?=\d)/, "");
  const fraction = fractionDigits.replace(/0+$/, "");
  const isZero = integer === "0" && !fraction;
  if (unsigned && sign === "-" && !isZero) {
    return null;
  }
  const canonicalSign = sign === "-" && !isZero ? "-" : "";
  return `${canonicalSign}${integer}${fraction ? `.${fraction}` : ""}`;
}

const MANIFEST_MANTISSA_LIMIT = 1n << 511n;
const MANIFEST_MAX_SCALE = 28;
// Allow room for the sign and decimal point before bounded BigInt conversion.
const MAX_MANIFEST_NUMBER_LENGTH = MANIFEST_MANTISSA_LIMIT.toString().length + 2;

function fitsManifestMantissa(value) {
  if (value.length > MAX_MANIFEST_NUMBER_LENGTH) return false;
  const mantissa = BigInt(value.replace(".", ""));
  return mantissa >= -MANIFEST_MANTISSA_LIMIT && mantissa < MANIFEST_MANTISSA_LIMIT;
}

function parseManifestNumericArgument(value, typeName) {
  let canonical;
  if (typeName === "int") {
    canonical = canonicalIntegerArgument(value);
  } else if (typeName === "quantity" || typeName === "decimal") {
    canonical = canonicalFixedPointArgument(value, { unsigned: typeName === "quantity" });
  } else {
    return { canonical: value };
  }
  if (canonical === null) {
    return { error: `must be a canonical ${typeName}.` };
  }
  if (canonicalFractionalDigits(canonical) > MANIFEST_MAX_SCALE) {
    return { error: `must have at most ${MANIFEST_MAX_SCALE} fractional digits.` };
  }
  if (!fitsManifestMantissa(canonical)) {
    return { error: "exceeds the signed 512-bit mantissa range." };
  }
  return { canonical };
}

function canonicalManifestNumericArgument(value, typeName) {
  return parseManifestNumericArgument(value, typeName).canonical ?? null;
}

function canonicalFractionalDigits(value) {
  const separator = String(value).indexOf(".");
  return separator < 0 ? 0 : String(value).length - separator - 1;
}

// Compare canonical quantities without rounding a fractional overfill away.
function quantityUnits(value) {
  const [integer, fraction = ""] = value.split(".");
  return BigInt(integer + fraction.padEnd(MANIFEST_MAX_SCALE, "0"));
}

function quantityFromUnits(units) {
  const digits = units.toString().padStart(MANIFEST_MAX_SCALE + 1, "0");
  return canonicalFixedPointArgument(`${digits.slice(0, -MANIFEST_MAX_SCALE)}.${digits.slice(-MANIFEST_MAX_SCALE)}`);
}

function fallbackCanonicalizeNumericValues(value) {
  if (typeof value === "number") {
    return canonicalIntegerArgument(value);
  }
  if (Array.isArray(value)) {
    return value.map((entry) => fallbackCanonicalizeNumericValues(entry));
  }
  if (value && typeof value === "object") {
    return Object.fromEntries(
      Object.entries(value).map(([key, entry]) => [key, fallbackCanonicalizeNumericValues(entry)]),
    );
  }
  return value;
}

function manifestEntrypoint(environmentName, contractAddress, entrypointName) {
  const environment = state.environments.find((item) => item.name === environmentName)
    || (state.currentEnvironment?.name === environmentName ? state.currentEnvironment : null);
  const contract = (environment?.contracts || []).find(
    (item) => item.contract_address === contractAddress,
  );
  return (contract?.entrypoints || []).find((item) => item.name === entrypointName) || null;
}

function canonicalizeManifestPayload(environmentName, contractAddress, entrypointName, payload) {
  const canonical = fallbackCanonicalizeNumericValues(payload);
  const entrypoint = manifestEntrypoint(environmentName, contractAddress, entrypointName);
  if (!entrypoint || !canonical || typeof canonical !== "object" || Array.isArray(canonical)) {
    return canonical;
  }
  for (const parameter of entrypoint.params || []) {
    if (
      ["int", "quantity", "decimal"].includes(parameter.type_name)
      && Object.hasOwn(canonical, parameter.name)
    ) {
      canonical[parameter.name] = canonicalManifestNumericArgument(
        payload[parameter.name],
        parameter.type_name,
      );
    }
  }
  return canonical;
}

function buildManifestPayload(action, draft) {
  const environmentName = state.currentEnvironment?.name || "";
  const contractAddress = selectedTradeModule()?.contractAddress || "";
  const rawPayload = action.buildPayload(draft);
  const entrypoint = manifestEntrypoint(environmentName, contractAddress, action.entrypoint);
  const parameterTypes = new Map(
    (entrypoint?.params || []).map((parameter) => [parameter.name, parameter.type_name]),
  );
  for (const field of action.fields) {
    if (field.type === "number" && Object.hasOwn(rawPayload, field.key)) {
      rawPayload[field.key] = canonicalManifestNumericArgument(
        draft[field.key],
        parameterTypes.get(field.key) || "int",
      );
    }
  }
  return canonicalizeManifestPayload(
    environmentName,
    contractAddress,
    action.entrypoint,
    rawPayload,
  );
}

function normalizePrice(value) {
  if (typeof value === "number" && Number.isFinite(value)) {
    return value;
  }
  if (typeof value === "string" && value.trim()) {
    const parsed = Number(value);
    if (Number.isFinite(parsed)) {
      return parsed;
    }
  }
  return null;
}

function readFillQuantity(item, field) {
  const value = item?.[field];
  // Quantities cross the JSON boundary as decimal strings. A JSON number
  // may already have lost digits before this code sees it.
  const amount = typeof value === "string" ? canonicalManifestNumericArgument(value, "quantity") : null;
  if (amount === null || (amount === "0" && field !== "minOut")) {
    throw new Error(`Swap fill #${item?.recordId ?? "?"} has an invalid ${field} quantity.`);
  }
  return amount;
}

function requireRollupItems(items, label) {
  if (!Array.isArray(items) || items.some((item) => !item || typeof item !== "object" || Array.isArray(item))) {
    throw new Error(`${label} returned an incomplete page.`);
  }
  return items;
}

function normalizeRollupFills(items) {
  return requireRollupItems(items, "Swap history")
    .map((item) => {
      const amountIn = readFillQuantity(item, "amountIn");
      const amountOut = readFillQuantity(item, "amountOut");
      const minOut = readFillQuantity(item, "minOut");
      const inputIsBase = item.inputIsBase;
      if (!Number.isSafeInteger(item.recordId) || item.recordId <= 0 || (inputIsBase !== 0 && inputIsBase !== 1)) {
        throw new Error("Swap fill has an invalid record ID or direction.");
      }
      return {
        recordId: item.recordId,
        trader: item.trader,
        inputIsBase,
        amountIn,
        amountOut,
        minOut,
        side: inputIsBase === 1 ? "buy" : "sell",
        price: normalizePrice(item.price) ?? (inputIsBase === 1
          ? Number(amountIn) / Number(amountOut)
          : Number(amountOut) / Number(amountIn)),
        protectionRatio: normalizePrice(item.protectionRatio),
        timestampMs: normalizeInteger(item.timestampMs),
        executionHash: typeof item.executionHash === "string" ? item.executionHash : null,
      };
    })
    .sort((left, right) => (right.timestampMs || right.recordId) - (left.timestampMs || left.recordId));
}

function normalizeRollupCandles(items) {
  const candles = requireRollupItems(items, "Swap candles");
  for (const { bucketStartMs, open, high, low, close } of candles) {
    if (!Number.isSafeInteger(bucketStartMs) || bucketStartMs < 0
        || ![open, high, low, close].every(Number.isFinite)) {
      throw new Error("Swap candles returned an incomplete price or timestamp.");
    }
  }
  return candles.slice().sort((left, right) => right.bucketStartMs - left.bucketStartMs);
}

function describeSwapEvent(payload, symbols) {
  // Native emissions carry the exact ABI strings, including the direction and
  // journal ID. The rollup fill DTO uses JSON numbers for those two fields.
  const recordId = payload?.record_id;
  if (typeof recordId !== "string" || !/^[1-9]\d*$/.test(recordId)
      || !["0", "1"].includes(payload.input_is_base)) {
    throw new Error("Swap event has an invalid record ID or direction.");
  }
  const fill = {
    recordId, amountIn: payload.amount_in, amountOut: payload.amount_out, minOut: payload.min_out,
  };
  const buying = payload.input_is_base === "1";
  const inputSymbol = buying ? symbols.baseSymbol : symbols.quoteSymbol;
  const outputSymbol = buying ? symbols.quoteSymbol : symbols.baseSymbol;
  const input = formatAssetAmount(readFillQuantity(fill, "amountIn"), inputSymbol);
  const output = formatAssetAmount(readFillQuantity(fill, "amountOut"), outputSymbol);
  const minimum = formatAssetAmount(readFillQuantity(fill, "minOut"), outputSymbol);
  return {
    action: buying ? "Bought quote" : "Sold quote",
    exposure: `${input} → ${output}`,
    context: `Fill #${recordId} · Min out ${minimum}`,
  };
}

function normalizeTraderActivityItems(items, contracts, symbols) {
  return requireRollupItems(items, "Trader activity")
    .map((item) => {
      const contract = item?.contract_address
        ? contracts.find((candidate) => candidate.contract_address === item.contract_address)
        : null;
      const product = PRODUCT_DEFINITIONS.find((candidate) => candidate.contractKey === contract?.contract_key);
      const moduleKey = product?.key || findPayloadString(item, ["moduleKey", "module"]) || "other";
      const eventKind = findPayloadString(item, ["event_kind"]);
      // swap_executed is a declared event emitted by all three router
      // entrypoints. Only attribute it to the deployed router address.
      let description = null;
      if (product?.key === "swaps" && eventKind === "swap_executed") {
        description = describeSwapEvent(item.payload, symbols);
      } else if (product && contract.entrypoints?.some((entry) => entry.name === eventKind)) {
        description = describeContractActivity(product, { contractEntrypoint: eventKind, contractPayload: item.payload });
      }
      return {
        moduleKey,
        moduleLabel: product?.label || findPayloadString(item, ["moduleLabel"]) || humanizeEntrypoint(moduleKey),
        timestampMs: normalizeInteger(item?.timestampMs ?? item?.timestamp_ms),
        action: findPayloadString(item, ["action"]) || description?.action || humanizeEntrypoint(eventKind || "action"),
        exposure: findPayloadString(item, ["exposure"]) || description?.exposure || summarizePayload(item?.payload),
        context: findPayloadString(item, ["context"]) || description?.context || "-",
        executionHash: findPayloadString(item, ["execution_hash_hex", "executionHash", "tx_hash_hex"]) || "-",
      };
    })
    .sort((left, right) => (right.timestampMs || 0) - (left.timestampMs || 0))
    .slice(0, DEFAULT_UNIFIED_ACTIVITY_LIMIT);
}

function normalizeModuleCards(items) {
  return (Array.isArray(items) ? items : []).map((item) => ({
    key: typeof item?.key === "string" ? item.key : "swaps",
    label: typeof item?.label === "string" ? item.label : "Swaps",
    contractKey: typeof item?.contractKey === "string" ? item.contractKey : moduleContractKey(item?.key || "swaps"),
    contractAddress: typeof item?.contractAddress === "string" ? item.contractAddress : null,
    statusTone: typeof item?.statusTone === "string" ? item.statusTone : "watch",
    statusLabel: typeof item?.statusLabel === "string" ? item.statusLabel : "Watching",
    hero: typeof item?.hero === "string" ? item.hero : "-",
    blurb: typeof item?.blurb === "string" ? item.blurb : "",
    radarValue: typeof item?.radarValue === "string" ? item.radarValue : "-",
    metrics: Array.isArray(item?.metrics)
      ? item.metrics.map((metric) => ({
        label: typeof metric?.label === "string" ? metric.label : "Metric",
        value: typeof metric?.value === "string" ? metric.value : "-",
      }))
      : [],
  }));
}

function normalizeActivityItems(items) {
  return items
    .map((item) => {
      const timestampMs = normalizeInteger(item?.timestamp_ms);
      return {
        authority: typeof item?.authority === "string" ? item.authority : null,
        timestampMs,
        entrypointHash: typeof item?.tx_hash_hex === "string"
          ? item.tx_hash_hex
          : (typeof item?.entrypoint_hash === "string" ? item.entrypoint_hash : null),
        contractAddress: typeof item?.contract_address === "string" ? item.contract_address : null,
        contractAlias: typeof item?.contract_alias === "string" ? item.contract_alias : null,
        contractEntrypoint: typeof item?.event_kind === "string"
          ? item.event_kind
          : (typeof item?.contract_entrypoint === "string" ? item.contract_entrypoint : null),
        resultOk: item?.result_ok === undefined ? null : Boolean(item.result_ok),
        contractPayload: item?.payload && typeof item.payload === "object"
          ? item.payload
          : (item?.contract_payload && typeof item.contract_payload === "object"
            ? item.contract_payload
            : null),
        blockHeight: normalizeInteger(item?.block_height),
        module: typeof item?.module === "string" ? item.module : null,
        participants: Array.isArray(item?.participants) ? item.participants.filter((value) => typeof value === "string") : [],
        assetIds: Array.isArray(item?.asset_ids) ? item.asset_ids.filter((value) => typeof value === "string") : [],
        provenance: typeof item?.provenance === "string" ? item.provenance : null,
      };
    })
    .sort((left, right) => (right.timestampMs || 0) - (left.timestampMs || 0));
}

function currentAuthority() {
  return authorityInput.value.trim();
}

function workspaceIdentity() {
  return state.currentEnvironment && currentAuthority()
    ? JSON.stringify([tradeScope(), state.currentContract?.contract_address])
    : "";
}

function workspaceMatchesIdentity(identity) {
  return Boolean(identity) && state.workspace?.identity === identity;
}

function synchronizeWorkspaceIdentity() {
  const identity = workspaceIdentity();
  if (state.tradeDraftScope !== identity) {
    cancelTradeStatusChecks();
    state.tradeDraftScope = identity;
    state.tradeDrafts = {};
    state.autoTwammStartSlot = "";
    tradeGasLimitInput.value = String(DEFAULT_GAS_LIMIT);
  }
  if (state.chainHeight?.identity !== identity) state.chainHeight = null;
  if (state.workspace && state.workspace.identity !== identity) {
    state.workspace = null;
    state.workspaceReady = false;
  }
  return identity;
}

function assetTicker(assetId) {
  const text = String(assetId || "").trim();
  if (!text) {
    return "?";
  }
  const symbol = text.split("#")[0] || text;
  return symbol.toUpperCase();
}

function truncateMiddle(value, left = 10, right = 6) {
  if (!value || value.length <= left + right + 1) {
    return value || "-";
  }
  return `${value.slice(0, left)}…${value.slice(-right)}`;
}

function formatCount(value) {
  if (!Number.isFinite(value)) {
    return "-";
  }
  return new Intl.NumberFormat().format(value);
}

function formatAmount(value, maximumFractionDigits = 4) {
  if (!Number.isFinite(value)) {
    return "-";
  }
  return new Intl.NumberFormat(undefined, {
    minimumFractionDigits: 0,
    maximumFractionDigits,
  }).format(value);
}

const quantityFormatter = new Intl.NumberFormat(undefined, { maximumFractionDigits: MANIFEST_MAX_SCALE });

function viewQuantity(value) {
  const amount = canonicalManifestNumericArgument(value ?? "0", "quantity");
  if (amount === null) {
    throw new Error("Contract view returned an invalid quantity.");
  }
  // Format the decimal string directly so tiny balances and large whole
  // amounts retain their exact digits. Determine zero before localization.
  return { text: quantityFormatter.format(amount), positive: amount !== "0" };
}

function formatAssetAmount(value, symbol, maximumFractionDigits = 4) {
  if (typeof value === "string") {
    return `${viewQuantity(value).text} ${symbol}`;
  }
  if (!Number.isFinite(value)) {
    return "-";
  }
  return `${formatAmount(value, maximumFractionDigits)} ${symbol}`;
}

function formatSignedAssetAmount(value, symbol) {
  if (!Number.isFinite(value)) {
    return "-";
  }
  const sign = value > 0 ? "+" : value < 0 ? "-" : "";
  return `${sign}${formatAmount(Math.abs(value), 4)} ${symbol}`;
}

function formatSwapPnl(value, symbol, metrics) {
  return metrics.realizedPnlBase === null ? "Unknown" : formatSignedAssetAmount(value, symbol);
}

function formatPercent(ratio) {
  if (!Number.isFinite(ratio)) {
    return "-";
  }
  return `${formatAmount(ratio * 100, 2)}%`;
}

function formatTimestamp(timestampMs, fallbackLabel) {
  if (!Number.isFinite(timestampMs) || timestampMs <= 0) {
    return fallbackLabel || "-";
  }
  return new Intl.DateTimeFormat(undefined, {
    month: "short",
    day: "numeric",
    hour: "2-digit",
    minute: "2-digit",
  }).format(new Date(timestampMs));
}

function pairLabel(baseSymbol, quoteSymbol) {
  return `${baseSymbol} / ${quoteSymbol}`;
}

function normalizeTupleValue(raw) {
  const value = unwrapProxyValue(raw);
  if (Array.isArray(value)) {
    return value;
  }
  if (value && typeof value === "object") {
    return Object.values(value);
  }
  return null;
}

function formatBasisPoints(value) {
  if (!Number.isFinite(value)) {
    return "-";
  }
  return `${formatAmount(value / 100, 2)}%`;
}

function formatRatioBasisPoints(value) {
  if (!Number.isFinite(value)) {
    return "-";
  }
  return formatPercent(value / 10000);
}

function joinCompact(parts) {
  return parts.filter(Boolean).join(" · ");
}

function createMetric(label, value) {
  return { label, value: value || "-" };
}

function findPayloadInteger(payload, names) {
  if (!payload || typeof payload !== "object") {
    return null;
  }
  for (const name of names) {
    const value = normalizeInteger(payload[name]);
    if (value !== null) {
      return value;
    }
  }
  return null;
}

function findPayloadAmount(payload, names, type = "quantity") {
  for (const name of names) {
    const amount = canonicalManifestNumericArgument(payload[name], type);
    if (amount !== null) return quantityFormatter.format(amount);
  }
  return null;
}

function findPayloadString(payload, names) {
  if (!payload || typeof payload !== "object") {
    return null;
  }
  for (const name of names) {
    const raw = payload[name];
    if (typeof raw === "string" && raw.trim()) {
      return raw.trim();
    }
  }
  return null;
}

function humanizeEntrypoint(entrypoint) {
  if (!entrypoint) {
    return "Contract call";
  }
  const explicit = {
    route_swap: "Route swap",
    submit_order: "Submitted auction order",
    cancel_order: "Cancelled auction order",
    settle_order: "Settled auction order",
    deposit_and_mint: "Minted n3x",
    burn_and_redeem: "Redeemed n3x",
    open_position: "Opened perp",
    modify_position: "Modified perp",
    close_position: "Closed perp",
    claim_funding_owed: "Claimed funding",
    add_margin: "Added margin",
    remove_margin: "Removed margin",
    sync_funding: "Synced funding",
    run_liquidation_pass: "Ran liquidation pass",
    stake: "Staked farm",
    unstake: "Unstaked farm",
    claim: "Claimed rewards",
    contribute_recorded: "Contributed to sale",
    claim_allocation: "Claimed tokens",
    refund_allocation: "Refunded payment",
    create_series: "Created option series",
    buy_option: "Bought option",
    settle_series: "Settled series",
    exercise: "Exercised option",
    register_policy: "Opened cover",
    claim_policy: "Claimed cover",
    fund_series_collateral: "Funded series collateral",
    withdraw_series_collateral: "Withdrew series collateral",
    settle_expired_position: "Settled expired option",
    close_series: "Closed option series",
    close_due_sale: "Closed due sale",
    deposit: "Deposited to vault",
    request_redeem: "Requested vault redemption",
    claim_redeem: "Claimed vault redemption",
    approve_exposure: "Approved margin exposure",
    schedule_twamm: "Scheduled TWAMM",
    cancel_twamm: "Cancelled TWAMM",
    claim_twamm: "Claimed TWAMM",
    remove_stale_twamm: "Removed stale TWAMM",
    open_escrow: "Opened escrow",
    accept_escrow: "Accepted escrow",
    cancel_escrow: "Cancelled escrow",
    refund_expired: "Refunded escrow",
  };
  if (explicit[entrypoint]) {
    return explicit[entrypoint];
  }
  return entrypoint
    .split("_")
    .filter(Boolean)
    .map((segment) => segment[0].toUpperCase() + segment.slice(1))
    .join(" ");
}

function summarizePayload(payload) {
  if (!payload || typeof payload !== "object") {
    return "-";
  }
  const parts = [];
  Object.entries(payload).some(([key, value]) => {
    if (value === null || value === undefined || value === "") {
      return false;
    }
    if (typeof value === "object") {
      return false;
    }
    parts.push(`${key}=${value}`);
    return parts.length >= 3;
  });
  return parts.length ? parts.join(" · ") : "-";
}

function moduleStatusRank(statusTone) {
  return (
    {
      live: 0,
      watch: 1,
      guarded: 2,
      missing: 3,
      error: 4,
    }[statusTone] ?? 5
  );
}

function moduleContractKey(moduleKey) {
  return PRODUCT_DEFINITIONS.find((definition) => definition.key === moduleKey)?.contractKey || moduleKey;
}

function resolveEnvironmentContract(environment, contractKey) {
  if (!environment) {
    return null;
  }
  return (
    (environment.contracts || []).find((contract) => contract.contract_key === contractKey)
    || null
  );
}

function workspaceModules() {
  return Array.isArray(state.workspace?.modules) ? state.workspace.modules : [];
}

function availableModuleKey(candidateKey) {
  const modules = workspaceModules();
  if (candidateKey && modules.some((module) => module.key === candidateKey)) {
    return candidateKey;
  }
  return modules[0]?.key || "swaps";
}

function currentSelectedModule() {
  const key = availableModuleKey(state.selectedModuleKey);
  return workspaceModules().find((module) => module.key === key) || null;
}

function currentActionRail() {
  return ACTION_RAILS[availableModuleKey(state.selectedModuleKey)] || ACTION_RAILS.swaps;
}

function ensureSelectedAction(moduleKey = state.selectedModuleKey) {
  const rail = ACTION_RAILS[moduleKey] || ACTION_RAILS.swaps;
  const defaultAction = rail.actions[0];
  if (!rail.actions.some((action) => action.key === state.selectedActionKey)) {
    state.selectedActionKey = defaultAction?.key || "swap_buy";
  }
  return rail;
}

function currentActionDefinition() {
  const rail = ensureSelectedAction();
  return rail.actions.find((action) => action.key === state.selectedActionKey) || rail.actions[0] || null;
}

function actionDraftFor(action) {
  if (!action) {
    return {};
  }
  if (!state.tradeDrafts[action.key]) {
    state.tradeDrafts[action.key] = Object.fromEntries(
      action.fields.map((field) => [field.key, field.defaultValue ?? ""]),
    );
  }
  return state.tradeDrafts[action.key];
}

function applyModuleSelection(moduleKey, options = {}) {
  state.selectedModuleKey = availableModuleKey(moduleKey);
  ensureSelectedAction(state.selectedModuleKey);
  if (options.syncActivityFilter !== false) {
    state.activityFilterKey = state.selectedModuleKey;
  }
  if (!options.skipRender) {
    const list = [moduleGrid, moduleRadar].find((element) => element.contains(document.activeElement));
    renderWorkspace();
    list?.querySelector(".selected")?.focus({ preventScroll: true });
  }
}

function applyActivityFilter(filterKey, options = {}) {
  if (filterKey !== "all" && !workspaceModules().some((module) => module.key === filterKey)) {
    filterKey = "all";
  }
  state.activityFilterKey = filterKey;
  if (filterKey !== "all" && options.syncSelection !== false) {
    state.selectedModuleKey = filterKey;
    ensureSelectedAction(state.selectedModuleKey);
  }
  if (!options.skipRender) {
    renderWorkspace();
  }
}

async function callViewOptional(environment, contractAddress, authority, entrypoint, payload) {
  try {
    return await callView(environment, contractAddress, authority, entrypoint, payload);
  } catch (error) {
    console.warn(`view ${entrypoint} failed for ${contractAddress}`, error);
    return null;
  }
}

function buildModuleCard(definition, contract, values = {}) {
  return {
    key: definition.key,
    label: definition.label,
    contractKey: definition.contractKey,
    contractAddress: contract?.contract_address || null,
    statusTone: values.statusTone || "watch",
    statusLabel: values.statusLabel || "Watching",
    hero: values.hero || "No recent wallet activity",
    blurb: values.blurb || "No cross-product summary is available yet.",
    metrics: Array.isArray(values.metrics) && values.metrics.length
      ? values.metrics.slice(0, 3)
      : [createMetric("Contract", contract?.contract_address ? truncateMiddle(contract.contract_address, 10, 8) : "Unavailable")],
    radarValue: values.radarValue || values.statusLabel || "Watching",
    rawActivities: Array.isArray(values.rawActivities) ? values.rawActivities : [],
  };
}

function buildMissingModule(definition) {
  return buildModuleCard(definition, null, {
    statusTone: "missing",
    statusLabel: "Not deployed",
    hero: "Not available here",
    blurb: `${definition.contractKey} is not deployed in this environment yet.`,
    radarValue: "Missing",
  });
}

function buildErrorModule(definition, contract, error) {
  return buildModuleCard(definition, contract, {
    statusTone: "error",
    statusLabel: "View error",
    hero: "Summary unavailable",
    blurb: error?.message || "The contract view failed for this product surface.",
    radarValue: "Error",
  });
}

async function resolveSwapAssets(environment, contract, authority, account, fills) {
  const accountPair = account.assets && [account.assets.baseAssetId, account.assets.quoteAssetId];
  const historyPair = (fills.base_asset_id != null || fills.quote_asset_id != null)
    ? [fills.base_asset_id, fills.quote_asset_id] : null;
  for (const pair of [accountPair, historyPair]) {
    if (pair && !pair.every((asset) => typeof asset === "string" && asset.trim())) {
      throw new Error("The trading pair is incomplete.");
    }
  }
  if (accountPair && historyPair && accountPair.some((asset, index) => asset !== historyPair[index])) {
    throw new Error("The account and swap history returned different trading pairs.");
  }
  if (accountPair || historyPair) {
    const [baseAssetId, quoteAssetId] = accountPair || historyPair;
    return { baseAssetId, quoteAssetId };
  }

  // Torii omits the pair when the authority has no visible swap events.
  const pair = await callView(environment.name, contract.contract_address, authority, "router_assets");
  if (!Array.isArray(pair) || pair.length !== 2 || !pair.every((asset) => typeof asset === "string" && asset.trim())) {
    throw new Error("router_assets must return both asset identifiers.");
  }
  return { baseAssetId: pair[0], quoteAssetId: pair[1] };
}

function normalizeEnvironmentSelection(catalog) {
  state.catalog = catalog;
  state.environments = Array.isArray(catalog?.environments) ? catalog.environments.slice() : [];

  environmentSelect.innerHTML = "";
  state.environments.forEach((environment) => {
    const option = document.createElement("option");
    option.value = environment.name;
    option.textContent = environment.name;
    environmentSelect.append(option);
  });

  const preferred =
    state.local.selectedEnvironment
    && state.environments.some((environment) => environment.name === state.local.selectedEnvironment)
      ? state.local.selectedEnvironment
      : state.environments[0]?.name || "";
  applyEnvironment(preferred);
}

function applyEnvironment(environmentName, options = {}) {
  const {
    persistSelection = true,
    useDefaultAuthority = true,
  } = options;
  state.currentEnvironment =
    state.environments.find((environment) => environment.name === environmentName) || null;
  state.currentContract = resolveRouterContract(state.currentEnvironment);
  environmentSelect.value = state.currentEnvironment?.name || "";

  if (persistSelection && state.currentEnvironment?.name) {
    state.local.selectedEnvironment = state.currentEnvironment.name;
    saveStorage(STORAGE_KEYS.selectedEnvironment, state.local.selectedEnvironment);
  }

  const savedAuthority = state.currentEnvironment
    ? state.local.authorityByEnvironment[state.currentEnvironment.name] || ""
    : "";
  const defaultAuthority = savedAuthority || (useDefaultAuthority ? state.currentEnvironment?.signer?.authority || "" : "");
  authorityInput.value = defaultAuthority;
  synchronizeWorkspaceIdentity();

  renderDeploymentSummary();
  syncTradeControls();
}

function resolveRouterContract(environment) {
  if (!environment) {
    return null;
  }
  return (
    environment.preferred_contract
    || (environment.contracts || []).find(
      (contract) => contract.contract_key === environment.preferred_contract_key,
    )
    || null
  );
}

function renderDeploymentSummary() {
  const environment = state.currentEnvironment;
  const contract = state.currentContract;

  routerContractLabel.textContent = contract?.contract_key || "Router unavailable";
  routerAddress.textContent = contract?.contract_address || "-";
  routerTorii.textContent = environment?.torii_url
    ? `${environment.torii_url} (${environment.torii_url_source || "deployment"})`
    : "Unconfigured";
  routerCallAccess.textContent = describeCallAccess(environment);

  if (!state.workspace) {
    historyHeadDisplay.textContent = "-";
    historyCountDisplay.textContent = "-";
  }
}

function describeCallAccess(environment) {
  if (!environment) {
    return "No environment selected";
  }
  const signer = environment.signer || {};
  const mutationPolicy = environment.mutation_policy || {};
  if (!signer.call_enabled) {
    return "Read-only: no signer with private key";
  }
  if (!mutationPolicy.allowed) {
    return mutationPolicy.reason || "Signed mutations disabled";
  }
  return `Enabled (${signer.source || "configured"})`;
}

function rememberAuthority() {
  const environmentName = state.currentEnvironment?.name;
  if (!environmentName) {
    return;
  }
  state.local.authorityByEnvironment[environmentName] = currentAuthority();
  saveStorage(STORAGE_KEYS.authorityByEnvironment, state.local.authorityByEnvironment);
}

function clearTraderState() {
  state.tradeDraftScope = null;
  cancelTradeStatusChecks();
  state.tradeSessions.clear();
  persistPendingTrades();
  const clearedPreferences = Object.values(STORAGE_KEYS).map(clearStorage).every(Boolean);
  stopLiveInfrastructure();
  state.refreshToken += 1;
  state.local.selectedEnvironment = "";
  state.local.authorityByEnvironment = {};
  state.liveModeEnabled = true;
  state.liveConnectionState = "connecting";
  state.lastRefreshMs = null;
  state.workspace = null;
  applyEnvironment(state.currentEnvironment?.name || state.environments[0]?.name || "", {
    persistSelection: false,
    useDefaultAuthority: false,
  });
  renderWorkspace();
  syncTradeControls();
  ensureLiveFollow();
  if (state.tradeStorageIssue) {
    setBanner(statusBanner, "Could not clear saved trade reminders. They may return on reload.", "warning");
  } else if (!clearedPreferences) {
    setBanner(statusBanner, "Could not clear every saved trader preference. Check the selected account after reloading.", "warning");
  } else {
    setBanner(statusBanner, "Cleared browser-local trader state.", "success");
  }
}

function selectedTradeModule() {
  return currentSelectedModule() || workspaceModules().find((module) => module.key === "swaps") || null;
}

function currentChainHeight() {
  return state.chainHeight?.identity === workspaceIdentity()
    ? state.chainHeight.height
    : null;
}

async function refreshChainHeight() {
  const environmentName = state.currentEnvironment?.name || "";
  const read = { identity: workspaceIdentity(), height: null };
  state.chainHeight = read;
  if (!read.identity) return null;
  try {
    const result = await fetchProxyGet("/api/status/blocks", { environment: environmentName });
    const height = requireProxySuccess(result, "current height").block_height;
    if (Number.isSafeInteger(height) && height > 0 && state.chainHeight === read && read.identity === workspaceIdentity()) {
      read.height = height;
      return height;
    }
  } catch (error) {
    console.error(error);
  }
  return null;
}

// Gives the TWAMM draft a start slot past the current height, unless the trader has entered
// one. Returns whether the draft changed.
function applyTwammStartSlotDefault() {
  const height = currentChainHeight();
  const draft = state.tradeDrafts.hook_twamm;
  if (height === null || !draft) {
    return false;
  }
  const current = String(draft.start_slot ?? "");
  if (current !== "" && current !== state.autoTwammStartSlot) {
    return false;
  }
  const suggested = String(height + TWAMM_START_LEAD_SLOTS);
  draft.start_slot = suggested;
  state.autoTwammStartSlot = suggested;
  return current !== suggested;
}

async function refreshTwammStartSlot() {
  await refreshChainHeight();
  if (applyTwammStartSlotDefault()) {
    syncTradeControls();
  } else {
    renderTradeResult();
  }
}

function buildTradePreview() {
  const environment = state.currentEnvironment;
  const module = selectedTradeModule();
  const action = currentActionDefinition();
  const gasLimit = tradeGasLimitInput.value ? tradeGasLimitInput.valueAsNumber : "auto";
  const draft = actionDraftFor(action);
  return {
    environment: environment?.name || "",
    authority: currentAuthority(),
    contract_address: module?.contractAddress || "",
    entrypoint: action?.entrypoint || "",
    gas_limit: gasLimit,
    payload: action ? buildManifestPayload(action, draft) : {},
  };
}

function tradeValidationError() {
  const environment = state.currentEnvironment;
  const module = selectedTradeModule();
  const action = currentActionDefinition();
  const authority = currentAuthority();
  const preview = buildTradePreview();

  if (!environment) {
    return "No environment selected.";
  }
  if (!authority) {
    return "Enter an authority to load trader state and submit actions.";
  }
  if (environment.signer?.call_enabled && authority !== environment.signer.authority) {
    return "Authority must match the configured signer to submit actions.";
  }
  if (!state.catalogReady || !state.workspaceReady || !workspaceMatchesIdentity(workspaceIdentity())) {
    return "Refresh the workspace successfully before submitting.";
  }
  if (!module?.contractAddress) {
    return "The selected product is not deployed in this environment.";
  }
  if (!action) {
    return "No action rail is available for the selected product.";
  }
  const entrypoint = manifestEntrypoint(
    environment.name,
    module.contractAddress,
    action.entrypoint,
  );
  if (!entrypoint) {
    return `${action.entrypoint} is not present in the deployed contract manifest.`;
  }
  const manifestParameterTypes = new Map(
    (entrypoint.params || []).map((parameter) => [parameter.name, parameter.type_name]),
  );
  const manifestParameterNames = new Set(manifestParameterTypes.keys());
  const payloadNames = Object.keys(preview.payload);
  if (
    payloadNames.length !== manifestParameterNames.size
    || payloadNames.some((name) => !manifestParameterNames.has(name))
  ) {
    return `${action.entrypoint} payload does not match the deployed contract manifest.`;
  }
  if (!environment.signer?.call_enabled) {
    return "Bind a signer with a private key to submit signed trader actions from this cockpit.";
  }
  if (!environment.mutation_policy?.allowed) {
    return environment.mutation_policy?.reason || "Signed mutations are disabled for this environment.";
  }
  if (tradeGasLimitInput.validity.badInput || (
    preview.gas_limit !== "auto" && (!Number.isSafeInteger(preview.gas_limit) || preview.gas_limit <= 0)
  )) {
    return "Gas limit must be a positive integer.";
  }
  if (tradeGasLimitInput.validity.rangeOverflow) {
    return `Gas limit must not exceed ${tradeGasLimitInput.max}.`;
  }
  const chainHeight = currentChainHeight();
  if (action.key === "hook_twamm") {
    if (chainHeight === null) return "Select TWAMM again to verify the current block height.";
    const startSlot = normalizeInteger(actionDraftFor(action).start_slot);
    if (startSlot !== null && startSlot <= chainHeight) {
      return `Start Slot must be after the current height ${chainHeight}: the order starts at or after the block that includes it.`;
    }
  }
  for (const field of action.fields) {
    const value = preview.payload[field.key];
    if (field.type === "number") {
      const typeName = manifestParameterTypes.get(field.key) || "int";
      // The preview uses null for rejected inputs. Validate the original draft
      // so the form can still explain the exact reason.
      const { canonical, error } = parseManifestNumericArgument(value ?? actionDraftFor(action)[field.key], typeName);
      if (error) {
        return `${field.label} ${error}`;
      }
      if (typeName === "quantity" && field.assetScale) {
        const scale = field.assetScale === "base"
          ? state.workspace?.assets?.baseAssetScale
          : state.workspace?.assets?.quoteAssetScale;
        if (!Number.isInteger(scale)) {
          return `${field.label} precision is unavailable until both current asset definitions are loaded.`;
        }
        if (canonicalFractionalDigits(canonical) > scale) {
          const symbol = field.assetScale === "base"
            ? state.workspace.assets.baseSymbol
            : state.workspace.assets.quoteSymbol;
          return `${field.label} exceeds the current ${symbol} scale of ${scale} fractional digits.`;
        }
      }
      if (field.nonzero && canonical === "0") {
        return `${field.label} must not be zero.`;
      }
      if (typeName === "int") {
        const integer = BigInt(canonical);
        const minimum = BigInt(field.min ?? 0);
        if (!field.signed) {
          if (minimum > 0n && integer < minimum) {
            return `${field.label} must be at least ${field.min}.`;
          }
          if (minimum === 0n && integer < 0n) {
            return `${field.label} must not be negative.`;
          }
        }
      } else if (!field.signed && canonical.startsWith("-")) {
        return `${field.label} must not be negative.`;
      } else if (Number(field.min ?? 0) > 0 && canonical === "0") {
        return `${field.label} must be positive.`;
      }
    }
    if (field.type === "text" && !String(value || "").trim()) {
      return `${field.label} is required.`;
    }
    if (field.type === "text" && action.key.startsWith("launchpad_")) {
      if (new TextEncoder().encode(value).length > 255) return `${field.label} ID exceeds 255 UTF-8 bytes.`;
      if (/[\p{White_Space}\p{Cc}\p{Cs}\p{Bidi_Control}@#$]/u.test(value)) {
        return `${field.label} ID cannot contain spaces, control characters, @, # or $.`;
      }
      if (value.normalize("NFC") !== value) return `${field.label} ID must use its exact NFC spelling.`;
    }
  }
  if (action.key === "hook_twamm") {
    if (!["0", "1"].includes(preview.payload.input_is_base)) return "Input Is Base must be 0 or 1.";
    if (quantityUnits(preview.payload.slice_in) > quantityUnits(preview.payload.total_in)) return "Slice In must not exceed Total In.";
  }
  return null;
}

let renderedTradeRail = null;
let renderedTradeDraft = null;

function syncTradeControls() {
  const rail = ensureSelectedAction();
  const action = currentActionDefinition();
  const draft = actionDraftFor(action);
  const actionEntrypoint = manifestEntrypoint(
    state.currentEnvironment?.name || "",
    selectedTradeModule()?.contractAddress || "",
    action?.entrypoint || "",
  );
  const parameterTypes = new Map(
    (actionEntrypoint?.params || []).map((parameter) => [parameter.name, parameter.type_name]),
  );

  tradeKicker.textContent = selectedTradeModule()?.label || "Action Rail";
  tradeTitle.textContent = rail.title;
  tradeCopy.textContent = rail.copy;
  if (renderedTradeRail !== rail) {
    renderedTradeRail = rail;
    tradeModeBar.replaceChildren();
    rail.actions.forEach((item) => {
      const button = document.createElement("button");
      button.type = "button";
      button.className = "segment";
      button.textContent = item.label;
      button.addEventListener("click", () => {
        state.selectedActionKey = item.key;
        syncTradeControls();
        if (item.key === "hook_twamm") {
          refreshTwammStartSlot();
        }
      });
      tradeModeBar.append(button);
    });
  }
  rail.actions.forEach((item, index) => {
    const active = item.key === state.selectedActionKey;
    const button = tradeModeBar.children[index];
    button.classList.toggle("active", active);
    button.setAttribute("aria-pressed", String(active));
  });

  // A fresh draft marks an action or wallet change. Preserve the input nodes
  // on live refresh so the caret and any unfinished decimal stay intact.
  if (renderedTradeDraft !== draft) {
    renderedTradeDraft = draft;
    tradeFields.replaceChildren();
    action?.fields.forEach((field) => {
      const wrapper = document.createElement("label");
      wrapper.className = "field";

      const label = document.createElement("span");
      label.textContent = field.label;
      wrapper.append(label);

      const input = document.createElement("input");
      // Keep exact manifest digits as text, including quantities too precise
      // for a browser number control. Signed fields need a minus key.
      input.type = "text";
      input.autocomplete = "off";
      input.autocapitalize = "off";
      input.spellcheck = false;
      input.addEventListener("input", () => {
        draft[field.key] = input.value;
        renderTradePreview();
      });
      wrapper.append(input);

      if (field.help) {
        const help = document.createElement("div");
        help.className = "field-help";
        help.textContent = field.help;
        wrapper.append(help);
      }
      tradeFields.append(wrapper);
    });
  }

  action?.fields.forEach((field, index) => {
    const input = tradeFields.children[index].querySelector("input");
    if (field.type === "number" && !field.signed) {
      const decimal = ["quantity", "decimal"].includes(parameterTypes.get(field.key));
      input.inputMode = decimal ? "decimal" : "numeric";
    }
    const value = String(draft[field.key] ?? field.defaultValue ?? "");
    if (input.value !== value) input.value = value;
  });
  renderTradeResult();
  tradeSubmit.textContent = action?.submitLabel || "Submit Action";
}

function buildSwapModule(fills, metrics, symbols, contract) {
  return buildModuleCard(
    PRODUCT_DEFINITIONS[0],
    contract,
    {
      statusTone: fills.length ? "live" : "watch",
      statusLabel: fills.length ? "Trading" : "Awaiting flow",
      hero: fills.length
        ? formatSwapPnl(metrics.totalPnlBase, symbols.baseSymbol, metrics)
        : "No personal PnL yet",
      blurb: fills.length
        ? joinCompact([
            `Avg entry ${Number.isFinite(metrics.avgEntry) ? `${formatAmount(metrics.avgEntry, 4)} ${symbols.baseSymbol}` : "-"}`,
            `Open ${formatAssetAmount(metrics.openQuoteAmount, symbols.quoteSymbol)}`,
            `${formatCount(fills.length)} executed fills`,
          ])
        : "The router is deployed, but this wallet has no successful fills in the visible journal window yet.",
      metrics: [
        createMetric(
          "Avg Entry",
          Number.isFinite(metrics.avgEntry) ? `${formatAmount(metrics.avgEntry, 4)} ${symbols.baseSymbol}` : "-",
        ),
        createMetric(
          "Realized",
          formatSwapPnl(metrics.realizedPnlBase, symbols.baseSymbol, metrics),
        ),
        createMetric(
          "Open Quote",
          formatAssetAmount(metrics.openQuoteAmount, symbols.quoteSymbol),
        ),
      ],
      radarValue: fills.length
        ? `${formatCount(fills.length)} fills`
        : "No fills",
    },
  );
}

async function loadN3xModule(environment, authority) {
  const definition = PRODUCT_DEFINITIONS.find((item) => item.key === "n3x");
  const contract = resolveEnvironmentContract(environment, definition.contractKey);
  if (!contract) {
    return buildMissingModule(definition);
  }

  try {
    const [configRaw, stateRaw, activityRaw] = await Promise.all([
      callView(environment.name, contract.contract_address, authority, "hub_config"),
      callView(environment.name, contract.contract_address, authority, "mirror_state"),
      listContractActivity(environment.name, contract.contract_address, authority, {
        limit: DEFAULT_MODULE_ACTIVITY_LIMIT,
      }),
    ]);
    const config = normalizeTupleValue(configRaw) || [];
    const tuple = normalizeTupleValue(stateRaw) || [];
    const totalN3x = viewQuantity(tuple[4]);
    const basketUsdt = viewQuantity(tuple[1]);
    const basketUsdc = viewQuantity(tuple[2]);
    const basketKusd = viewQuantity(tuple[3]);
    const mintFeeBps = normalizeInteger(config[5]) ?? normalizeInteger(tuple[5]) ?? 0;
    const redeemFeeBps = normalizeInteger(config[6]) ?? normalizeInteger(tuple[6]) ?? 0;
    const n3xSymbol = assetTicker(config[3] || "n3x#soraswap.universal");
    const activities = normalizeActivityItems(activityRaw);
    return buildModuleCard(definition, contract, {
      statusTone: "live",
      statusLabel: "Basket live",
      hero: `${totalN3x.text} ${n3xSymbol}`,
      blurb: joinCompact([
        `Basket ${basketUsdt.text} USDT / ${basketUsdc.text} USDC / ${basketKusd.text} KUSD`,
        `Mint ${formatBasisPoints(mintFeeBps)}`,
        `Redeem ${formatBasisPoints(redeemFeeBps)}`,
      ]),
      metrics: [
        createMetric("Supply", `${totalN3x.text} ${n3xSymbol}`),
        createMetric("Mint Fee", formatBasisPoints(mintFeeBps)),
        createMetric("Redeem Fee", formatBasisPoints(redeemFeeBps)),
      ],
      radarValue: `${totalN3x.text} ${n3xSymbol}`,
      rawActivities: activities,
    });
  } catch (error) {
    return buildErrorModule(definition, contract, error);
  }
}

async function loadPerpsModule(environment, authority) {
  const definition = PRODUCT_DEFINITIONS.find((item) => item.key === "perps");
  const contract = resolveEnvironmentContract(environment, definition.contractKey);
  if (!contract) {
    return buildMissingModule(definition);
  }

  try {
    const [configRaw, collateralPoolRaw, automationRaw, activityRaw] = await Promise.all([
      callView(environment.name, contract.contract_address, authority, "engine_config"),
      callView(environment.name, contract.contract_address, authority, "collateral_pool_state"),
      callView(environment.name, contract.contract_address, authority, "automation_state"),
      listContractActivity(environment.name, contract.contract_address, authority, {
        limit: DEFAULT_MODULE_ACTIVITY_LIMIT,
      }),
    ]);
    const config = normalizeTupleValue(configRaw) || [];
    const collateralPool = normalizeTupleValue(collateralPoolRaw) || [];
    const automation = normalizeTupleValue(automationRaw) || [];
    const activities = normalizeActivityItems(activityRaw);
    const nextMarketId = normalizeInteger(config[4]) ?? 0;
    const nextPositionId = normalizeInteger(config[5]) ?? 0;
    const marketId =
      findPayloadInteger(activities[0]?.contractPayload, ["market_id", "marketId"])
      ?? (nextMarketId > 1 ? nextMarketId - 1 : null);
    const positionId =
      findPayloadInteger(activities[0]?.contractPayload, ["position_id", "positionId"])
      ?? (nextPositionId > 1 ? nextPositionId - 1 : null);

    let market = null;
    let oracle = null;
    let risk = null;
    let position = null;
    if (marketId !== null) {
      market = normalizeTupleValue(
        await callViewOptional(environment.name, contract.contract_address, authority, "market_state", {
          market_id: marketId,
        }),
      );
      if ((normalizeInteger(market?.[0]) ?? 0) === 1) {
        [oracle, risk] = await Promise.all([
          callViewOptional(environment.name, contract.contract_address, authority, "market_oracle_state", {
            market_id: marketId,
          }),
          callViewOptional(environment.name, contract.contract_address, authority, "risk_state", {
            market_id: marketId,
          }),
        ]);
        oracle = normalizeTupleValue(oracle);
        risk = normalizeTupleValue(risk);
      }
    }
    if (positionId !== null) {
      position = normalizeTupleValue(
        await callViewOptional(environment.name, contract.contract_address, authority, "position_state", {
          position_id: positionId,
        }),
      );
    }

    const openInterest = normalizeInteger(market?.[2]) ?? 0;
    const openInterestCap = normalizeInteger(market?.[3]) ?? 0;
    const guardFlags = normalizeInteger(market?.[11]) ?? 0;
    const markPrice = normalizeInteger(oracle?.[0]) ?? normalizeInteger(position?.[8]) ?? 0;
    const indexPrice = normalizeInteger(oracle?.[1]) ?? normalizeInteger(position?.[9]) ?? 0;
    const oracleConfidenceBps = normalizeInteger(oracle?.[2]) ?? 0;
    const oracleSlot = normalizeInteger(oracle?.[3]) ?? 0;
    const utilisationBps = normalizeInteger(risk?.[3]) ?? 0;
    const backlog = normalizeInteger(automation[5]) ?? 0;
    const safeMode = normalizeInteger(automation[6]) ?? 0;
    const withdrawalOnly = normalizeInteger(config[3]) ?? 0;
    const collateralSymbol = assetTicker(config[0] || "usdt");
    const poolBalance = normalizeInteger(collateralPool[1]) ?? 0;
    const reservedMargin = normalizeInteger(collateralPool[2]) ?? 0;
    const collateralSurplus = normalizeInteger(collateralPool[3]) ?? 0;
    const positionRegistered = (normalizeInteger(position?.[0]) ?? 0) === 1;
    const positionSize = normalizeInteger(position?.[3]) ?? 0;
    const positionMargin = normalizeInteger(position?.[4]) ?? 0;
    const positionRealized = normalizeInteger(position?.[6]) ?? 0;

    return buildModuleCard(definition, contract, {
      statusTone: safeMode > 0 || withdrawalOnly > 0 || guardFlags > 0 ? "guarded" : "live",
      statusLabel: safeMode > 0 || withdrawalOnly > 0 ? "Guarded" : "Market live",
      hero: openInterestCap > 0
        ? `${formatAmount(openInterest)} / ${formatAmount(openInterestCap)} OI`
        : "Perps live",
      blurb: joinCompact([
        `Mark ${formatAmount(markPrice, 2)} / index ${formatAmount(indexPrice, 2)}`,
        `Oracle confidence ${formatBasisPoints(oracleConfidenceBps)} at slot ${formatCount(oracleSlot)}`,
        `Pool ${formatAmount(poolBalance)} ${collateralSymbol} / ${formatAmount(reservedMargin)} reserved / ${formatAmount(collateralSurplus)} surplus`,
        `Utilisation ${formatRatioBasisPoints(utilisationBps)}`,
        `Backlog ${formatCount(backlog)}`,
      ]),
      metrics: [
        createMetric("Open Interest", openInterestCap > 0 ? `${formatAmount(openInterest)} / ${formatAmount(openInterestCap)}` : "-"),
        createMetric("Collateral Pool", `${formatAmount(poolBalance)} ${collateralSymbol}`),
        createMetric(
          "Tracked Position",
          positionRegistered
            ? joinCompact([
                `${formatAmount(positionSize)} size`,
                `${formatAmount(positionMargin)} margin`,
                `${formatSignedAssetAmount(positionRealized, collateralSymbol)}`,
              ])
            : "No recent position",
        ),
      ],
      radarValue: formatRatioBasisPoints(utilisationBps),
      rawActivities: activities,
    });
  } catch (error) {
    return buildErrorModule(definition, contract, error);
  }
}

async function loadFarmsModule(environment, authority) {
  const definition = PRODUCT_DEFINITIONS.find((item) => item.key === "farms");
  const contract = resolveEnvironmentContract(environment, definition.contractKey);
  if (!contract) {
    return buildMissingModule(definition);
  }

  try {
    const [configRaw, stateRaw, activityRaw] = await Promise.all([
      callView(environment.name, contract.contract_address, authority, "farm_config"),
      callView(environment.name, contract.contract_address, authority, "farm_state"),
      listContractActivity(environment.name, contract.contract_address, authority, {
        limit: DEFAULT_MODULE_ACTIVITY_LIMIT,
      }),
    ]);
    const config = normalizeTupleValue(configRaw) || [];
    const stateTuple = normalizeTupleValue(stateRaw) || [];
    const activities = normalizeActivityItems(activityRaw);
    const positionName = findPayloadString(activities[0]?.contractPayload, ["position", "position_name"]);
    const positionState = positionName
      ? normalizeTupleValue(
        await callViewOptional(environment.name, contract.contract_address, authority, "mirror_position", {
          position: positionName,
        }),
      )
      : null;
    const staked = viewQuantity(positionState?.[1]);
    const accrued = viewQuantity(positionState?.[2]);
    const claimed = viewQuantity(positionState?.[3]);
    const rewardRate = viewQuantity(config[3] ?? positionState?.[7]);
    const stakeSymbol = assetTicker(config[0] || "stake");
    const rewardSymbol = assetTicker(config[1] || "reward");
    return buildModuleCard(definition, contract, {
      statusTone: rewardRate.positive ? "live" : "watch",
      statusLabel: rewardRate.positive ? "Yielding" : "Idle",
      hero: staked.positive ? `${staked.text} ${stakeSymbol}` : `Reward rate ${rewardRate.text}`,
      blurb: joinCompact([
        positionName ? `Position ${positionName}` : "No tracked farm position",
        `Accrued ${accrued.text} ${rewardSymbol}`,
        `Slot ${formatCount(normalizeInteger(stateTuple[0]) ?? 0)}`,
      ]),
      metrics: [
        createMetric("Staked", `${staked.text} ${stakeSymbol}`),
        createMetric("Accrued", `${accrued.text} ${rewardSymbol}`),
        createMetric("Claimed", `${claimed.text} ${rewardSymbol}`),
      ],
      radarValue: staked.positive ? `${staked.text} staked` : "No stake",
      rawActivities: activities,
    });
  } catch (error) {
    return buildErrorModule(definition, contract, error);
  }
}

function launchpadViewReader(environment, address, authority, signal = AbortSignal.timeout(15_000)) {
  return async (entrypoint, size, payload) => {
    const tuple = normalizeTupleValue(await callView(environment, address, authority, entrypoint, payload, signal));
    if (tuple?.length !== size || tuple.some((value) => value == null)) {
      throw new Error(`Incomplete Launchpad ${entrypoint} response.`);
    }
    return tuple;
  };
}

function launchpadFlag(value) {
  if (![0, 1, "0", "1"].includes(value)) throw new Error("Invalid Launchpad status.");
  return String(value) === "1";
}

async function readLaunchpadAllocation(view, allocation) {
  const [exists, paid, purchased, collected, refunded] = await view("mirror_allocation", 5, { allocation });
  if (!launchpadFlag(exists)) return null;
  const [payment, amount, claimed] = [paid, purchased, collected].map((value) =>
    typeof value === "string" || Number.isSafeInteger(value)
      ? canonicalManifestNumericArgument(value, "quantity")
      : null);
  if (!payment || !amount || !claimed || payment === "0" || amount === "0"
      || quantityUnits(claimed) > quantityUnits(amount)) {
    throw new Error("Invalid Launchpad allocation amounts.");
  }
  return { payment, amount, claimed, refunded: launchpadFlag(refunded) };
}

// An allocation name alone says nothing about its buyer, sale or assets.
// Use the signer's exact factory records, independent of activity history.
function launchpadPayoutRecord(result, { environment, contract_address, authority, payload }) {
  const record = result.state;
  if (result.environment !== environment || result.contract_address !== contract_address
      || result.allocation !== payload.allocation || record?.AllocationBuyer !== authority) {
    throw new Error("Could not verify this allocation for the signing account.");
  }
  const { AllocationSale: sale, SaleAsset: asset, PaymentAsset: paymentAsset,
    AllocationPaymentAmount: payment, AllocationSaleAmount: total, AllocationClaimed: claimed,
    ClaimInventory: inventory, ClaimStartSlot: start, ClaimEndSlot: end, SeedDeadlineSlot: deadline } = record;
  const flags = [record.AllocationRefunded, record.Closed, record.Successful, record.Seeded];
  if (![sale, asset, paymentAsset].every((name) => typeof name === "string" && name && name.trim() === name)
      || !flags.every((value) => value === "0" || value === "1")) {
    throw new Error("Invalid Launchpad allocation or sale details.");
  }
  const [refunded, closed, successful, seeded] = flags.map(launchpadFlag);
  if (![payment, total, claimed, inventory].every((value) =>
    typeof value === "string" && canonicalManifestNumericArgument(value, "quantity") === value)
      || payment === "0" || total === "0" || quantityUnits(claimed) > quantityUnits(total)) {
    throw new Error("Invalid Launchpad allocation amounts.");
  }
  const validBlock = (value) => typeof value === "string"
    && canonicalManifestNumericArgument(value, "int") === value && BigInt(value) > 0n;
  if (!validBlock(start) || !validBlock(end) || BigInt(end) <= BigInt(start)
      || (successful ? !validBlock(deadline) || !closed : deadline !== undefined || seeded)) {
    throw new Error("Invalid Launchpad sale schedule.");
  }
  return { sale, asset, paymentAsset, payment, total, claimed, inventory, refunded, closed, successful, seeded,
    start: BigInt(start), end: BigInt(end), deadline: successful ? BigInt(deadline) : null,
    identity: [authority, sale, asset, paymentAsset, payment, total, claimed, ...flags, start, end, deadline] };
}

async function launchpadBlock(environment, signal) {
  const blocks = await fetchProxyGet("/api/status/blocks", { environment }, signal);
  const height = requireProxySuccess(blocks, "Launchpad block height").block_height;
  if (!Number.isSafeInteger(height) || height <= 0) throw new Error("Launchpad block height is unavailable.");
  return BigInt(height);
}

async function launchpadAllocationTerms(request) {
  const { environment, contract_address, authority, payload: { allocation }, entrypoint } = request;
  // The proxy performs two sequential reads with ten-second limits. Give
  // later block and precision lookups their own bounded read windows.
  const result = requireProxySuccess(await fetchProxyPost("/api/launchpad/allocation",
    { environment, contract_address, authority, allocation }, AbortSignal.timeout(25_000)), "Launchpad allocation");
  const position = launchpadPayoutRecord(result, request);
  const { sale, asset, paymentAsset, payment, total, claimed, start, end, deadline, identity } = position;
  if (position.refunded) throw new Error(`Allocation ${allocation} was already refunded.`);
  if (!position.closed) throw new Error(`Sale ${sale} is open. Close Due is available from block ${start}.`);
  const rows = [["Sale", sale], ["Allocation", allocation]];
  if (entrypoint === "refund_allocation") {
    if (claimed !== "0") throw new Error("An allocation cannot be refunded after a claim.");
    if (position.seeded) throw new Error("This sale was seeded. Use Claim to collect vested tokens.");
    const height = position.successful ? await launchpadBlock(environment, AbortSignal.timeout(15_000)) : null;
    if (position.successful && height <= deadline) {
      throw new Error(`If this sale stays unseeded, refunds start at block ${deadline + 1n}.`);
    }
    rows.push(["Refund", `${payment} ${paymentAsset}`],
      ["Reason", position.successful ? `Seeding deadline passed at block ${deadline}` : "Sale closed below its soft cap"]);
    return { rows, identity, height, amount: quantityUnits(payment) };
  }

  if (claimed === total) throw new Error(`Allocation ${allocation} is fully claimed.`);
  if (!position.seeded) throw new Error(position.successful
    ? `This sale is unseeded. Use Refund from block ${deadline + 1n} if it remains unseeded.`
    : "The sale closed below its soft cap. Use Refund to recover your payment.");
  const height = await launchpadBlock(environment, AbortSignal.timeout(15_000));
  let vested = quantityUnits(total);
  const collected = quantityUnits(claimed);
  let definition;
  if (height < end) {
    const network = state.environments.find((item) => item.name === environment);
    if (!network) throw new Error("The selected network changed. Review it again.");
    definition = await fetchAssetDefinition(network, asset, { launchpadRole: "Sale", signal: AbortSignal.timeout(15_000) });
    // Mirror vested_amount's floor at the sale token's precision.
    const unit = 10n ** BigInt(MANIFEST_MAX_SCALE - definition.scale);
    if (vested % unit || collected % unit) throw new Error("Allocation amounts exceed the sale asset precision.");
    const tokens = vested / unit;
    const duration = end - start;
    vested = height <= start ? 0n : tokens * (height - start) / duration * unit;
    if (vested <= collected) {
      const next = start + ((collected / unit + 1n) * duration + tokens - 1n) / tokens;
      throw new Error(`Nothing is claimable yet. Next unlock at block ${next}.`);
    }
  }
  const amount = vested - collected;
  if (quantityUnits(position.inventory) < amount) throw new Error("The sale has insufficient claim inventory.");
  rows.push(["Estimated claim", `${quantityFromUnits(amount)} ${asset}`],
    ["Claimed / allocated", `${claimed} / ${total} ${asset}`],
    ["Original payment", `${payment} ${paymentAsset}`],
    ["Estimate at block", height < end ? `${height}. You receive all tokens vested through execution, less prior claims.`
      : `${height}. Fully vested.`]);
  return { rows, identity, height, amount, definition };
}

function payoutChanged(previous, fresh) {
  // More tokens can vest while the dialog is open. Recheck inventory but
  // allow time to advance, including crossing the final vesting block.
  return JSON.stringify(previous.identity) !== JSON.stringify(fresh.identity)
    || fresh.height < previous.height || fresh.amount < previous.amount
    || (fresh.definition !== undefined && (fresh.definition.id !== previous.definition?.id
      || fresh.definition.scale !== previous.definition?.scale));
}

// The most recent wallet event can refer to a different sale from the draft.
// Always use the explicit sale and allocation names for these reads.
async function readLaunchpadState(environment, address, authority, { sale, allocation }) {
  const signal = AbortSignal.timeout(15_000);
  const view = launchpadViewReader(environment, address, authority, signal);
  const [factory, saleState, config, allocationState, blocks] = await Promise.all([
    view("factory_config", 5),
    sale && view("mirror_sale", 13, { sale }),
    sale && view("sale_config", 8, { sale }),
    allocation && readLaunchpadAllocation(view, allocation),
    sale && fetchProxyGet("/api/status/blocks", { environment }, signal),
  ]);
  if (!factory[2] || !factory[3]) throw new Error("Launchpad factory setup is incomplete.");
  const withdrawalOnly = launchpadFlag(factory[4]);
  if (!sale) return { withdrawalOnly, allocationState };
  if (!launchpadFlag(saleState[0])) throw new Error(`Sale ${sale} does not exist.`);
  const height = requireProxySuccess(blocks, "Launchpad block height").block_height;
  if (!Number.isSafeInteger(height) || height <= 0) throw new Error("Launchpad block height is unavailable.");
  const [asset, paymentAsset, , price, soft, hard, start, end] = config;
  const unitPrice = canonicalManifestNumericArgument(price, "quantity");
  const softCap = canonicalManifestNumericArgument(soft, "quantity");
  const hardCap = canonicalManifestNumericArgument(hard, "quantity");
  const raised = canonicalManifestNumericArgument(saleState[1], "quantity");
  const claimStart = canonicalIntegerArgument(start);
  const claimEnd = canonicalIntegerArgument(end);
  if (![asset, paymentAsset].every((id) => typeof id === "string" && id && id.trim() === id)
      || ![price, soft, hard, saleState[1]].every((value) => typeof value === "string" || Number.isSafeInteger(value))
      || [unitPrice, softCap, hardCap, claimStart, claimEnd].some((value) => !value || value === "0")
      || !raised || BigInt(claimStart) < 0n || BigInt(claimEnd) <= BigInt(claimStart)
      || quantityUnits(softCap) > quantityUnits(hardCap)) {
    throw new Error("Invalid Launchpad sale terms.");
  }
  return {
    withdrawalOnly, allocationState, asset, paymentAsset, unitPrice, softCap, hardCap, raised, claimStart, claimEnd,
    sold: viewQuantity(saleState[2]).text,
    remaining: quantityUnits(hardCap) - quantityUnits(raised),
    closed: launchpadFlag(saleState[3]), successful: launchpadFlag(saleState[4]), seeded: launchpadFlag(saleState[5]),
    // Torii reports the last committed block. A new contribution has to
    // land strictly before claim start, even with next-block inclusion.
    canLand: BigInt(height) + 1n < BigInt(claimStart),
    due: BigInt(height) >= BigInt(claimStart),
  };
}

async function launchpadSaleTerms(request) {
  const { environment, contract_address, authority, payload, entrypoint } = request;
  const sale = await readLaunchpadState(environment, contract_address, authority, payload);
  if (sale.closed) throw new Error("This sale is already closed.");
  if (entrypoint === "close_due_sale") {
    if (!sale.due) throw new Error(`Close Due starts at block ${sale.claimStart}.`);
    return [
      ["Claim start block", sale.claimStart],
      ["Raised", `${sale.raised} ${sale.paymentAsset}`],
      ["Soft cap", `${sale.softCap} ${sale.paymentAsset}`],
    ];
  }
  if (sale.withdrawalOnly) throw new Error("Launchpad is in withdrawal only mode.");
  if (!sale.canLand) throw new Error(`The contribution window has ended. Close Due starts at block ${sale.claimStart}.`);
  if (sale.allocationState) throw new Error("This allocation already exists. Enter a new allocation name.");
  const paid = quantityUnits(payload.payment_amount);
  if (paid > sale.remaining) throw new Error("This payment would exceed the hard cap.");
  const network = state.environments.find((item) => item.name === environment);
  if (!network) throw new Error("The selected network changed. Review it again.");
  const signal = AbortSignal.timeout(15_000);
  const [payment, token] = await Promise.all([
    fetchAssetDefinition(network, sale.paymentAsset, { launchpadRole: "Payment", signal }),
    fetchAssetDefinition(network, sale.asset, { launchpadRole: "Sale", signal }),
  ]);
  if (canonicalFractionalDigits(payload.payment_amount) > payment.scale) {
    throw new Error(`Payment Amount exceeds the ${sale.paymentAsset} scale of ${payment.scale} fractional digits.`);
  }
  // contribute_recorded divides by the unit price and floors once, at
  // the sale token's scale. Both operands use the same exact ABI units.
  const numerator = paid * 10n ** BigInt(token.scale);
  const price = quantityUnits(sale.unitPrice);
  const atoms = numerator / price;
  if (atoms === 0n) throw new Error("This payment rounds down to zero sale tokens. Increase the payment.");
  const allocation = quantityFromUnits(atoms * 10n ** BigInt(MANIFEST_MAX_SCALE - token.scale));
  if (!fitsManifestMantissa(allocation)) throw new Error("The allocation exceeds the contract quantity range.");
  return {
    // An alias can be rebound or precision can change without changing the displayed amounts.
    identity: [payment.id, payment.scale, token.id, token.scale],
    rows: [
      ["Pay", `${payload.payment_amount} ${sale.paymentAsset}`],
      ["Expected allocation", `${allocation} ${sale.asset}${numerator % price ? " (rounded down)" : ""}`],
      ["Unit price", `${sale.unitPrice} ${sale.paymentAsset} per ${sale.asset}`],
      ["Soft / hard cap", `${sale.softCap} / ${sale.hardCap}`],
      ["Claim blocks", `${sale.claimStart} – ${sale.claimEnd}`],
      ["Claim conditions", "The sale must be seeded before you can claim vested tokens."],
    ],
  };
}

function launchpadStatus(sale, snapshot) {
  if (snapshot.withdrawalOnly) return ["Withdrawal only", "guarded"];
  if (!sale) return ["No recent sale", "watch"];
  if (snapshot.seeded) return ["Seeded", "live"];
  if (snapshot.closed) return [snapshot.successful ? "Unseeded" : "Closed", "guarded"];
  if (snapshot.due) return ["Due to close", "guarded"];
  if (!snapshot.canLand) return ["Closing", "watch"];
  if (snapshot.remaining <= 0n) return ["Cap reached", "watch"];
  return ["Sale open", "live"];
}

async function loadLaunchpadModule(environment, authority) {
  const definition = PRODUCT_DEFINITIONS.find((item) => item.key === "launchpad");
  const contract = resolveEnvironmentContract(environment, definition.contractKey);
  if (!contract) {
    return buildMissingModule(definition);
  }

  try {
    const address = contract.contract_address;
    const activities = normalizeActivityItems(await listContractActivity(environment.name, address, authority, {
      limit: DEFAULT_MODULE_ACTIVITY_LIMIT,
    }));
    const sale = findPayloadString(activities[0]?.contractPayload, ["sale"]);
    const allocation = findPayloadString(activities[0]?.contractPayload, ["allocation"]);
    const snapshot = await readLaunchpadState(environment.name, address, authority, { sale, allocation });
    const { allocationState } = snapshot;
    const [statusLabel, statusTone] = launchpadStatus(sale, snapshot);
    const raised = sale && viewQuantity(snapshot.raised).text;
    const progress = sale && `${raised} / ${viewQuantity(snapshot.hardCap).text}`;
    return buildModuleCard(definition, contract, {
      statusTone,
      statusLabel,
      hero: sale || allocation || "Launchpad",
      blurb: joinCompact([
        sale ? `Raised ${progress}` : "No sale in the latest wallet activity.",
        sale ? `Sold ${snapshot.sold}` : null,
        allocationState ? allocationState.refunded ? "Refunded" : `Claimed ${viewQuantity(allocationState.claimed).text}` : null,
      ]),
      metrics: [
        ...(sale ? [
          createMetric("Raised", progress),
          createMetric("Soft Cap", viewQuantity(snapshot.softCap).text),
        ] : []),
        createMetric("Allocation", allocationState ? viewQuantity(allocationState.amount).text : "No allocation"),
      ],
      radarValue: sale ? `${raised} raised` : statusLabel,
      rawActivities: activities,
    });
  } catch (error) {
    return buildErrorModule(definition, contract, error);
  }
}

async function loadOptionsFactoryModule(environment, authority) {
  const definition = PRODUCT_DEFINITIONS.find((item) => item.key === "options");
  const contract = resolveEnvironmentContract(environment, definition.contractKey);
  if (!contract) {
    return buildMissingModule(definition);
  }

  try {
    const [configRaw, automationRaw, activityRaw] = await Promise.all([
      callView(environment.name, contract.contract_address, authority, "factory_config"),
      callView(environment.name, contract.contract_address, authority, "automation_state"),
      listContractActivity(environment.name, contract.contract_address, authority, {
        limit: DEFAULT_MODULE_ACTIVITY_LIMIT,
      }),
    ]);
    const config = normalizeTupleValue(configRaw) || [];
    const automation = normalizeTupleValue(automationRaw) || [];
    const activities = normalizeActivityItems(activityRaw);
    const nextPositionId = normalizeInteger(config[4]) ?? 0;
    const positionId =
      findPayloadInteger(activities[0]?.contractPayload, ["position_id", "positionId"])
      ?? (nextPositionId > 1 ? nextPositionId - 1 : null);
    const seriesId =
      findPayloadInteger(activities[0]?.contractPayload, ["series_id", "seriesId"])
      ?? null;
    const seriesState = seriesId !== null
      ? normalizeTupleValue(
        await callViewOptional(environment.name, contract.contract_address, authority, "series_state", {
          series_id: seriesId,
        }),
      )
      : null;
    const positionState = positionId !== null
      ? normalizeTupleValue(
        await callViewOptional(environment.name, contract.contract_address, authority, "position_state", {
          position_id: positionId,
        }),
      )
      : null;
    const withdrawalOnly = normalizeInteger(config[3]) ?? 0;
    const safeMode = normalizeInteger(automation[5]) ?? normalizeInteger(config[8]) ?? 0;
    const utilisationBps = normalizeInteger(seriesState?.[6]) ?? 0;
    const premiumPaid = viewQuantity(positionState?.[4]);
    const collateralLocked = viewQuantity(positionState?.[5]);
    const positionRegistered = (normalizeInteger(positionState?.[0]) ?? 0) === 1;
    return buildModuleCard(definition, contract, {
      statusTone: withdrawalOnly > 0 || safeMode > 0 ? "guarded" : "live",
      statusLabel: withdrawalOnly > 0 || safeMode > 0 ? "Guarded" : "Buying live",
      hero: positionRegistered ? `Position #${positionId}` : "Factory ready",
      blurb: joinCompact([
        seriesId !== null ? `Series #${seriesId}` : "No tracked series",
        `Utilisation ${formatRatioBasisPoints(utilisationBps)}`,
        `Premium ${premiumPaid.text}`,
      ]),
      metrics: [
        createMetric("Utilisation", formatRatioBasisPoints(utilisationBps)),
        createMetric("Premium Paid", premiumPaid.text),
        createMetric("Collateral", collateralLocked.text),
      ],
      radarValue: positionRegistered ? `#${positionId}` : "No position",
      rawActivities: activities,
    });
  } catch (error) {
    return buildErrorModule(definition, contract, error);
  }
}

async function loadCoverModule(environment, authority) {
  const definition = PRODUCT_DEFINITIONS.find((item) => item.key === "cover");
  const contract = resolveEnvironmentContract(environment, definition.contractKey);
  if (!contract) {
    return buildMissingModule(definition);
  }

  try {
    const [configRaw, automationRaw, activityRaw] = await Promise.all([
      callView(environment.name, contract.contract_address, authority, "manager_config"),
      callView(environment.name, contract.contract_address, authority, "automation_state"),
      listContractActivity(environment.name, contract.contract_address, authority, {
        limit: DEFAULT_MODULE_ACTIVITY_LIMIT,
      }),
    ]);
    const config = normalizeTupleValue(configRaw) || [];
    const automation = normalizeTupleValue(automationRaw) || [];
    const activities = normalizeActivityItems(activityRaw);
    const policyId = findPayloadInteger(activities[0]?.contractPayload, ["policy_id", "policyId"]);
    const policyState = policyId !== null
      ? normalizeTupleValue(
        await callViewOptional(environment.name, contract.contract_address, authority, "policy_state", {
          policy_id: policyId,
        }),
      )
      : null;
    const withdrawalOnly = normalizeInteger(config[3]) ?? 0;
    const safeMode = normalizeInteger(automation[5]) ?? 0;
    const payout = viewQuantity(policyState?.[3]);
    const coveredNotional = viewQuantity(policyState?.[6]);
    const observationCount = normalizeInteger(policyState?.[10]) ?? 0;
    return buildModuleCard(definition, contract, {
      statusTone: withdrawalOnly > 0 || safeMode > 0 ? "guarded" : "live",
      statusLabel: withdrawalOnly > 0 || safeMode > 0 ? "Guarded" : "Monitoring",
      hero: policyId !== null ? `Policy #${policyId}` : "Cover ready",
      blurb: joinCompact([
        `Payout ${payout.text}`,
        `Notional ${coveredNotional.text}`,
        policyState ? `Status ${normalizeInteger(policyState[8]) ?? 0}` : null,
      ]),
      metrics: [
        createMetric("Payout", payout.text),
        createMetric("Covered", coveredNotional.text),
        createMetric("Observations", formatCount(observationCount)),
      ],
      radarValue: policyId !== null ? `#${policyId}` : "Ready",
      rawActivities: activities,
    });
  } catch (error) {
    return buildErrorModule(definition, contract, error);
  }
}

async function loadGenericProductModule(environment, authority, moduleKey) {
  const definition = PRODUCT_DEFINITIONS.find((item) => item.key === moduleKey);
  const contract = resolveEnvironmentContract(environment, definition.contractKey);
  if (!contract) {
    return buildMissingModule(definition);
  }

  try {
    const activities = normalizeActivityItems(
      await listContractActivity(environment.name, contract.contract_address, authority, {
        limit: DEFAULT_MODULE_ACTIVITY_LIMIT,
      }),
    );
    const latest = activities[0];
    const description = latest ? describeContractActivity(definition, latest) : null;
    return buildModuleCard(definition, contract, {
      statusTone: latest ? "live" : "watch",
      statusLabel: latest ? "Live" : "Watching",
      hero: description?.exposure || "No recent wallet activity",
      blurb: description ? `${description.action} - ${description.context}` : "Deployed and ready for signed trader actions.",
      metrics: [
        createMetric("Contract", truncateMiddle(contract.contract_address, 10, 8)),
        createMetric("Latest", description?.action || "None yet"),
        createMetric("Events", formatCount(activities.length)),
      ],
      radarValue: description?.action || "Watching",
      rawActivities: activities,
    });
  } catch (error) {
    return buildErrorModule(definition, contract, error);
  }
}

async function loadProductModules(environment, authority, fills, metrics, symbols) {
  const routerContract = resolveEnvironmentContract(environment, moduleContractKey("swaps"));
  const modules = [
    buildSwapModule(fills, metrics, symbols, routerContract),
    ...(await Promise.all([
      loadGenericProductModule(environment, authority, "batchAuction"),
      loadN3xModule(environment, authority),
      loadPerpsModule(environment, authority),
      loadFarmsModule(environment, authority),
      loadLaunchpadModule(environment, authority),
      loadOptionsFactoryModule(environment, authority),
      loadCoverModule(environment, authority),
      loadGenericProductModule(environment, authority, "intents"),
      loadGenericProductModule(environment, authority, "vaults"),
      loadGenericProductModule(environment, authority, "escrow"),
      loadGenericProductModule(environment, authority, "operators"),
      loadGenericProductModule(environment, authority, "margin"),
      loadGenericProductModule(environment, authority, "rwa"),
      loadGenericProductModule(environment, authority, "dlmmHooks"),
    ])),
  ];

  return modules.sort((left, right) => {
    const statusOrder = moduleStatusRank(left.statusTone) - moduleStatusRank(right.statusTone);
    if (statusOrder !== 0) {
      return statusOrder;
    }
    return left.label.localeCompare(right.label);
  });
}

function describeContractActivity(module, activity) {
  const payload = activity.contractPayload || {};
  const entrypoint = activity.contractEntrypoint || "";

  switch (module.key) {
    case "batchAuction": {
      const orderId = findPayloadString(payload, ["order_id", "orderId"]);
      const amount = findPayloadAmount(payload, ["amount"]);
      const limitTick = findPayloadInteger(payload, ["limit_tick", "limitTick"]);
      const side = findPayloadInteger(payload, ["side"]);
      return {
        action: humanizeEntrypoint(entrypoint),
        exposure: joinCompact([
          amount !== null ? `${amount} ${side === 2 ? "base" : "quote"}` : null,
          limitTick !== null ? `tick ${formatAmount(limitTick)}` : null,
        ]) || "Auction order",
        context: orderId ? `Order ${orderId}` : "Epoch auction",
      };
    }
    case "n3x": {
      if (entrypoint === "deposit_and_mint") {
        // Sum the three legs at ABI scale before formatting any of them.
        let total = 0n;
        const legs = [];
        for (const symbol of ["USDT", "USDC", "KUSD"]) {
          const amount = canonicalManifestNumericArgument(payload[`${symbol.toLowerCase()}_in`], "quantity");
          if (!amount || amount === "0") continue;
          const [whole, fraction = ""] = amount.split(".");
          total += BigInt(whole + fraction.padEnd(MANIFEST_MAX_SCALE, "0"));
          legs.push(`${quantityFormatter.format(amount)} ${symbol}`);
        }
        if (!legs.length) break;
        const digits = total.toString().padStart(MANIFEST_MAX_SCALE + 1, "0");
        const basket = `${digits.slice(0, -MANIFEST_MAX_SCALE)}.${digits.slice(-MANIFEST_MAX_SCALE)}`;
        return {
          action: "Minted n3x",
          exposure: `${quantityFormatter.format(basket)} basket in`,
          context: joinCompact(legs),
        };
      }
      if (entrypoint === "burn_and_redeem") {
        const n3xAmount = findPayloadAmount(payload, ["n3x_amount"]);
        if (n3xAmount === null) break;
        return {
          action: "Redeemed n3x",
          exposure: `${n3xAmount} N3X`,
          context: "Redeem basket",
        };
      }
      break;
    }
    case "perps": {
      const marketId = findPayloadInteger(payload, ["market_id", "marketId"]);
      const positionId = findPayloadInteger(payload, ["position_id", "positionId"]);
      const size = findPayloadInteger(payload, ["size", "size_delta"]);
      const margin = findPayloadInteger(payload, ["margin", "margin_delta", "amount"]);
      const requestedLeverageBps = findPayloadInteger(payload, ["requested_leverage_bps"]);
      return {
        action: humanizeEntrypoint(entrypoint),
        exposure: joinCompact([
          size !== null ? `${formatAmount(size)} size` : null,
          margin !== null ? `${formatAmount(margin)} margin` : null,
          requestedLeverageBps !== null ? `${formatAmount(requestedLeverageBps / 10000, 2)}x` : null,
        ]) || "Perp action",
        context: joinCompact([
          marketId !== null ? `Market ${marketId}` : null,
          positionId !== null ? `Position #${positionId}` : null,
        ]),
      };
    }
    case "farms": {
      const amount = findPayloadAmount(payload, ["amount"]);
      const position = findPayloadString(payload, ["position"]);
      return {
        action: humanizeEntrypoint(entrypoint),
        exposure: amount ?? "Farm action",
        context: position ? `Position ${position}` : "Farm position",
      };
    }
    case "launchpad": {
      const paymentAmount = findPayloadAmount(payload, ["payment_amount"]);
      const saleAmount = findPayloadAmount(payload, ["sale_amount"]);
      const sale = findPayloadString(payload, ["sale"]);
      const allocation = findPayloadString(payload, ["allocation"]);
      return {
        action: humanizeEntrypoint(entrypoint),
        exposure: joinCompact([
          paymentAmount !== null ? `${paymentAmount} pay` : null,
          saleAmount !== null ? `${saleAmount} sale` : null,
        ]) || "Launchpad action",
        context: joinCompact([
          sale ? `${sale}` : null,
          allocation ? `${allocation}` : null,
        ]),
      };
    }
    case "options": {
      const seriesId = findPayloadInteger(payload, ["series_id", "seriesId"]);
      const positionId = findPayloadInteger(payload, ["position_id", "positionId"]);
      const notional = findPayloadAmount(payload, ["notional"]);
      const collateral = findPayloadAmount(payload, ["amount"]);
      return {
        action: humanizeEntrypoint(entrypoint),
        exposure: joinCompact([
          notional !== null ? `${notional} notional` : null,
          collateral !== null ? `${collateral} collateral` : null,
        ]) || "Option action",
        context: joinCompact([
          seriesId !== null ? `Series #${seriesId}` : null,
          positionId !== null ? `Position #${positionId}` : null,
        ]),
      };
    }
    case "cover": {
      const policyId = findPayloadInteger(payload, ["policy_id", "policyId"]);
      const covered = findPayloadAmount(payload, ["covered_notional"]);
      const payout = findPayloadAmount(payload, ["payout_amount"]);
      return {
        action: humanizeEntrypoint(entrypoint),
        exposure: joinCompact([
          covered !== null ? `${covered} covered` : null,
          payout !== null ? `${payout} payout` : null,
        ]) || "Policy action",
        context: policyId !== null ? `Policy #${policyId}` : "Cover policy",
      };
    }
    case "intents": {
      const intentId = findPayloadString(payload, ["intent_id", "intentId"]);
      const amountIn = findPayloadAmount(payload, ["amount_in", "amountIn"]);
      const amountOut = findPayloadAmount(payload, ["amount_out", "amountOut"]);
      return {
        action: humanizeEntrypoint(entrypoint),
        exposure: joinCompact([
          amountIn !== null ? `${amountIn} in` : null,
          amountOut !== null ? `${amountOut} out` : null,
        ]) || "Intent action",
        context: intentId ? `Intent ${intentId}` : "Solver intent",
      };
    }
    case "vaults": {
      const vaultId = findPayloadString(payload, ["vault_id", "vaultId"]);
      const requestId = findPayloadString(payload, ["request_id", "requestId"]);
      const amount = findPayloadAmount(payload, ["amount", "shares"]);
      return {
        action: humanizeEntrypoint(entrypoint),
        exposure: amount ?? "Vault action",
        context: joinCompact([vaultId, requestId]) || "Vault shares",
      };
    }
    case "escrow": {
      const escrowId = findPayloadString(payload, ["escrow_id", "escrowId"]);
      const amount = findPayloadAmount(payload, ["amount"]);
      const conditionCode = findPayloadInteger(payload, ["condition_code", "conditionCode"]);
      return {
        action: humanizeEntrypoint(entrypoint),
        exposure: joinCompact([
          amount,
          conditionCode !== null ? `condition ${conditionCode}` : null,
        ]) || "Escrow action",
        context: escrowId ? `Escrow ${escrowId}` : "Conditional escrow",
      };
    }
    case "operators": {
      const service = findPayloadString(payload, ["service"]);
      const amount = findPayloadAmount(payload, ["amount", "min_bond"]);
      const health = normalizePrice(payload.health_bps ?? payload.healthBps);
      return {
        action: humanizeEntrypoint(entrypoint),
        exposure: joinCompact([
          amount,
          health !== null ? `${formatBasisPoints(health)} health` : null,
        ]) || "Operator action",
        context: service ? `Service ${service}` : "Bonded operator",
      };
    }
    case "margin": {
      const marketId = findPayloadString(payload, ["market_id", "marketId"]);
      const accountKey = findPayloadString(payload, ["account_key", "accountKey"]);
      const amount = findPayloadAmount(payload, ["amount", "exposure_delta", "exposureDelta", "max_exposure"]);
      return {
        action: humanizeEntrypoint(entrypoint),
        exposure: amount ?? "Margin action",
        context: joinCompact([marketId, accountKey]) || "Portfolio margin",
      };
    }
    case "rwa": {
      const marketId = findPayloadString(payload, ["market_id", "marketId"]);
      const redemptionId = findPayloadString(payload, ["redemption_id", "redemptionId"]);
      const shares = findPayloadAmount(payload, ["shares", "total_shares", "totalShares"]);
      const nav = findPayloadAmount(payload, ["nav_per_share", "initial_nav_per_share"], "decimal");
      return {
        action: humanizeEntrypoint(entrypoint),
        exposure: joinCompact([
          shares !== null ? `${shares} shares` : null,
          nav !== null ? `${nav} NAV` : null,
        ]) || "RWA action",
        context: joinCompact([marketId, redemptionId]) || "RWA market",
      };
    }
    case "dlmmHooks": {
      const hookId = findPayloadString(payload, ["hook_id", "hookId"]);
      const orderId = findPayloadString(payload, ["order_id", "orderId"]);
      const amountIn = findPayloadAmount(payload, ["amount_in", "amountIn"]);
      const minOut = findPayloadAmount(payload, ["min_out", "minOut", "amount_out", "amountOut"]);
      return {
        action: humanizeEntrypoint(entrypoint),
        exposure: joinCompact([
          amountIn !== null ? `${amountIn} in` : null,
          minOut !== null ? `${minOut} out` : null,
        ]) || "Hook action",
        context: joinCompact([hookId, orderId]) || "DLMM hook",
      };
    }
    default:
      return {
        action: humanizeEntrypoint(entrypoint),
        exposure: summarizePayload(payload),
        context: module.label,
      };
  }

  return {
    action: humanizeEntrypoint(entrypoint),
    exposure: summarizePayload(payload),
    context: module.label,
  };
}

function createSvgElement(tagName, attributes = {}) {
  const element = document.createElementNS("http://www.w3.org/2000/svg", tagName);
  Object.entries(attributes).forEach(([name, value]) => {
    element.setAttribute(name, String(value));
  });
  return element;
}

/* What the chart shows now. It is drawn again whenever its frame changes size. */
let chartSource = null;
let chartStops = [];
let chartStop = -1;
let chartSeries = "";

function clearChart(message) {
  chartSource = null;
  chartSeries = "";
  chartStops = [];
  focusChartStop(-1);
  priceChart.replaceChildren();
  priceChart.setAttribute("aria-label", "No prices yet");
  chartEmpty.style.display = "grid";
  chartEmpty.textContent = message;
  stage.setChart(null);
}

/** Round price steps, so the axis reads 1.02, 1.04 and not 1.0069, 1.0419. */
function chartTicks(low, high) {
  const rough = (high - low) / 6;
  const scale = 10 ** Math.floor(Math.log10(rough));
  const step = [1, 2, 2.5, 5, 10].map((size) => size * scale).find((size) => size >= rough);
  const ticks = [];
  for (let index = Math.ceil(low / step); index * step <= high; index += 1) ticks.push(index * step);
  return ticks;
}

function renderChart(fills, candles, metrics, symbols) {
  if (!candles.length && !fills.length) {
    clearChart(currentAuthority()
      ? `No successful router swaps were found for ${truncateMiddle(currentAuthority(), 14, 8)}.`
      : "Enter an authority and refresh to load router history.");
    return;
  }
  chartEmpty.style.display = "none";
  chartSource = { fills, candles, metrics, symbols };
  drawChart();
}

function drawChart() {
  const { fills, candles, metrics, symbols } = chartSource;
  const reading = chartStops[chartStop]?.key;
  const width = chartFrame.clientWidth || 1000;
  const height = chartFrame.clientHeight || 420;
  const padding = { top: 54, right: 74, bottom: 40, left: 22 };
  const floor = height - padding.bottom;

  // One candle has no shape to show, so a wallet's own fills draw the line until there are more.
  const fromCandles = candles.length > 1 || fills.length < 2;
  const trades = fills.slice().reverse();
  const series = fromCandles
    ? candles.slice().reverse().map((candle) => ({
      // A bucket's prices belong to its middle.
      timestampMs: candle.bucketStartMs + DEFAULT_CANDLE_BUCKET_SECS * 500,
      price: candle.close,
      high: candle.high,
      low: candle.low,
      candle,
    }))
    : trades.map((fill) => ({ timestampMs: fill.timestampMs, price: fill.price, high: fill.price, low: fill.price }));

  const values = [
    ...series.flatMap((spot) => [spot.low, spot.high, spot.price]),
    ...trades.map((fill) => fill.price),
    metrics.avgEntry,
  ].filter(Number.isFinite);
  let minValue = values.length ? Math.min(...values) : 0;
  let maxValue = values.length ? Math.max(...values) : 1;
  if (minValue === maxValue) {
    minValue *= 0.92;
    maxValue = maxValue * 1.08 || 1;
  }
  const rangePadding = (maxValue - minValue) * 0.12;
  minValue -= rangePadding;
  maxValue += rangePadding;

  // Candles and fills share one time axis, so a fill stands where it happened.
  const times = [...series, ...trades].map((spot) => spot.timestampMs).filter(Number.isFinite);
  const firstTime = Math.min(...times);
  const lastTime = Math.max(...times);
  const plotWidth = width - padding.left - padding.right;
  const xForTime = (timestampMs, index, count) => {
    const ratio = Number.isFinite(timestampMs) && lastTime > firstTime
      ? (timestampMs - firstTime) / (lastTime - firstTime)
      : (index + 0.5) / count;
    return padding.left + 14 + ratio * (plotWidth - 28);
  };
  const yForValue = (value) => floor - ((value - minValue) / (maxValue - minValue)) * (floor - padding.top);

  priceChart.replaceChildren();
  priceChart.setAttribute("viewBox", `0 0 ${width} ${height}`);
  const draw = (tagName, attributes, text) => {
    const element = createSvgElement(tagName, attributes);
    if (text) element.textContent = text;
    priceChart.append(element);
    return element;
  };

  chartTicks(minValue, maxValue).forEach((value) => {
    const y = yForValue(value);
    draw("line", { class: "chart-grid", x1: padding.left, x2: width - padding.right, y1: y, y2: y });
    draw("text", { class: "chart-label", x: width - padding.right + 12, y: y + 4 }, formatAmount(value, 4));
  });

  const line = series.map((spot, index) => ({
    x: xForTime(spot.timestampMs, index, series.length),
    y: yForValue(spot.price),
    high: yForValue(spot.high),
    low: yForValue(spot.low),
  }));
  const linePath = line.map(({ x, y }, index) => `${index ? "L" : "M"} ${x.toFixed(2)} ${y.toFixed(2)}`).join(" ");
  if (line.length > 1) {
    draw("path", { class: "chart-area", d: `${linePath} L ${line.at(-1).x.toFixed(2)} ${floor} L ${line[0].x.toFixed(2)} ${floor} Z` });
    line.filter(({ high, low }) => low - high > 5).forEach(({ x, high, low }) => {
      draw("line", { class: "chart-range", x1: x, x2: x, y1: high, y2: low });
    });
    draw("path", { class: "chart-line", d: linePath, pathLength: 1 });
  }

  if (Number.isFinite(metrics.avgEntry)) {
    const y = yForValue(metrics.avgEntry);
    draw("line", { class: "chart-avg", x1: padding.left, x2: width - padding.right, y1: y, y2: y });
    draw("text", { class: "chart-label avg", x: padding.left + 4, y: y - 8 }, `avg ${formatAmount(metrics.avgEntry, 4)}`);
  }

  const dots = trades.map((fill, index) => ({
    x: xForTime(fill.timestampMs, index, trades.length),
    y: yForValue(fill.price),
    side: fill.side,
  }));
  dots.forEach(({ x, y, side }) => {
    // Buys point up from below and sells point down from above, so color is never the only sign.
    const [tip, base] = side === "buy" ? [y + 13, y + 20] : [y - 13, y - 20];
    draw("circle", { class: `chart-fill ${side}`, cx: x, cy: y, r: 6 });
    draw("path", { class: `chart-arrow ${side}`, d: `M ${x} ${tip} L ${x - 5} ${base} L ${x + 5} ${base} Z` });
  });

  const heading = `${fromCandles ? "Swap candles" : "Executed price"} in ${symbols.baseSymbol} per ${symbols.quoteSymbol}`;
  draw("text", { class: "chart-title", x: padding.left, y: 28 }, heading);
  if (times.length) {
    const [from, to] = [formatTimestamp(firstTime), formatTimestamp(lastTime)];
    draw("text", { class: "chart-label", x: padding.left, y: height - 14 }, from);
    if (to !== from) draw("text", { class: "chart-label end", x: width - padding.right, y: height - 14 }, to);
  }
  priceChart.setAttribute("aria-label", `${heading}. ${formatCount(trades.length)} fills. Every fill is listed in Swap history.`);

  chartStops = [
    ...(fromCandles
      ? series.map(({ timestampMs, candle }, index) => ({
        ...line[index],
        key: `candle:${candle.bucketStartMs}`,
        title: formatTimestamp(timestampMs),
        rows: [["Close", candle.close], ["High", candle.high], ["Low", candle.low]]
          .map(([label, value]) => [label, `${formatAmount(value, 4)} ${symbols.baseSymbol}`]),
      }))
      : []),
    ...trades.map((fill, index) => ({
      x: dots[index].x,
      y: dots[index].y,
      key: `fill:${tradeScope()}:${fill.recordId}`,
      side: fill.side,
      title: formatTimestamp(fill.timestampMs, `Record #${fill.recordId}`),
      rows: [
        fill.side === "buy"
          ? ["Bought", formatAssetAmount(fill.amountOut, symbols.quoteSymbol)]
          : ["Sold", formatAssetAmount(fill.amountIn, symbols.quoteSymbol)],
        ["Price", `${formatAmount(fill.price, 4)} ${symbols.baseSymbol}`],
      ],
    })),
  ].sort((left, right) => left.x - right.x);

  // Draw the line in once for each new series, not on every live refresh.
  const seriesName = `${heading}:${tradeScope()}`;
  priceChart.classList.toggle("arriving", chartSeries !== seriesName);
  chartSeries = seriesName;
  stage.setChart({ width, height, floor, line, fills: dots });
  // A live refresh or a resize keeps the point someone is reading.
  focusChartStop(chartStops.findIndex((stop) => stop.key === reading));
}

/** Show the crosshair and the reading for one point, or neither for -1. */
function focusChartStop(index) {
  chartStop = index;
  priceChart.querySelector(".chart-cross")?.remove();
  const stop = chartStops[index];
  chartTip.hidden = !stop;
  stage.focusChart(stop ? stop.x : null);
  if (!stop) return;

  const cross = createSvgElement("g", { class: "chart-cross" });
  cross.append(
    createSvgElement("line", { x1: stop.x, x2: stop.x, y1: 40, y2: chartFrame.clientHeight - 40 }),
    createSvgElement("circle", { cx: stop.x, cy: stop.y, r: 11 }),
  );
  priceChart.append(cross);

  const title = document.createElement("span");
  title.textContent = stop.title;
  const rows = stop.rows.map(([label, value], row) => {
    const entry = document.createElement("div");
    const reading = document.createElement("strong");
    reading.textContent = value;
    const name = document.createElement("span");
    name.textContent = label;
    if (!row && stop.side) name.className = `side ${stop.side}`;
    entry.append(name, reading);
    return entry;
  });
  chartTip.replaceChildren(title, ...rows);
  const room = chartFrame.clientWidth - chartTip.offsetWidth - 12;
  const beside = stop.x + 20 > room ? stop.x - chartTip.offsetWidth - 20 : stop.x + 20;
  const above = clamp(stop.y - chartTip.offsetHeight - 14, 12, chartFrame.clientHeight - chartTip.offsetHeight - 12);
  chartTip.style.transform = `translate(${clamp(beside, 12, Math.max(12, room))}px, ${above}px)`;
}

function attachChartListeners() {
  chartFrame.addEventListener("pointermove", (event) => {
    if (!chartStops.length) return;
    const box = chartFrame.getBoundingClientRect();
    const [x, y] = [event.clientX - box.left, event.clientY - box.top];
    // Time decides first. Height only settles points that share a moment.
    const away = (stop) => Math.abs(stop.x - x) + Math.abs(stop.y - y) * 0.05;
    let nearest = 0;
    chartStops.forEach((stop, index) => {
      if (away(stop) < away(chartStops[nearest])) nearest = index;
    });
    if (nearest !== chartStop) focusChartStop(nearest);
  });
  chartFrame.addEventListener("pointerleave", () => focusChartStop(-1));
  chartFrame.addEventListener("blur", () => focusChartStop(-1));
  chartFrame.addEventListener("keydown", (event) => {
    if (event.key === "Escape") focusChartStop(-1);
    const step = { ArrowLeft: -1, ArrowRight: 1 }[event.key];
    if (!step || !chartStops.length) return;
    event.preventDefault();
    const from = chartStop < 0 && step < 0 ? chartStops.length : chartStop;
    focusChartStop(clamp(from + step, 0, chartStops.length - 1));
  });
  new ResizeObserver(() => {
    if (chartSource) drawChart();
  }).observe(chartFrame);
}

/* The newest fill shown for this account. Later ones are news. */
const shownFill = { scope: "", recordId: 0 };

/** Fills that arrived since the last look. A first load brings none. */
function takeNewFills(fills) {
  const scope = tradeScope();
  const known = shownFill.scope === scope ? shownFill.recordId : Infinity;
  const fresh = new Set(fills.filter((fill) => fill.recordId > known).map((fill) => fill.recordId));
  shownFill.scope = scope;
  shownFill.recordId = Math.max(0, ...fills.map((fill) => fill.recordId));
  return fresh;
}

function renderRecentFills(fills, symbols) {
  recentFills.replaceChildren();
  const fresh = takeNewFills(fills);
  if (fresh.size) stage.pulse();
  if (!fills.length) {
    recentFills.textContent = "No fills loaded yet.";
    recentFills.className = "fill-stack empty-copy";
    return;
  }

  recentFills.className = "fill-stack";
  fills.slice(0, 6).forEach((fill) => {
    const card = document.createElement("article");
    card.className = `fill-card ${fill.side}`;
    card.classList.toggle("fresh", fresh.has(fill.recordId));

    const headline = document.createElement("strong");
    headline.textContent = fill.side === "buy"
      ? `Bought ${formatAssetAmount(fill.amountOut, symbols.quoteSymbol)}`
      : `Sold ${formatAssetAmount(fill.amountIn, symbols.quoteSymbol)}`;
    card.append(headline);

    const detail = document.createElement("div");
    detail.className = "subdued";
    detail.textContent = fill.side === "buy"
      ? `Spent ${formatAssetAmount(fill.amountIn, symbols.baseSymbol)} at ${formatAmount(fill.price, 4)} ${symbols.baseSymbol}`
      : `Realized ${formatAssetAmount(fill.amountOut, symbols.baseSymbol)} at ${formatAmount(fill.price, 4)} ${symbols.baseSymbol}`;
    card.append(detail);

    const meta = document.createElement("div");
    meta.className = "fill-meta";
    const left = document.createElement("span");
    left.textContent = formatTimestamp(fill.timestampMs, `Record #${fill.recordId}`);
    const right = document.createElement("span");
    right.textContent = fill.executionHash
      ? truncateMiddle(fill.executionHash, 10, 8)
      : `journal #${fill.recordId}`;
    meta.append(left, right);
    card.append(meta);

    recentFills.append(card);
  });
}

function renderJournal(fills, symbols) {
  journalBody.replaceChildren();
  if (!fills.length) {
    const row = document.createElement("tr");
    const cell = document.createElement("td");
    cell.colSpan = 7;
    cell.className = "empty-row";
    cell.textContent = currentAuthority()
      ? "No executed router fills were found for this authority."
      : "Enter an authority and refresh to load fills.";
    row.append(cell);
    journalBody.append(row);
    return;
  }

  fills.forEach((fill) => {
    const row = document.createElement("tr");

    const timeCell = document.createElement("td");
    timeCell.textContent = formatTimestamp(fill.timestampMs, `#${fill.recordId}`);
    row.append(timeCell);

    const sideCell = document.createElement("td");
    const sidePill = document.createElement("span");
    sidePill.className = `side-pill ${fill.side}`;
    sidePill.textContent = fill.side === "buy" ? "Buy Quote" : "Sell Quote";
    sideCell.append(sidePill);
    row.append(sideCell);

    const inCell = document.createElement("td");
    inCell.textContent = fill.side === "buy"
      ? formatAssetAmount(fill.amountIn, symbols.baseSymbol)
      : formatAssetAmount(fill.amountIn, symbols.quoteSymbol);
    row.append(inCell);

    const outCell = document.createElement("td");
    outCell.textContent = fill.side === "buy"
      ? formatAssetAmount(fill.amountOut, symbols.quoteSymbol)
      : formatAssetAmount(fill.amountOut, symbols.baseSymbol);
    row.append(outCell);

    const priceCell = document.createElement("td");
    priceCell.textContent = `${formatAmount(fill.price, 4)} ${symbols.baseSymbol}`;
    row.append(priceCell);

    const protectionCell = document.createElement("td");
    protectionCell.textContent = formatPercent(fill.protectionRatio);
    protectionCell.title = `Min out ${formatAssetAmount(fill.minOut, fill.side === "buy" ? symbols.quoteSymbol : symbols.baseSymbol)}`;
    row.append(protectionCell);

    const hashCell = document.createElement("td");
    const hashCode = document.createElement("code");
    hashCode.title = fill.executionHash || `journal record ${fill.recordId}`;
    hashCode.textContent = fill.executionHash
      ? truncateMiddle(fill.executionHash, 10, 8)
      : `record-${fill.recordId}`;
    hashCell.append(hashCode);
    row.append(hashCell);

    journalBody.append(row);
  });
}

function renderModuleRadar(modules) {
  moduleRadar.replaceChildren();
  if (!modules.length) {
    moduleRadar.textContent = "No module summaries loaded yet.";
    moduleRadar.className = "radar-stack empty-copy";
    return;
  }

  moduleRadar.className = "radar-stack";
  modules.forEach((module) => {
    const row = document.createElement("button");
    row.type = "button";
    row.className = `radar-row ${module.statusTone}`;
    row.classList.toggle("selected", module.key === availableModuleKey(state.selectedModuleKey));
    row.addEventListener("click", () => {
      applyModuleSelection(module.key);
    });

    const heading = document.createElement("div");
    heading.className = "radar-heading";

    const label = document.createElement("strong");
    label.textContent = module.label;
    heading.append(label);

    const status = document.createElement("span");
    status.className = `status-chip ${module.statusTone}`;
    status.textContent = module.statusLabel;
    heading.append(status);
    row.append(heading);

    const value = document.createElement("div");
    value.className = "radar-value";
    value.textContent = module.radarValue;
    row.append(value);

    const copy = document.createElement("div");
    copy.className = "subdued";
    copy.textContent = module.blurb;
    row.append(copy);

    moduleRadar.append(row);
  });
}

function renderModuleGrid(modules) {
  moduleGrid.replaceChildren();
  if (!modules.length) {
    const panel = document.createElement("article");
    panel.className = "module-card empty-panel";
    panel.textContent = "No module summaries loaded yet.";
    moduleGrid.append(panel);
    return;
  }

  modules.forEach((module) => {
    const card = document.createElement("button");
    card.type = "button";
    card.className = `module-card ${module.statusTone}`;
    const selected = module.key === availableModuleKey(state.selectedModuleKey);
    card.classList.toggle("selected", selected);
    card.setAttribute("aria-pressed", String(selected));
    card.addEventListener("click", () => {
      applyModuleSelection(module.key);
    });

    const art = stage.emblem(module.key, "card");
    if (art) card.append(art);

    const header = document.createElement("div");
    header.className = "module-card-header";

    const titleLockup = document.createElement("div");
    const title = document.createElement("h4");
    title.textContent = module.label;
    const contract = document.createElement("p");
    contract.className = "subdued module-contract";
    contract.textContent = module.contractKey;
    titleLockup.append(title, contract);
    header.append(titleLockup);

    const status = document.createElement("span");
    status.className = `status-chip ${module.statusTone}`;
    status.textContent = module.statusLabel;
    header.append(status);
    card.append(header);

    const hero = document.createElement("div");
    hero.className = "module-hero";
    hero.textContent = module.hero;
    card.append(hero);

    const copy = document.createElement("p");
    copy.className = "subdued module-copy";
    copy.textContent = module.blurb;
    card.append(copy);

    const metricGrid = document.createElement("div");
    metricGrid.className = "module-metrics";
    module.metrics.forEach((metric) => {
      const cell = document.createElement("article");
      cell.className = "module-metric";
      const label = document.createElement("span");
      label.textContent = metric.label;
      const value = document.createElement("strong");
      value.textContent = metric.value;
      cell.append(label, value);
      metricGrid.append(cell);
    });
    card.append(metricGrid);

    const footer = document.createElement("div");
    footer.className = "module-footer";
    const address = document.createElement("code");
    address.textContent = module.contractAddress
      ? truncateMiddle(module.contractAddress, 14, 10)
      : "no contract";
    footer.append(address);
    card.append(footer);

    moduleGrid.append(card);
  });
}

function filteredUnifiedActivities() {
  if (!Array.isArray(state.workspace?.unifiedActivities)) {
    return [];
  }
  if (state.activityFilterKey === "all") {
    return state.workspace.unifiedActivities;
  }
  return state.workspace.unifiedActivities.filter((item) => item.moduleKey === state.activityFilterKey);
}

function renderActivityFilters(modules) {
  activityFilterBar.replaceChildren();

  const allButton = document.createElement("button");
  allButton.type = "button";
  allButton.className = "filter-chip";
  allButton.classList.toggle("active", state.activityFilterKey === "all");
  allButton.textContent = "All products";
  allButton.addEventListener("click", () => {
    applyActivityFilter("all");
  });
  activityFilterBar.append(allButton);

  modules.forEach((module) => {
    const button = document.createElement("button");
    button.type = "button";
    button.className = `filter-chip ${module.key}`;
    button.classList.toggle("active", state.activityFilterKey === module.key);
    button.textContent = module.label;
    button.addEventListener("click", () => {
      applyActivityFilter(module.key);
    });
    activityFilterBar.append(button);
  });
}

function renderFocusedModule(module, items) {
  if (!module) {
    focusTitle.textContent = "Swaps";
    focusCopy.textContent = "Select a product from the radar or overview to keep one surface in focus while the rest stay visible.";
    focusHero.textContent = "-";
    focusContract.innerHTML = "<code>-</code>";
    focusMetrics.innerHTML = '<article class="module-metric"><span>Loading</span><strong>-</strong></article>';
    focusFeedCount.textContent = "0";
    focusFeed.textContent = "No focused product activity yet.";
    focusFeed.className = "focus-event-list empty-copy";
    return;
  }

  const art = stage.emblem(module.key, "focus");
  if (focusArt.firstChild !== art) focusArt.replaceChildren(...(art ? [art] : []));
  focusTitle.textContent = module.label;
  focusCopy.textContent = module.blurb;
  focusHero.textContent = module.hero;
  focusContract.innerHTML = "";
  const contractCode = document.createElement("code");
  contractCode.textContent = module.contractAddress
    ? `${module.contractKey} · ${truncateMiddle(module.contractAddress, 18, 12)}`
    : `${module.contractKey} · not deployed`;
  focusContract.append(contractCode);

  focusMetrics.replaceChildren();
  module.metrics.forEach((metric) => {
    const cell = document.createElement("article");
    cell.className = "module-metric";
    const label = document.createElement("span");
    label.textContent = metric.label;
    const value = document.createElement("strong");
    value.textContent = metric.value;
    cell.append(label, value);
    focusMetrics.append(cell);
  });

  focusFeedCount.textContent = String(items.length);
  focusFeed.replaceChildren();
  if (!items.length) {
    focusFeed.textContent = "No focused product activity yet.";
    focusFeed.className = "focus-event-list empty-copy";
    return;
  }

  focusFeed.className = "focus-event-list";
  items.slice(0, 5).forEach((item) => {
    const event = document.createElement("article");
    event.className = "focus-event";

    const header = document.createElement("div");
    header.className = "focus-event-header";
    const action = document.createElement("strong");
    action.textContent = item.action;
    const time = document.createElement("span");
    time.className = "subdued";
    time.textContent = formatTimestamp(item.timestampMs, "-");
    header.append(action, time);
    event.append(header);

    const exposure = document.createElement("div");
    exposure.className = "focus-event-body";
    exposure.textContent = item.exposure;
    event.append(exposure);

    const context = document.createElement("div");
    context.className = "subdued";
    context.textContent = item.context;
    event.append(context);

    focusFeed.append(event);
  });
}

function renderUnifiedActivity(items) {
  activityBody.replaceChildren();
  if (!items.length) {
    const row = document.createElement("tr");
    const cell = document.createElement("td");
    cell.colSpan = 6;
    cell.className = "empty-row";
    cell.textContent = currentAuthority()
      ? "No recent cross-product activity was found for this authority."
      : "Enter an authority to load recent product activity.";
    row.append(cell);
    activityBody.append(row);
    return;
  }

  items.forEach((item) => {
    const row = document.createElement("tr");

    const timeCell = document.createElement("td");
    timeCell.textContent = formatTimestamp(item.timestampMs, "-");
    row.append(timeCell);

    const productCell = document.createElement("td");
    const pill = document.createElement("span");
    pill.className = `product-pill ${item.moduleKey}`;
    pill.textContent = item.moduleLabel;
    productCell.append(pill);
    row.append(productCell);

    const actionCell = document.createElement("td");
    actionCell.textContent = item.action;
    row.append(actionCell);

    const exposureCell = document.createElement("td");
    exposureCell.textContent = item.exposure;
    row.append(exposureCell);

    const contextCell = document.createElement("td");
    contextCell.textContent = item.context;
    row.append(contextCell);

    const executionCell = document.createElement("td");
    const code = document.createElement("code");
    code.textContent = truncateMiddle(item.executionHash || "-", 10, 8);
    code.title = item.executionHash || "-";
    executionCell.append(code);
    row.append(executionCell);

    activityBody.append(row);
  });
}

function applySignedClass(element, value) {
  element.classList.remove("positive", "negative", "neutral");
  if (!Number.isFinite(value) || value === 0) {
    element.classList.add("neutral");
    return;
  }
  element.classList.add(value > 0 ? "positive" : "negative");
}

function renderWorkspace() {
  renderDeploymentSummary();
  renderLiveStatus();

  if (!state.workspace) {
    pairSymbol.textContent = "XOR / ???";
    pairCopy.textContent = "Swap fills and account metrics come from Torii rollups.";
    metricAvgEntry.textContent = "-";
    metricAvgExit.textContent = "-";
    metricOpenPosition.textContent = "-";
    metricRealizedPnl.textContent = "-";
    metricTotalPnl.textContent = "-";
    insightLastPrice.textContent = "-";
    insightUnrealizedPnl.textContent = "-";
    insightWinRate.textContent = "-";
    insightCushion.textContent = "-";
    insightBaseSpent.textContent = "-";
    insightBaseRealized.textContent = "-";
    recentFills.textContent = "No fills loaded yet.";
    recentFills.className = "fill-stack empty-copy";
    moduleRadar.textContent = "No module summaries loaded yet.";
    moduleRadar.className = "radar-stack empty-copy";
    focusTitle.textContent = "Swaps";
    focusCopy.textContent = "Select a product from the radar or overview to keep one surface in focus while the rest stay visible.";
    focusHero.textContent = "-";
    focusContract.innerHTML = "<code>-</code>";
    focusMetrics.innerHTML = '<article class="module-metric"><span>Loading</span><strong>-</strong></article>';
    focusFeedCount.textContent = "0";
    focusFeed.textContent = "No focused product activity yet.";
    focusFeed.className = "focus-event-list empty-copy";
    historyHeadDisplay.textContent = "-";
    historyCountDisplay.textContent = "-";
    applySignedClass(metricRealizedPnl, NaN);
    applySignedClass(metricTotalPnl, NaN);
    applySignedClass(insightUnrealizedPnl, NaN);
    moduleGrid.innerHTML = '<article class="module-card empty-panel">Loading module summaries…</article>';
    activityFilterBar.innerHTML = '<button type="button" class="filter-chip active">All products</button>';
    journalBody.innerHTML = '<tr><td colspan="7" class="empty-row">Loading…</td></tr>';
    activityBody.innerHTML = '<tr><td colspan="6" class="empty-row">Loading…</td></tr>';
    clearChart("No successful router swaps found for this authority.");
    stage.setPair("XOR", "");
    syncTradeControls();
    return;
  }

  const {
    assets: symbols,
    historyHead,
    fills,
    candles,
    metrics,
    authority,
    modules,
    unifiedActivities,
  } = state.workspace;
  const newestVisibleRecord = fills[0]?.recordId ?? null;
  const oldestVisibleRecord = fills[fills.length - 1]?.recordId ?? null;
  state.selectedModuleKey = availableModuleKey(state.selectedModuleKey);
  if (state.activityFilterKey !== "all" && !modules.some((module) => module.key === state.activityFilterKey)) {
    state.activityFilterKey = state.selectedModuleKey;
  }
  const selectedModule = currentSelectedModule();
  const visibleActivities = filteredUnifiedActivities();
  const focusedItems = (state.workspace.unifiedActivities || []).filter(
    (item) => item.moduleKey === selectedModule?.key,
  );

  pairSymbol.textContent = pairLabel(symbols.baseSymbol, symbols.quoteSymbol);
  stage.setPair(symbols.baseSymbol, symbols.quoteSymbol);
  pairCopy.textContent = authority
    ? `Executed fills, swap candles, and wallet-level trader math for ${truncateMiddle(authority, 16, 10)} using the deployed DLMM router.`
    : "Swap candles and fills loaded without an authority filter.";

  metricAvgEntry.textContent = Number.isFinite(metrics.avgEntry)
    ? `${formatAmount(metrics.avgEntry, 4)} ${symbols.baseSymbol}`
    : "-";
  metricAvgExit.textContent = Number.isFinite(metrics.avgExit)
    ? `${formatAmount(metrics.avgExit, 4)} ${symbols.baseSymbol}`
    : "-";
  metricOpenPosition.textContent = formatAssetAmount(metrics.openQuoteAmount, symbols.quoteSymbol);
  metricRealizedPnl.textContent = formatSwapPnl(metrics.realizedPnlBase, symbols.baseSymbol, metrics);
  metricTotalPnl.textContent = formatSwapPnl(metrics.totalPnlBase, symbols.baseSymbol, metrics);
  applySignedClass(metricRealizedPnl, metrics.realizedPnlBase);
  applySignedClass(metricTotalPnl, metrics.totalPnlBase);

  insightLastPrice.textContent = Number.isFinite(metrics.lastPrice)
    ? `${formatAmount(metrics.lastPrice, 4)} ${symbols.baseSymbol}`
    : "-";
  insightUnrealizedPnl.textContent = formatSwapPnl(metrics.unrealizedPnlBase, symbols.baseSymbol, metrics);
  applySignedClass(insightUnrealizedPnl, metrics.unrealizedPnlBase);
  insightWinRate.textContent = metrics.realizedPnlBase === null ? "Unknown" : formatPercent(metrics.winRate);
  insightCushion.textContent = formatPercent(metrics.avgCushionRatio);
  insightBaseSpent.textContent = formatAssetAmount(metrics.totalBaseSpent, symbols.baseSymbol);
  insightBaseRealized.textContent = formatAssetAmount(metrics.totalBaseRealized, symbols.baseSymbol);
  insightNote.textContent = fills.length
    ? `Showing ${formatCount(fills.length)} exact fills through router journal head ${historyHead}; newest visible record #${newestVisibleRecord}, oldest visible record #${oldestVisibleRecord}. The chart is sourced from ${formatCount(candles.length)} rollup candle${candles.length === 1 ? "" : "s"} while ${formatCount(modules.length)} trader surfaces stay live beside it.`
    : `No successful router fills are visible for this wallet yet. ${formatCount(modules.length)} trader surfaces are still summarized so the user can see product posture and submit from one frame.`;

  if (metrics.realizedPnlBase === null) {
    insightNote.textContent = "PnL and win rate are unknown because the visible history does not include the cost basis for all sales. Open quote reflects visible fills only.";
  }

  historyHeadDisplay.textContent = formatCount(historyHead);
  historyCountDisplay.textContent = formatCount(fills.length);

  renderRecentFills(fills, symbols);
  renderModuleRadar(modules);
  renderModuleGrid(modules);
  renderFocusedModule(selectedModule, focusedItems);
  renderActivityFilters(modules);
  renderJournal(fills, symbols);
  renderUnifiedActivity(visibleActivities);
  renderChart(fills, candles, metrics, symbols);
  syncTradeControls();
}

function stageWorkspaceForLoading(identity, message) {
  if (!workspaceMatchesIdentity(identity)) {
    state.workspace = null;
    renderWorkspace();
  }
  setBanner(statusBanner, message, "muted");
}

function refreshWorkspace(options = {}) {
  state.workspaceRefresh = loadWorkspace(options);
  return state.workspaceRefresh;
}

async function loadWorkspace(options) {
  const token = ++state.refreshToken;
  const reloadCatalog = options.reloadCatalog !== false || !state.catalogReady;
  state.workspaceReady = false;
  let identity = "";

  try {
    if (reloadCatalog) {
      state.catalogReady = false;
      renderTradeResult();
      const catalog = await fetchCatalog();
      if (token !== state.refreshToken) {
        return;
      }
      if (!Array.isArray(catalog?.environments) || catalog.ok === false || catalog.incomplete) {
        throw new Error("Deployment catalog is unavailable or incomplete.");
      }
      normalizeEnvironmentSelection(catalog);
      state.catalogReady = true;
    }

    const environment = state.currentEnvironment;
    const contract = state.currentContract;
    const authority = currentAuthority();
    identity = synchronizeWorkspaceIdentity();
    rememberAuthority();
    syncTradeControls();

    if (!environment) {
      throw new Error("No deployment environment was found.");
    }
    if (!contract) {
      throw new Error(`No deployed ${state.catalog?.preferred_contract_key || "router"} contract is available in ${environment.name}.`);
    }
    if (!authority) {
      stageWorkspaceForLoading(identity, "Enter an authority to load router state, chart history, and PnL.");
      ensureLiveFollow();
      return;
    }

    stageWorkspaceForLoading(
      identity,
      `Loading ${environment.name} trader cockpit for ${truncateMiddle(authority, 16, 10)}…`,
    );

    const [
      accountResult,
      fillsResult,
      candlesResult,
      activityResult,
    ] = await Promise.all([
      fetchProxyGet("/api/contracts/rollups/trader/account", {
        environment: environment.name,
        authority,
      }),
      fetchProxyGet("/api/contracts/rollups/swaps/fills", {
        environment: environment.name,
        authority,
        limit: DEFAULT_VISIBLE_FILL_LIMIT,
      }),
      fetchProxyGet("/api/contracts/rollups/swaps/candles", {
        environment: environment.name,
        authority,
        limit: DEFAULT_CANDLE_LIMIT,
        bucket_secs: DEFAULT_CANDLE_BUCKET_SECS,
      }),
      fetchProxyGet("/api/contracts/rollups/trader/activity", {
        environment: environment.name,
        authority,
        limit: DEFAULT_UNIFIED_ACTIVITY_LIMIT,
      }),
    ]);

    if (token !== state.refreshToken || identity !== workspaceIdentity()) {
      return;
    }

    const accountPayload = unwrapProxyValue(
      requireProxySuccess(accountResult, "trader account").response_json,
    ) || {};
    const fillsPayload = unwrapProxyValue(
      requireProxySuccess(fillsResult, "swap fills").response_json,
    ) || {};
    const candlesPayload = unwrapProxyValue(
      requireProxySuccess(candlesResult, "swap candles").response_json,
    ) || {};
    const activityPayload = unwrapProxyValue(
      requireProxySuccess(activityResult, "trader activity").response_json,
    ) || {};

    for (const rollup of [accountPayload, fillsPayload, candlesPayload, activityPayload]) {
      if (rollup.ok !== true || rollup.incomplete || (rollup.authority != null && rollup.authority !== authority)) {
        throw new Error("Trader data is incomplete or belongs to a different authority.");
      }
    }
    if (fillsPayload.contract_address && fillsPayload.contract_address !== contract.contract_address) {
      throw new Error("Swap history belongs to a different router.");
    }
    // The account and journal are independent reads. A trade may have landed
    // between them. Never combine the newer position with the older history.
    const fills = normalizeRollupFills(fillsPayload.items);
    const candles = normalizeRollupCandles(candlesPayload.items);
    const { historyHead, fillCount, metrics } = accountPayload;
    if (!Number.isSafeInteger(historyHead) || historyHead < 0 || historyHead !== fillsPayload.history_head
        || !Number.isSafeInteger(fillCount) || Math.min(fillCount, DEFAULT_VISIBLE_FILL_LIMIT) !== fills.length) {
      throw new Error("The account and swap history are out of sync.");
    }
    if (fills.some((fill) => fill.trader !== authority)) {
      throw new Error("Swap history contains fills for a different authority.");
    }
    // The account can include more history than the visible fills page. Keep
    // legitimate nulls for unknown cost basis, but never invent missing metrics.
    const totals = ["openQuoteAmount", "totalBaseSpent", "totalBaseRealized"];
    const nullable = ["avgEntry", "avgExit", "lastPrice", "realizedPnlBase", "unrealizedPnlBase",
      "totalPnlBase", "winRate", "avgCushionRatio"];
    if (!metrics || totals.some((key) => !Number.isFinite(metrics[key]))
        || nullable.some((key) => metrics[key] !== null && !Number.isFinite(metrics[key]))) {
      throw new Error("Trader account returned incomplete swap metrics.");
    }
    const assetIds = await resolveSwapAssets(environment, contract, authority, accountPayload, fillsPayload);
    if (token !== state.refreshToken || identity !== workspaceIdentity()) {
      return;
    }
    const [base, quote] = await Promise.all([
      fetchAssetDefinition(environment, assetIds.baseAssetId, { isBase: true }),
      fetchAssetDefinition(environment, assetIds.quoteAssetId, { isBase: false }),
    ]);
    if (token !== state.refreshToken || identity !== workspaceIdentity()) {
      return;
    }
    const assets = {
      ...assetIds,
      baseAssetScale: base.scale,
      quoteAssetScale: quote.scale,
      baseSymbol: base.symbol,
      quoteSymbol: quote.symbol,
    };
    const unifiedActivities = normalizeTraderActivityItems(activityPayload.items, environment.contracts, assets);
    let modules = normalizeModuleCards(accountPayload.modules);
    const missingModuleKeys = PRODUCT_DEFINITIONS
      .map((definition) => definition.key)
      .filter((key) => !modules.some((module) => module.key === key));
    if (missingModuleKeys.length) {
      const fallbackModules = await loadProductModules(environment, authority, fills, metrics, assets);
      const fallbackByKey = new Map(fallbackModules.map((module) => [module.key, module]));
      modules = modules.concat(
        missingModuleKeys
          .map((key) => fallbackByKey.get(key))
          .filter(Boolean),
      );
    }
    if (token !== state.refreshToken || identity !== workspaceIdentity()) {
      return;
    }

    state.workspace = {
      identity,
      environmentName: environment.name,
      authority,
      assets,
      historyHead,
      fills,
      candles,
      metrics,
      modules,
      unifiedActivities,
    };
    state.workspaceReady = true;
    renderWorkspace();

    setBanner(
      statusBanner,
      `Loaded ${formatCount(fills.length)} executed fill${fills.length === 1 ? "" : "s"} and ${formatCount(unifiedActivities.length)} recent product actions for ${truncateMiddle(authority, 16, 10)} on ${environment.name}.`,
      "success",
    );
    state.lastRefreshMs = Date.now();
    renderLiveStatus();
    ensureLiveFollow();
  } catch (error) {
    if (token !== state.refreshToken || (identity && identity !== workspaceIdentity())) {
      return;
    }
    console.error(error);
    state.workspaceReady = false;
    renderWorkspace();
    setBanner(
      statusBanner,
      `${error.message || "Failed to load trader cockpit."}${state.workspace ? " Retaining the last complete workspace. Refresh successfully to submit." : ""}`,
      state.workspace ? "warning" : "error",
    );
    ensureLiveFollow();
  }
}

function tradeScope() {
  const env = state.currentEnvironment;
  return JSON.stringify([env?.name, env?.chain_fingerprint?.chain, env?.torii_url, currentAuthority()]);
}

function loadPendingTrades() {
  const labels = new Set(Object.values(ACTION_RAILS).flatMap((rail) => rail.actions.map((action) => action.label)));
  try {
    const entries = JSON.parse(sessionStorage.getItem(PENDING_TRADES_KEY) || "[]");
    for (const entry of entries) {
      const { scope, receipt } = entry || {};
      if (typeof scope !== "string" || !receipt) continue;
      const { hash, startedAtMs } = receipt;
      const label = labels.has(receipt.label) ? receipt.label : "Trade";
      const session = state.tradeSessions.get(scope) || { scope, receipts: [] };
      if (typeof hash === "string" && TRANSACTION_HASH.test(hash)) {
        // A local reminder cannot prove submission, acceptance or finality.
        session.receipts.push({ hash, label, restored: true });
      } else if (hash == null && Number.isSafeInteger(startedAtMs) && startedAtMs > 0 && startedAtMs <= 8.64e15) {
        session.receipts.push({ label, startedAtMs });
      } else {
        continue;
      }
      state.tradeSessions.set(scope, session);
    }
  } catch (error) {
    state.tradeStorageIssue = "read";
    console.warn("Could not restore pending transactions.", error);
  }
}

function persistPendingTrades() {
  // Save the action before dispatch so a reload cannot erase an uncertain submission.
  // Never store the signed request or raw proxy errors.
  const entries = [];
  for (const { scope, receipts } of state.tradeSessions.values()) {
    for (const { hash, label, outcome, startedAtMs } of receipts) {
      if (!outcome) entries.push({ scope, receipt: hash ? { hash, label } : { label, startedAtMs } });
    }
  }
  try {
    if (entries.length) sessionStorage.setItem(PENDING_TRADES_KEY, JSON.stringify(entries));
    else sessionStorage.removeItem(PENDING_TRADES_KEY);
    state.tradeStorageIssue = "";
  } catch (error) {
    state.tradeStorageIssue = entries.length ? "save" : "clear";
    console.warn("Could not save pending transactions.", error);
  }
}

function renderTradeStorageWarning(session) {
  const hasPending = Array.from(state.tradeSessions.values()).some(
    (item) => item.receipts.some((receipt) => !receipt.outcome),
  );
  clearTraderWarning.hidden = !hasPending;
  if (hasPending) clearTraderStateButton.setAttribute("aria-describedby", clearTraderWarning.id);
  else clearTraderStateButton.removeAttribute("aria-describedby");
  let message = "";
  if (state.tradeStorageIssue === "read") {
    message = "This tab could not load trade reminders. Check activity before submitting again.";
  } else if (state.tradeStorageIssue === "clear") {
    message = "This tab could not clear saved trade reminders. They may return on reload.";
  } else if (state.tradeStorageIssue === "save") {
    const pending = session?.receipts.filter((receipt) => !receipt.outcome) || [];
    if (pending.length) {
      const count = pending.filter((receipt) => receipt.hash).length;
      let instructions = "Note the action and time before reloading.";
      if (session.dispatching) instructions = "Keep this tab open until the response arrives.";
      else if (count === pending.length) instructions = `Copy the ${count > 1 ? "hashes" : "hash"} before reloading.`;
      else if (count) instructions = "Copy any hashes and note the other actions before reloading.";
      message = `This tab could not save pending trades. ${instructions}`;
    }
  }
  if (tradeStorageWarning.textContent !== message) {
    tradeStorageWarning.textContent = message;
    tradeStorageWarning.hidden = !message;
  }
}

function renderTradePreview() {
  tradePreview.textContent = JSON.stringify(buildTradePreview(), null, 2);
  const error = tradeValidationError();
  tradeSubmit.disabled = Boolean(error || state.tradeSessions.get(tradeScope())?.busy);
  tradeSubmit.title = error || "";
  if (tradeValidation.textContent !== (error || "")) {
    tradeValidation.hidden = !error;
    tradeValidation.textContent = error || "";
  }
}

function appendContributionReference(card, receipt) {
  if (!receipt.contribution || (receipt.outcome && receipt.outcome.kind !== "Applied")) return;
  const { sale, allocation } = receipt.contribution;
  const reference = document.createElement("div");
  reference.className = "contribution-reference";
  const saleName = document.createElement("bdi");
  saleName.textContent = sale;
  const id = document.createElement("code");
  id.dir = "auto";
  id.textContent = allocation;
  const copy = document.createElement("button");
  copy.type = "button";
  copy.textContent = "Copy allocation ID";
  const feedback = document.createElement("span");
  feedback.setAttribute("role", "status");
  copy.addEventListener("click", async () => {
    try {
      await navigator.clipboard.writeText(allocation);
      feedback.textContent = "Allocation ID copied.";
    } catch {
      feedback.textContent = "Select the allocation ID above to copy it manually.";
    }
  });
  reference.append("Allocation ID for ", saleName, id, copy, feedback);
  card.append(reference);
}

function renderTradeResult() {
  renderTradePreview();
  const session = state.tradeSessions.get(tradeScope());
  renderTradeStorageWarning(session);
  const receipts = session?.receipts || [];
  const latest = receipts.at(-1);
  // During confirmation and the final workspace check, no new call has
  // been sent. An earlier outcome belongs in history, not the live banner.
  const reviewing = session?.busy && !session.dispatching && !session.checking;
  const current = reviewing || (latest?.outcome && session.notice) ? null : latest;
  earlierTrades.replaceChildren();
  earlierTrades.hidden = receipts.length <= (current ? 1 : 0);
  if (!earlierTrades.hidden) {
    const heading = document.createElement("h3");
    heading.className = "eyebrow small";
    heading.textContent = "Earlier transactions";
    earlierTrades.append(heading);
  }
  if (!current) {
    const fallback = reviewing ? "Reviewing trade…" : "No trade receipt to display.";
    setBanner(tradeResult, session?.notice || fallback, session?.tone || "muted");
  }
  for (const receipt of receipts) {
    const card = receipt === current ? tradeResult : document.createElement("div");
    if (card !== tradeResult) earlierTrades.append(card);
    const { hash, label, attempted, outcome } = receipt;
    const notice = receipt === current ? session.notice : "";
    if (!hash) {
      if (session.dispatching === receipt) {
        setBanner(card, `Submitting ${label}…`, "muted");
        continue;
      }
      const message = `${label} submission unconfirmed (${formatTimestamp(receipt.startedAtMs)}). No verified hash received. Check activity before sending again.`;
      setBanner(card, [notice, message].filter(Boolean).join(" "), "warning");
      appendContributionReference(card, receipt);
      const dismiss = document.createElement("button");
      dismiss.type = "button";
      dismiss.textContent = "Dismiss after checking activity";
      dismiss.disabled = session.busy;
      dismiss.addEventListener("click", () => {
        session.receipts = session.receipts.filter((item) => item !== receipt);
        session.notice = "Warning dismissed. No transaction was cancelled.";
        persistPendingTrades();
        renderTradeResult();
      });
      card.append(dismiss);
      continue;
    }
    const pending = attempted || receipt.restored ? "submission unconfirmed" : "submitted";
    const statusHint = !state.catalogReady ? "Refresh the deployment catalog before checking status."
      : session.checking?.receipt === receipt ? "Checking global status…" : "Check status before sending again.";
    const summary = outcome?.kind === "Applied" ? `${label} applied in committed block ${outcome.blockHeight}.`
      : outcome ? `${label} ${outcome.kind.toLowerCase()}.`
      : `${label} ${pending}. ${statusHint}`;
    const tone = outcome?.kind === "Applied" ? "success" : outcome ? "error" : "warning";
    setBanner(card, [notice, receipt.note, receipt.restored && "Restored hash.", summary].filter(Boolean).join(" "), tone);
    const code = document.createElement("code");
    code.textContent = hash;
    card.append(code);
    appendContributionReference(card, receipt);
    if (!outcome) {
      const check = document.createElement("button");
      check.type = "button";
      check.textContent = "Check status";
      check.disabled = session.busy || !state.catalogReady;
      check.addEventListener("click", () => checkTradeStatus(session, receipt, false));
      card.append(check);
    }
  }
}

function cancelTradeStatusChecks() {
  for (const session of state.tradeSessions.values()) session.checking?.controller.abort();
}

function waitForNextStatusCheck(signal) {
  return new Promise((resolve) => {
    const finish = () => {
      window.clearTimeout(timer);
      signal.removeEventListener("abort", finish);
      resolve();
    };
    const timer = window.setTimeout(finish, DEFAULT_TRANSACTION_POLL_INTERVAL_MS);
    signal.addEventListener("abort", finish, { once: true });
  });
}

async function checkTradeStatus(session, receipt, poll) {
  const { scope } = session;
  if (!state.catalogReady || !receipt.hash || receipt.outcome || session.checking || !session.receipts.includes(receipt)
      || scope !== tradeScope() || state.tradeSessions.get(scope) !== session) return;
  const environment = state.currentEnvironment.name;
  const controller = new AbortController();
  const { signal } = controller;
  // Bound the whole read, including a stalled response body. The signed call
  // has already left the browser and must never be cancelled or retried here.
  const timer = window.setTimeout(() => {
    controller.abort(new DOMException("Status check timed out.", "TimeoutError"));
  }, DEFAULT_TRANSACTION_POLL_TIMEOUT_MS);
  session.busy = true;
  session.checking = { receipt, controller };
  receipt.note = "";
  session.notice = "";
  renderTradeResult();
  try {
    while (state.catalogReady && state.tradeSessions.get(scope) === session && tradeScope() === scope) {
      signal.throwIfAborted();
      const outcome = await fetchTransactionStatus(environment, receipt.hash, signal);
      signal.throwIfAborted();
      if (!state.catalogReady || state.tradeSessions.get(scope) !== session || tradeScope() !== scope) return;
      if (outcome) {
        receipt.outcome = outcome;
        persistPendingTrades();
        if (outcome.kind === "Applied") void refreshWorkspace({ reloadCatalog: false });
        return;
      }
      if (!poll) {
        receipt.note = "Still awaiting confirmation.";
        return;
      }
      await waitForNextStatusCheck(signal);
    }
  } catch {
    if (!signal.aborted) receipt.note = "Status unavailable.";
    else if (signal.reason?.name === "TimeoutError") receipt.note = "Status check timed out.";
  } finally {
    window.clearTimeout(timer);
    session.checking = null;
    session.busy = false;
    if (tradeScope() === scope) renderTradeResult();
  }
}

function pendingTradeWarning(receipts) {
  const pending = receipts.filter((receipt) => !receipt.outcome);
  if (!pending.length) return "";
  return [
    pending.length === 1 ? "An earlier trade is still unconfirmed." : `${pending.length} earlier trades are still unconfirmed.`,
    ...pending.map(({ label, hash, startedAtMs, contribution }) => {
      const action = contribution ? `${label} · Sale ${contribution.sale} · Allocation ${contribution.allocation}` : label;
      return hash ? `${action} · ${hash}` : `${action} submission has no verified hash (${formatTimestamp(startedAtMs)}).`;
    }),
    "Check status or activity before sending again.",
  ].join("\n");
}

async function submitTrade() {
  const scope = tradeScope();
  const session = state.tradeSessions.get(scope) || { scope, receipts: [] };
  if (session.busy) return;
  state.tradeSessions.set(scope, session);
  session.busy = true;
  session.notice = "";
  session.tone = "muted";
  const action = currentActionDefinition();
  const drafts = state.tradeDrafts;
  let restoreFocus = false;
  const isCurrent = () => tradeScope() === scope && state.tradeSessions.get(scope) === session
    && currentActionDefinition() === action && state.tradeDrafts === drafts;
  try {
    renderTradeResult();
    if (action?.key === "hook_twamm") await refreshTwammStartSlot();
    if (!isCurrent()) return;
    const validationError = tradeValidationError();
    if (validationError) {
      session.notice = validationError;
      session.tone = "error";
      return;
    }
    const requestPayload = buildTradePreview();
    const reviewedAssets = JSON.stringify(state.workspace.assets);
    const stillCurrent = () => isCurrent() && JSON.stringify(state.workspace?.assets) === reviewedAssets
      && JSON.stringify(buildTradePreview()) === JSON.stringify(requestPayload);
    let terms;
    const verifyTerms = async () => {
      try {
        const fresh = await action.reviewTerms(requestPayload);
        const payout = action.reviewTerms === launchpadAllocationTerms;
        if (terms && (payout ? payoutChanged(terms, fresh) : JSON.stringify(terms) !== JSON.stringify(fresh))) {
          throw new Error(payout
            ? "The allocation changed. Review it again."
            : "The sale terms changed. Review them again.");
        }
        if (!stillCurrent() || tradeValidationError()) throw new Error("The trade changed. Review it again.");
        terms = fresh;
        return true;
      } catch (error) {
        const reason = error.name === "TimeoutError" ? "Launchpad verification timed out. Review again." : error.message;
        session.notice = `No signed call was sent. ${reason}`;
        session.tone = "warning";
        return false;
      }
    };
    if (action.reviewTerms && !await verifyTerms()) return;
    const label = action.label;
    const confirmed = await confirmSignedMutation({
      environment: requestPayload.environment,
      authority: requestPayload.authority,
      contract: selectedTradeModule()?.contractKey || "Selected product",
      contractAddress: requestPayload.contract_address,
      action: label,
      entrypoint: requestPayload.entrypoint,
      gasLimit: requestPayload.gas_limit === "auto" ? "Automatic (up to 50,000,000)" : requestPayload.gas_limit,
      payload: requestPayload.payload,
      terms: terms?.rows ?? terms,
      warningText: pendingTradeWarning(session.receipts),
    });
    if (!confirmed) {
      restoreFocus = true;
      session.notice = "Cancelled before submission. No signed call was sent.";
      return;
    }
    // A live update may have started while the confirmation dialog was open.
    // Recheck the reviewed slot, never silently advance it after approval.
    await state.workspaceRefresh;
    if (action.key === "hook_twamm" && isCurrent()) await refreshChainHeight();
    if (terms && stillCurrent() && !await verifyTerms()) return;
    const validation = tradeValidationError();
    if (!stillCurrent() || validation) {
      session.notice = validation || "The trade changed. Review it again before submitting.";
      session.tone = "warning";
      return;
    }

    const receipt = { label, startedAtMs: Date.now() };
    if (requestPayload.entrypoint === "contribute_recorded") {
      const { sale, allocation } = requestPayload.payload;
      // Keep the exact submitted ID in memory even if the response is lost.
      receipt.contribution = { sale, allocation };
    }
    session.dispatching = receipt;
    session.receipts.push(receipt);
    persistPendingTrades();
    renderTradeResult();
    let hash;
    let attempted = false;
    try {
      const result = await fetchProxyPost("/api/call", requestPayload);
      if (result?.ok !== true || result.incomplete || result.submitted !== true) {
        const error = new Error("Submission unconfirmed.");
        error.attemptedTxHash = result?.attempted_tx_hash;
        throw error;
      }
      hash = requireCurrentTransactionHash(result);
    } catch (error) {
      if (error.beforeSubmission) {
        session.receipts = session.receipts.filter((item) => item !== receipt);
        session.notice = `${label} stopped before submission. ${error.message}`;
        session.tone = "error";
        persistPendingTrades();
        return;
      }
      hash = error.attemptedTxHash;
      if (typeof hash !== "string" || !TRANSACTION_HASH.test(hash)) {
        return;
      }
      attempted = true;
    } finally {
      session.dispatching = null;
    }
    if (state.tradeSessions.get(scope) !== session) return;
    // Only replace completed receipts once a new transaction hash arrives.
    session.receipts = session.receipts.filter((entry) => !entry.outcome && entry.hash !== hash);
    receipt.hash = hash;
    receipt.attempted = attempted;
    session.notice = "";
    persistPendingTrades();
    await checkTradeStatus(session, receipt, true);
  } finally {
    session.busy = false;
    if (tradeScope() === scope) renderTradeResult();
    if (restoreFocus && isCurrent()) {
      tradeSubmit.focus({ preventScroll: true });
    }
  }
}

function attachEventListeners() {
  refreshWorkspaceButton.addEventListener("click", () => {
    refreshWorkspace({ reloadCatalog: true });
  });

  clearTraderStateButton.addEventListener("click", () => {
    clearTraderState();
  });

  environmentSelect.addEventListener("change", () => {
    applyEnvironment(environmentSelect.value);
    refreshWorkspace({ reloadCatalog: false });
  });

  authorityInput.addEventListener("input", () => {
    state.refreshToken += 1;
    synchronizeWorkspaceIdentity();
    rememberAuthority();
    renderWorkspace();
    syncTradeControls();
    ensureLiveFollow();
  });

  authorityInput.addEventListener("change", () => {
    rememberAuthority();
    refreshWorkspace({ reloadCatalog: false });
  });

  tradeGasLimitInput.addEventListener("input", renderTradePreview);

  liveToggle.addEventListener("click", () => {
    state.liveModeEnabled = !state.liveModeEnabled;
    saveStorage(STORAGE_KEYS.liveModeEnabled, state.liveModeEnabled);
    if (!state.liveModeEnabled) {
      stopLiveInfrastructure();
      state.liveConnectionState = "paused";
      renderLiveStatus();
      return;
    }
    ensureLiveFollow();
  });

  window.addEventListener("beforeunload", () => {
    stopLiveInfrastructure();
  });

  tradeSubmit.addEventListener("click", submitTrade);
  attachChartListeners();
}

async function init() {
  loadPendingTrades();
  tradeGasLimitInput.value = String(DEFAULT_GAS_LIMIT);
  attachEventListeners();
  renderLiveStatus();
  renderWorkspace();
  await refreshWorkspace({ reloadCatalog: true });
}

void init();
