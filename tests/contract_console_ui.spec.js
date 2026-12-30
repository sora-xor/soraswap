const fs = require("node:fs");
const path = require("node:path");
const { test, expect } = require("@playwright/test");

const LOCAL_BRIDGE_ADDRESS = "irohac1localbridge000000000000000000000000000000000000";
const TESTNET_BRIDGE_ADDRESS = "irohac1testnetbridge000000000000000000000000000000000";
const PRODUCTION_BRIDGE_ADDRESS = "irohac1qyqqqqqqqqqqqq8y2pcrtkxvkrn5nt74kjjkjcst6kc56qcqa2dqp";
const CALL_TX_HASH = "c0".repeat(32);
const LOOKUP_MESSAGE_ID = "ab".repeat(32);
const RECENT_REQUESTS_KEY = "soraswap.contractConsole.recentRequests.v1";
const TRANSACTION_STATUSES_KEY = "soraswap.contractConsole.transactionStatuses.v1";
const BRIDGE_BOOKMARKS_KEY = "soraswap.contractConsole.bridgeBookmarks.v1";
const PROOF_LOOKUPS_KEY = "soraswap.contractConsole.proofLookups.v1";
const TAIRA_CHAIN_ID = "fc56984b-2be7-431d-840e-21514d1883f0";
const TAIRA_XOR_ASSET_DEFINITION_ID = "6TEAJqbb8oEPmLncoNiMRbLEK6tw";

function bridgeEntrypoints() {
  return [
    {
      name: "listing_config",
      kind: "View",
      permission: "",
      params: [],
      return_type: "ListingConfig",
    },
    {
      name: "mirror_asset",
      kind: "View",
      permission: "",
      params: [
        { name: "asset_key", type_name: "Name" },
      ],
      return_type: "MirrorAsset",
    },
    {
      name: "mirror_route",
      kind: "View",
      permission: "",
      params: [
        { name: "route", type_name: "Name" },
      ],
      return_type: "MirrorRoute",
    },
    {
      name: "register_bridge_asset",
      kind: "Kotoage",
      permission: "AssetOps",
      params: [
        { name: "asset_key", type_name: "Name" },
        { name: "asset", type_name: "AssetDefinitionId" },
        { name: "home_domain", type_name: "int" },
        { name: "decimals", type_name: "int" },
      ],
      return_type: "Unit",
    },
    {
      name: "bind_asset_vault",
      kind: "Kotoage",
      permission: "Entry",
      params: [
        { name: "asset_key", type_name: "Name" },
        { name: "vault_account", type_name: "AccountId" },
      ],
      return_type: "Unit",
    },
    {
      name: "activate_route",
      kind: "Kotoage",
      permission: "Entry",
      params: [
        { name: "route", type_name: "Name" },
        { name: "asset_key", type_name: "Name" },
        { name: "remote_domain", type_name: "int" },
      ],
      return_type: "Unit",
    },
    {
      name: "activate_route_governed",
      kind: "Kotoage",
      permission: "Entry",
      params: [
        { name: "message_id", type_name: "Name" },
        { name: "route", type_name: "Name" },
        { name: "asset_key", type_name: "Name" },
        { name: "remote_domain", type_name: "int" },
      ],
      return_type: "Unit",
    },
    {
      name: "pause_route",
      kind: "Kotoage",
      permission: "Entry",
      params: [
        { name: "route", type_name: "Name" },
      ],
      return_type: "Unit",
    },
    {
      name: "resume_route",
      kind: "Kotoage",
      permission: "Entry",
      params: [
        { name: "route", type_name: "Name" },
      ],
      return_type: "Unit",
    },
    {
      name: "lock_to_remote",
      kind: "Kotoage",
      permission: "AssetOps",
      params: [
        { name: "route", type_name: "Name" },
        { name: "transfer", type_name: "Name" },
        { name: "recipient", type_name: "Name" },
        { name: "amount", type_name: "quantity" },
      ],
      return_type: "int",
    },
    {
      name: "finalize_inbound",
      kind: "Kotoage",
      permission: "AssetOps",
      params: [
        { name: "route", type_name: "Name" },
        { name: "message_id", type_name: "Name" },
        { name: "recipient", type_name: "AccountId" },
        { name: "amount", type_name: "quantity" },
      ],
      return_type: "Unit",
    },
  ];
}

function makeBridgeContract(address, manifestPath) {
  return {
    contract_key: "bridge.sccp_bridge",
    contract_address: address,
    dataspace_alias: "universal",
    dataspace_id: "0",
    deploy_nonce: 7,
    verification: "verified",
    contract_source: "contracts/bridge/sccp_bridge.ko",
    manifest_path: manifestPath,
    entrypoints: bridgeEntrypoints(),
  };
}

function createCatalog() {
  return {
    repo_name: "soraswap",
    repo_root: "soraswap",
    environments: [
      {
        name: "local",
        torii_url: "http://127.0.0.1:8080",
        torii_url_source: "deployment",
        mutation_policy: { allowed: true },
        chain_fingerprint: {
          chain: "local-fingerprint",
        },
        signer: {
          configured: true,
          source: "auto:tmp/iroha-localnet/client.toml",
          call_enabled: true,
          authority: "i105localbridgeoperator@universal",
          warnings: [],
        },
        contracts: [
          makeBridgeContract(LOCAL_BRIDGE_ADDRESS, "artifacts/local/bridge.sccp_bridge.manifest.json"),
          {
            contract_key: "n3x",
            contract_address: "irohac1localn3x000000000000000000000000000000000000000",
            dataspace_alias: "universal",
            dataspace_id: "0",
            deploy_nonce: 3,
            verification: "verified",
            contract_source: "contracts/n3x/n3x.ko",
            manifest_path: "artifacts/local/n3x.manifest.json",
            entrypoints: [
              {
                name: "quote_redeem",
                kind: "View",
                permission: "",
                params: [
                  { name: "shares", type_name: "u64" },
                ],
                return_type: "RedeemQuote",
              },
            ],
          },
        ],
      },
      {
        name: "testnet",
        torii_url: "https://taira.sora.org",
        torii_url_source: "deployment",
        chain_fingerprint: {
          chain: "taira-public-fingerprint",
        },
        signer: {
          configured: true,
          source: "cli:taira.client.toml",
          call_enabled: true,
          authority: "i105testnetbridgeoperator@universal",
          warnings: [],
        },
        contracts: [
          makeBridgeContract(TESTNET_BRIDGE_ADDRESS, "artifacts/testnet/bridge.sccp_bridge.manifest.json"),
        ],
      },
      {
        name: "production",
        torii_url: "https://production.example.invalid",
        torii_url_source: "deployment",
        chain_fingerprint: {
          chain: "production-public-fingerprint",
        },
        signer: {
          configured: true,
          source: "cli:production.client.toml",
          call_enabled: true,
          authority: "i105productionbridgeoperator@universal",
          warnings: [],
        },
        contracts: [
          makeBridgeContract(PRODUCTION_BRIDGE_ADDRESS, "artifacts/production/bridge.sccp_bridge.manifest.json"),
        ],
      },
    ],
  };
}

function createAdversarialCatalog() {
  const catalog = createCatalog();
  const longToken = "x".repeat(420);
  catalog.repo_name = `soraswap-${longToken}`;
  catalog.repo_root = `soraswap-${longToken}`;
  const local = catalog.environments[0];
  local.name = `local-${longToken}`;
  local.torii_url = `https://${longToken}.example.invalid/${longToken}`;
  local.chain_fingerprint.chain = `chain-${longToken}`;
  local.signer.source = `cli:${longToken}.client.toml`;
  local.signer.authority = `i105${longToken}@universal`;
  local.signer.warnings = [`warning-${longToken}`];
  local.mutation_policy = {
    allowed: true,
    name: `policy-${longToken}`,
  };
  local.contracts[0] = {
    ...local.contracts[0],
    contract_address: `irohac1${longToken}`,
    contract_source: `contracts/bridge/${longToken}/sccp_bridge.ko`,
    manifest_path: `artifacts/local/${longToken}/bridge.sccp_bridge.manifest.json`,
  };
  return catalog;
}

function capabilitiesByEnvironment() {
  const capabilities = {
    ok: true,
    upstream_status: 200,
    response_json: {
      committed_height: 42,
      light_client_profiles: [],
      limits: { recent_messages: 50, outbound_page: 256, controls_page: 64, rotations_page: 16 },
    },
  };
  return {
    local: structuredClone(capabilities),
    testnet: structuredClone(capabilities),
    production: structuredClone(capabilities),
  };
}

function registriesByEnvironment() {
  function registry(routes) {
    return {ok: true, upstream_status: 200, response_json: Object.entries(routes).map(([network, route_id]) => ({
      network: { network, profile: null }, route_id,
      revisions: { "1": { activation: { activation: "bidirectional", detail: null } } },
    }))};
  }
  return {
    local: registry({
      ethereum_mainnet: "taira_eth_xor", bsc_mainnet: "taira_bsc_xor",
      ton_mainnet: "taira_ton_xor", ton_testnet: "taira_ton_testnet_xor",
    }),
    testnet: registry({ ethereum_mainnet: "taira_eth_xor" }),
    production: registry({ ethereum_mainnet: "taira_eth_xor" }),
  };
}

function historyByEnvironment() {
  return {
    local: {
      ok: true,
      available: true,
      supported: true,
      upstream_status: 200,
      response_json: {
        items: [
          {
            hash: "11".repeat(32),
            status: "Committed",
          },
        ],
      },
    },
    testnet: {
      ok: false,
      available: false,
      supported: false,
      upstream_status: 503,
      error_code: "tx_history_auth_unavailable",
      unsupported_reason: "tx_history_auth_unavailable",
      response_json: {
        error: "tx_history_auth_unavailable",
      },
    },
    production: {
      ok: true,
      available: true,
      supported: true,
      upstream_status: 200,
      response_json: {
        items: [
          {
            hash: "22".repeat(32),
            status: "Queued",
          },
        ],
      },
    },
  };
}

function proofBundle(messageId) {
  return {ok: true, upstream_status: 200, response_json: {
    message_id: Array.from(Buffer.from(messageId, "hex")), payload: "AQ==", deadline_ms: 42000,
    leaf_index: 0, path: [], block: {height: 2}, certificate: {height: 2},
  }};
}

function bridgeSnapshot(body, remoteDomain = "1") {
  const address = {
    local: LOCAL_BRIDGE_ADDRESS,
    testnet: TESTNET_BRIDGE_ADDRESS,
    production: PRODUCTION_BRIDGE_ADDRESS,
  }[body.environment];
  const routeView = (entrypoint, result) => ({
    entrypoint, payload: { route: body.route }, ok: true, upstream_status: 200,
    response_json: {
      ok: true, contract_address: address, dataspace: "universal",
      code_hash_hex: "1".repeat(64), abi_hash_hex: "2".repeat(64), entrypoint, result,
    },
  });
  return {
    ok: true,
    contract: { contract_address: address },
    requested_keys: {
      asset_key: body.asset_key || "",
      route: body.route || "",
      transfer: body.transfer || "",
      message_id: body.message_id || "",
    },
    views: body.route ? [
      routeView("mirror_route", ["1", remoteDomain, "1", "1"]),
      routeView("route_config", ["xor", remoteDomain, "6TEAJqbb8oEPmLncoNiMRbLEK6tw", body.authority]),
      routeView("route_provenance", ["0", body.route]),
    ] : [],
  };
}

function createApiState(overrides = {}) {
  return {
    bridgeInspects: [],
    requests: [],
    statusLookups: [],
    ...overrides,
  };
}

async function fulfillJson(route, body, status = 200) {
  await route.fulfill({
    status,
    contentType: "application/json",
    body: JSON.stringify(body),
  });
}

async function installApiMocks(page, apiState, overrides = {}) {
  const catalog = overrides.catalog || createCatalog();
  const capabilityMap = overrides.capabilityMap || capabilitiesByEnvironment();
  const registryMap = overrides.registryMap || registriesByEnvironment();
  const historyMap = overrides.historyMap || historyByEnvironment();

  await page.route("**/api/**", async (route) => {
    const request = route.request();
    const url = new URL(request.url());
    const path = url.pathname;
    const environment = url.searchParams.get("environment");

    if (path === "/api/catalog") {
      await fulfillJson(route, catalog);
      return;
    }

    if (path === "/api/transactions/history") {
      await fulfillJson(route, historyMap[environment] || historyMap.local);
      return;
    }

    if (path.startsWith("/api/assets/definitions/")) {
      const selector = decodeURIComponent(path.slice("/api/assets/definitions/".length));
      const assetResponse = typeof overrides.assetDefinitionResponseFactory === "function"
        ? overrides.assetDefinitionResponseFactory({ selector, environment })
        : {
          ok: true,
          upstream_status: 200,
          response_json: {
            id: TAIRA_XOR_ASSET_DEFINITION_ID,
            alias: selector,
            spec: { scale: 9 },
            alias_binding: {
              alias: selector,
              status: "permanent",
              bound_at_ms: 1,
            },
          },
        };
      await fulfillJson(route, assetResponse, assetResponse.ok === true ? 200 : 502);
      return;
    }

    if (path === "/api/sccp/capabilities") {
      await fulfillJson(route, capabilityMap[environment] || capabilityMap.local);
      return;
    }

    if (path === "/api/sccp/registry") {
      await fulfillJson(route, registryMap[environment] || registryMap.local);
      return;
    }

    if (/^\/api\/sccp\/messages\/[0-9a-f]{64}\/proof$/.test(path)) {
      const messageId = path.split("/").at(-2);
      await fulfillJson(route, proofBundle(messageId));
      return;
    }

    if (/^\/api\/sccp\/messages\/[0-9a-f]{64}$/.test(path)) {
      const messageId = path.split("/").pop();
      const direction = overrides.messageDirection || "outbound";
      const detail = { message_id: Array.from(Buffer.from(messageId, "hex")) };
      if (direction === "outbound") {
        detail.state = overrides.outboundState || { state: "recorded", detail: { deadline_ms: 42000, provable: true } };
      }
      await fulfillJson(route, {
        ok: true,
        upstream_status: 200,
        response_json: { direction, detail },
      });
      return;
    }

    if (path === "/api/pipeline/transactions/status") {
      const hash = url.searchParams.get("hash");
      const scope = url.searchParams.get("scope");
      apiState.statusLookups.push({ environment, hash, scope });
      if (typeof overrides.statusResponseFactory === "function") {
        await fulfillJson(route, overrides.statusResponseFactory({
          environment,
          hash,
          attempt: apiState.statusLookups.length,
        }));
        return;
      }
      await fulfillJson(route, {
        ok: true,
        upstream_status: 200,
        status_kind: "Applied",
        status_scope: scope,
        status_resolved_from: "state",
        status_block_height: 91,
        response_json: {
          hash,
          status: { kind: "Applied", block_height: 91 },
          scope,
          resolved_from: "state",
        },
      });
      return;
    }

    if (path === "/api/bridge/inspect" && request.method() === "POST") {
      const body = JSON.parse(request.postData() || "{}");
      apiState.bridgeInspects.push(body);
      const bridgeInspectResponse = typeof overrides.bridgeInspectResponseFactory === "function"
        ? overrides.bridgeInspectResponseFactory({ body, attempt: apiState.bridgeInspects.length })
        : bridgeSnapshot(body);
      await fulfillJson(route, bridgeInspectResponse, bridgeInspectResponse.ok === true ? 200 : 502);
      return;
    }

    if (path === "/api/call" && request.method() === "POST") {
      const body = JSON.parse(request.postData() || "{}");
      apiState.requests.push({
        path,
        body,
      });
      await fulfillJson(route, {
        ok: true,
        upstream_status: 200,
        submitted: true,
        tx_hash_hex: CALL_TX_HASH,
        status_kind: "Queued",
        response_json: {
          accepted: true,
        },
      });
      return;
    }

    if (path === "/api/view") {
      await fulfillJson(route, {
        ok: true,
        upstream_status: 200,
        response_json: {},
      });
      return;
    }

    await fulfillJson(route, {
      ok: false,
      error: `unhandled mock route: ${path}`,
    }, 404);
  });
}

async function bootConsole(page, overrides = {}) {
  const apiState = createApiState(overrides.apiState);
  const catalog = overrides.catalog || createCatalog();
  await installApiMocks(page, apiState, { ...overrides, catalog });
  await page.goto("/");
  await expect(page.locator("#request-status")).toContainText(`Loaded ${catalog.environments.length} environment(s)`);
  return apiState;
}

async function readLocalStorageJson(page, key) {
  return page.evaluate((storageKey) => {
    const raw = window.localStorage.getItem(storageKey);
    return raw ? JSON.parse(raw) : null;
  }, key);
}

function prettyJsonForTest(value) {
  return JSON.stringify(value, null, 2);
}

async function expectNoHorizontalOverflow(page) {
  const dimensions = await page.evaluate(() => ({
    viewportWidth: document.documentElement.clientWidth,
    scrollWidth: document.documentElement.scrollWidth,
  }));
  expect(dimensions.scrollWidth).toBeLessThanOrEqual(dimensions.viewportWidth + 1);
}

async function confirmSignedCall(page) {
  const dialog = page.locator("#signed-confirmation-dialog");
  await expect(dialog).toBeVisible();
  await expect(dialog).toContainText("Confirm Call");
  await expect(dialog).toContainText("Confirm signed call");
  await dialog.getByRole("button", { name: "Confirm signed call" }).click();
  await expect(dialog).toBeHidden();
}

test("loads catalog, SCCP discovery, and environment-specific history state", async ({ page }) => {
  await bootConsole(page);

  await expect(page.locator("h1")).toHaveText("Bridge Operator Console");
  await expect(page.locator("#environment-select option")).toHaveCount(3);
  await expect(page.locator("#environment-summary")).toContainText("Torii: http://127.0.0.1:8080 (deployment)");
  await expect(page.locator("#environment-summary")).toContainText("Signer: configured (auto:tmp/iroha-localnet/client.toml)");
  await expect(page.locator("#contract-dataspace-display")).toHaveText("universal (0)");
  await expect(page.locator("#bridge-summary")).toContainText(`Bridge: ${LOCAL_BRIDGE_ADDRESS}`);
  await expect(page.locator("#proof-status-summary")).toContainText("Loaded SCCP V1 discovery for local: 4 governed routes, 4 retained route revisions.");
  await expect(page.locator("#sccp-counterparty-list")).toContainText("ethereum_mainnet");
  await expect(page.locator("#sccp-counterparty-list")).toContainText("Codec: evm_hex");
  await expect(page.locator("#sccp-counterparty-list")).toContainText("ton_mainnet · domain 4");
  await expect(page.locator("#sccp-counterparty-list")).toContainText("ton_testnet · domain 6");

  await page.locator("#environment-select").selectOption("testnet");

  await expect(page.locator("#environment-summary")).toContainText("Torii: https://taira.sora.org (deployment)");
  await expect(page.locator("#proof-status-summary")).toContainText("Loaded SCCP V1 discovery for testnet: 1 governed routes, 1 retained route revisions.");
  await expect(page.locator("#transaction-summary")).toContainText("Remote history unavailable: tx_history_auth_unavailable");
  await expect(page.locator("#bridge-summary")).toContainText(`Bridge: ${TESTNET_BRIDGE_ADDRESS}`);

  await page.locator("#environment-select").selectOption("production");

  await expect(page.locator("#environment-summary")).toContainText("Torii: https://production.example.invalid (deployment)");
  await expect(page.locator("#environment-summary")).toContainText("Signer: configured (cli:production.client.toml)");
  await expect(page.locator("#proof-status-summary")).toContainText("Loaded SCCP V1 discovery for production: 1 governed routes, 1 retained route revisions.");
  await expect(page.locator("#bridge-summary")).toContainText(`Bridge: ${PRODUCTION_BRIDGE_ADDRESS}`);
});

test("keeps the contract console viewport-safe on mobile", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await bootConsole(page, { catalog: createAdversarialCatalog() });

  await expectNoHorizontalOverflow(page);
});

test("shows the outcome of a call beside the run button", async ({ page }) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.emulateMedia({ reducedMotion: "reduce" });
  await bootConsole(page);

  await page.locator("#entrypoint-select").selectOption("activate_route");
  await page.locator("#payload-input").fill('{"route":"taira_eth_xor","asset_key":"xor","remote_domain":"1"}');
  await page.locator("#run-request").click();
  await confirmSignedCall(page);
  await expect(page.locator("#request-status")).toHaveClass(/success/);

  await page.locator('.section-nav a[href="#workbench"]').click();
  for (const id of ["run-request", "request-status", "request-preview", "response-preview"]) {
    await expect(page.locator(`#${id}`)).toBeInViewport({ ratio: 1 });
  }
});

test("section links and built bridge requests land below the top bar", async ({ page }) => {
  for (const width of [1440, 1000, 390]) {
    await page.setViewportSize({ width, height: 844 });
    await bootConsole(page);
    const gap = (selector) => page.evaluate((target) => (
      document.querySelector(target).getBoundingClientRect().top
      - document.querySelector("#masthead").getBoundingClientRect().bottom
    ), selector);
    const landsBelowBar = async (selector) => {
      await expect.poll(async () => Math.abs(await gap(selector) - 16), `${selector} at ${width}px`).toBeLessThan(3);
    };

    for (const section of ["#tracker", "#bridge", "#proofs", "#workbench"]) {
      await page.locator(`.section-nav a[href="${section}"]`).click();
      await landsBelowBar(section);
    }

    await page.locator('[data-bridge-template="pause_route"]').click();
    await landsBelowBar("#invocation");
    await expect(page.locator("#entrypoint-select")).toHaveValue("pause_route");
  }
});

test("works without 3D and with motion off", async ({ page }) => {
  await page.addInitScript(() => {
    const getContext = HTMLCanvasElement.prototype.getContext;
    HTMLCanvasElement.prototype.getContext = function (type, ...options) {
      return type === "webgl2" ? null : getContext.call(this, type, ...options);
    };
  });
  await bootConsole(page);

  await expect(page.locator("html")).toHaveClass(/flat/);
  await expect(page.locator("canvas:visible")).toHaveCount(0);

  const motion = page.locator("#motion-toggle");
  await expect(motion).toHaveAttribute("aria-pressed", "true");
  await motion.click();
  await expect(motion).toHaveAttribute("aria-pressed", "false");
  await expect(page.locator("html")).toHaveClass(/still/);

  await page.locator("#entrypoint-select").selectOption("pause_route");
  await page.locator("#payload-input").fill('{"route":"taira_eth_xor"}');
  await page.locator("#run-request").click();
  await confirmSignedCall(page);
  await expect(page.locator("#request-status")).toHaveClass(/success/);
});

test("shares its 3D engine with the trader", async () => {
  for (const name of ["kit.js", "world.js"]) {
    const [own, trader] = ["contract_console", "trader"].map((folder) => (
      fs.readFileSync(path.join(__dirname, "..", "ui", folder, name), "utf8")
    ));
    expect(own, `ui/contract_console/${name} must match ui/trader/${name}`).toBe(trader);
  }
});

test("budgets the nested DLMM quote separately and honors explicit gas", async ({ page }) => {
  const catalog = createCatalog();
  catalog.environments[0].contracts.push({
    contract_key: "dlmm.dlmm_router",
    contract_address: "irohac1localrouter000000000000000000000000000000000000",
    contract_source: "contracts/dlmm/dlmm_router.ko",
    verification: "verified",
    entrypoints: [{
      name: "quote_direct",
      kind: "View",
      params: [
        { name: "amount_in", type_name: "quantity" },
        { name: "input_is_base", type_name: "int" },
        { name: "min_out", type_name: "quantity" },
      ],
      return_type: "quantity",
    }],
  });
  await bootConsole(page, { catalog });
  async function runView() {
    const pending = page.waitForRequest((request) => new URL(request.url()).pathname === "/api/view");
    await page.locator("#run-request").click();
    const request = await pending;
    await expect(page.locator("#request-status")).toContainText("Request succeeded");
    return request.postDataJSON();
  }
  await page.locator("#entrypoint-select").selectOption("listing_config");
  expect((await runView()).gas_limit).toBe(1_500_000);
  await page.locator("#contract-select").selectOption("dlmm.dlmm_router");
  await page.locator("#entrypoint-select").selectOption("quote_direct");
  const payload = { amount_in: "1500", input_is_base: "1", min_out: "1495" };
  await page.locator("#payload-input").fill(JSON.stringify(payload));
  expect(await runView()).toMatchObject({ entrypoint: "quote_direct", gas_limit: 50_000_000, payload });
  await page.locator("#gas-limit-input").fill("7500000");
  expect((await runView()).gas_limit).toBe(7_500_000);
});

test("confirms only generic signed calls and warns on ambiguous ABI defaults", async ({ page }) => {
  const apiState = await bootConsole(page);

  await page.locator("#entrypoint-select").selectOption("listing_config");
  await page.locator("#run-request").click();
  await expect(page.locator("#signed-confirmation-dialog")).toBeHidden();
  await expect(page.locator("#request-status")).toContainText("Request succeeded");

  await page.locator("#entrypoint-select").selectOption("register_bridge_asset");
  await page.locator("#template-payload").click();
  expect(JSON.parse(await page.locator("#payload-input").inputValue())).toEqual({
    asset_key: "",
    asset: "",
    home_domain: "0",
    decimals: "0",
  });
  await page.locator("#payload-input").fill(prettyJsonForTest({
    asset_key: "",
    asset: null,
    home_domain: "0",
    decimals: "0",
  }));
  await page.locator("#run-request").click();

  const dialog = page.locator("#signed-confirmation-dialog");
  await expect(dialog).toBeVisible();
  await expect(dialog).toContainText("blank strings");
  await expect(dialog).toContainText("null values");
  await expect(dialog).toContainText("zero numeric fields");
  await dialog.getByRole("button", { name: "Cancel", exact: true }).click();
  await expect(page.locator("#request-status")).toContainText("Cancelled before submission");
  expect(apiState.requests).toHaveLength(0);

  await page.locator("#run-request").click();
  await confirmSignedCall(page);
  await expect.poll(() => apiState.requests.length).toBe(1);
  expect(apiState.requests[0].path).toBe("/api/call");
  expect(apiState.requests[0].body.payload).toMatchObject({
    asset_key: "",
    asset: null,
    home_domain: "0",
    decimals: "0",
  });
});

test("disables calls on signer mismatch, invalid gas or missing policy without hiding read-only tools", async ({ page }) => {
  const catalog = createCatalog();
  const apiState = await bootConsole(page, { catalog });
  const authority = page.locator("#authority-input");
  const run = page.locator("#run-request");
  const summary = page.locator("#entrypoint-summary");
  await page.locator("#entrypoint-select").selectOption("pause_route");
  await expect(run).toBeEnabled();
  await authority.fill("other-account");
  await expect(run).toBeDisabled();
  await expect(summary).toContainText("match the configured signer");
  await authority.fill(catalog.environments[0].signer.authority);
  const gas = page.locator("#gas-limit-input");
  for (const bad of ["0", "1.1", "50000001"]) {
    await gas.fill(bad);
    await expect(run).toBeDisabled();
    await expect(summary).toContainText("Gas limit");
  }
  await gas.fill("");
  await expect(run).toBeEnabled();
  delete catalog.environments[0].mutation_policy;
  await page.locator("#refresh-catalog").click();
  await expect(summary).toContainText("mutations are disabled");
  await expect(run).toBeDisabled();
  await page.locator("#entrypoint-select").selectOption("listing_config");
  await expect(run).toBeEnabled();
  expect(apiState.requests).toHaveLength(0);
});

test("rejects stale console approval after a failed catalog read and allows retry after recovery", async ({ page }) => {
  const apiState = await bootConsole(page);
  const run = page.locator("#run-request");
  const status = page.locator("#request-status");
  await page.locator("#entrypoint-select").selectOption("pause_route");
  await page.locator("#payload-input").fill(JSON.stringify({ route: "test-route" }));
  await run.click();
  await expect(page.locator("#signed-confirmation-dialog")).toBeVisible();
  const failed = (route) => route.fulfill({ status: 502, json: createCatalog() });
  await page.route("**/api/catalog", failed);
  await page.evaluate(() => document.querySelector("#refresh-catalog").click());
  await expect(status).toContainText("Failed to refresh catalog");
  await confirmSignedCall(page);
  await expect(status).toContainText("The request changed");
  await expect(run).toBeDisabled();
  await expect(page.locator("#entrypoint-summary")).toContainText("Refresh the deployment catalog");
  expect(apiState.requests).toHaveLength(0);
  await page.unroute("**/api/catalog", failed);
  await page.locator("#refresh-catalog").click();
  await expect(status).toContainText("Loaded 3 environment(s)");
  await expect(run).toBeEnabled();
  await run.click();
  await confirmSignedCall(page);
  await expect(status).toContainText("Call applied");
  expect(apiState.requests).toHaveLength(1);
});

test("rejects malformed generic payloads before confirmation", async ({ page }) => {
  const apiState = await bootConsole(page);

  await page.locator("#entrypoint-select").selectOption("register_bridge_asset");
  await page.locator("#payload-input").fill("{ not valid json");
  await page.locator("#run-request").click();
  await expect(page.locator("#request-status")).toContainText("Payload JSON must be valid JSON");
  await expect(page.locator("#signed-confirmation-dialog")).toBeHidden();
  expect(apiState.requests).toHaveLength(0);

});

test("checks exact manifest numbers before displaying a signed call", async ({ page }) => {
  const catalog = createCatalog();
  const entrypoint = catalog.environments[0].contracts[0].entrypoints.find((item) => item.name === "lock_to_remote");
  entrypoint.params.push({ name: "rate", type_name: "decimal" });
  const apiState = await bootConsole(page, { catalog });
  const amount = "9007199254740993.0000000000000000000000000001";
  for (const [name, payload, field] of [
    ["lock_to_remote", `{"amount":${amount}}`, "amount"],
    ["lock_to_remote", '{"amount":"1.00"}', "amount"],
    ["lock_to_remote", '{"amount":"-1"}', "amount"],
    ["lock_to_remote", '{"rate":"-0"}', "rate"],
    ["register_bridge_asset", '{"home_domain":1}', "home_domain"],
    ["register_bridge_asset", '{"decimals":"09"}', "decimals"],
  ]) {
    await page.locator("#entrypoint-select").selectOption(name);
    await page.locator("#payload-input").fill(payload);
    await page.locator("#run-request").click();
    await expect(page.locator("#signed-confirmation-dialog")).toBeHidden();
    await expect(page.locator("#request-status")).toContainText(`payload.${field}`);
    await expect(page.locator("#request-status")).toContainText("exact canonical JSON string");
  }
  expect(apiState.requests).toHaveLength(0);
  const valid = { amount, rate: "-0.0000000000000000000000000001" };
  await page.locator("#entrypoint-select").selectOption("lock_to_remote");
  await page.locator("#payload-input").fill(JSON.stringify(valid));
  await page.locator("#run-request").click();
  await expect(page.locator("#confirmation-payload")).toContainText(amount);
  await confirmSignedCall(page);
  await expect.poll(() => apiState.requests.length).toBe(1);
  expect(apiState.requests[0].body.payload).toEqual(valid);
});

test("bounds manifest values by fractional digits and signed 512-bit mantissa", async ({ page }) => {
  const catalog = createCatalog();
  catalog.environments[0].contracts[0].entrypoints.push({
    name: "check_numbers", kind: "Kotoage",
    params: [
      { name: "units", type_name: "int" },
      { name: "amount", type_name: "quantity" },
      { name: "rate", type_name: "decimal" },
    ],
  });
  const apiState = await bootConsole(page, { catalog });
  const limit = 1n << 511n;
  const scaled = (mantissa) => String(mantissa).replace(/(\d{28})$/, ".$1");
  const valid = { units: String(limit - 1n), amount: scaled(limit - 1n), rate: scaled(-limit) };
  await page.locator("#entrypoint-select").selectOption("check_numbers");
  for (const [field, value, reason] of [
    ["units", String(limit), "512-bit"],
    ["units", String(-limit - 1n), "512-bit"],
    ["amount", scaled(limit), "512-bit"],
    ["rate", scaled(-limit - 1n), "512-bit"],
    ["amount", `0.${"0".repeat(28)}1`, "28 fractional digits"],
    ["rate", `-0.${"0".repeat(28)}1`, "28 fractional digits"],
  ]) {
    await page.locator("#payload-input").fill(JSON.stringify({ ...valid, [field]: value }));
    await page.locator("#run-request").click();
    await expect(page.locator("#signed-confirmation-dialog")).toBeHidden();
    await expect(page.locator("#request-status")).toContainText(`payload.${field}`);
    await expect(page.locator("#request-status")).toContainText(reason);
  }
  expect(apiState.requests).toHaveLength(0);
  await page.locator("#payload-input").fill(JSON.stringify(valid));
  await page.locator("#run-request").click();
  await confirmSignedCall(page);
  await expect.poll(() => apiState.requests.length).toBe(1);
  expect(apiState.requests[0].body.payload).toEqual(valid);
});

test("sanitizes sensitive fields in signed confirmation payloads", async ({ page }) => {
  const apiState = await bootConsole(page);

  await page.locator("#entrypoint-select").selectOption("register_bridge_asset");
  await page.locator("#payload-input").fill(prettyJsonForTest({
    asset_key: "xor",
    asset: "xor#universal",
    home_domain: "1",
    decimals: "18",
    private_key: "generic-secret-value",
    "private-key": "dash-secret-value",
    nested: {
      secret: "nested-secret-value",
      "private key": "space-secret-value",
      apiKey: "api-key-secret-value",
      authorization: "bearer-secret-value",
      password: "password-secret-value",
      visible: "safe-visible-value",
    },
  }));
  await page.locator("#run-request").click();
  await expect(page.locator("#signed-confirmation-dialog")).toBeVisible();
  await expect(page.locator("#confirmation-payload")).toContainText("safe-visible-value");
  await expect(page.locator("#confirmation-payload")).not.toContainText("generic-secret-value");
  await expect(page.locator("#confirmation-payload")).not.toContainText("dash-secret-value");
  await expect(page.locator("#confirmation-payload")).not.toContainText("space-secret-value");
  await expect(page.locator("#confirmation-payload")).not.toContainText("nested-secret-value");
  await expect(page.locator("#confirmation-payload")).not.toContainText("api-key-secret-value");
  await expect(page.locator("#confirmation-payload")).not.toContainText("bearer-secret-value");
  await expect(page.locator("#confirmation-payload")).not.toContainText("password-secret-value");
  await page.locator("#signed-confirmation-dialog").getByRole("button", { name: "Cancel", exact: true }).click();
  expect(apiState.requests).toHaveLength(0);

});

test("rejects a TON testnet registry record carrying the mainnet route", async ({ page }) => {
  const registryMap = registriesByEnvironment();
  await bootConsole(page, { registryMap });
  const preview = page.locator("#sccp-registry-preview");
  await expect(preview).toContainText("taira_ton_testnet_xor");
  const testnet = registryMap.local.response_json.find((entry) => entry.network.network === "ton_testnet");
  testnet.route_id = "taira_ton_xor";
  await page.locator("#refresh-sccp-discovery").click();
  await expect(page.locator("#proof-status-summary")).toContainText("Unexpected native SCCP registry");
  await expect(preview).toContainText("taira_ton_testnet_xor");
});

test("uses the native TON recipient codec for testnet domain 6", async ({ page }) => {
  await bootConsole(page);
  await expect(page.locator("#sccp-counterparty-list")).toContainText("ton_testnet");
  await page.locator("#bridge-action-select").selectOption("lock_to_remote");
  await page.locator("#bridge-route-input").fill("taira_ton_testnet_xor");
  await page.locator("#bridge-remote-domain-input").fill("6");
  await page.locator("#bridge-transfer-input").fill("xor_ton_0001");
  await page.locator("#bridge-amount-input").fill("1");
  const account = "ab".repeat(32);
  for (const recipient of [`-1:${account}`, `0:${"0".repeat(64)}`, `0x${account}`]) {
    await page.locator("#bridge-recipient-input").fill(recipient);
    await page.locator("#build-bridge-request").click();
    await expect(page.locator("#bridge-validation-summary")).toContainText("TON workchain 0");
  }
  await page.locator("#bridge-recipient-input").fill(`0:${account}`);
  await page.locator("#build-bridge-request").click();
  expect(JSON.parse(await page.locator("#payload-input").inputValue())).toMatchObject({
    route: "taira_ton_testnet_xor", recipient: `0:${account}`,
  });
});

test("uses the inspected TON domain for recipient validation and rejects conflicting input", async ({ page }) => {
  await bootConsole(page, { bridgeInspectResponseFactory: ({ body }) => bridgeSnapshot(body, "6") });
  await expect(page.locator("#sccp-counterparty-list")).toContainText("ton_testnet");
  await page.locator("#bridge-action-select").selectOption("lock_to_remote");
  await page.locator("#bridge-route-input").fill("inspected_lane");
  const domain = page.locator("#bridge-remote-domain-input");
  const summary = page.locator("#bridge-validation-summary");
  const build = page.locator("#build-bridge-request");
  await expect(domain).toHaveValue("0");
  await page.locator("#refresh-bridge-snapshot").click();
  await expect(summary).toContainText("ton_testnet / domain 6");

  await page.locator("#bridge-transfer-input").fill("outbound_1");
  await page.locator("#bridge-amount-input").fill("1");
  await page.locator("#bridge-recipient-input").fill(`0x${"ab".repeat(20)}`);
  await build.click();
  await expect(summary).toContainText("TON workchain 0");
  await domain.fill("1");
  await build.click();
  await expect(summary).toContainText("must match the inspected route domain 6");
  await domain.fill("0");
  const recipient = `0:${"ab".repeat(32)}`;
  await page.locator("#bridge-recipient-input").fill(recipient);
  await build.click();
  expect(JSON.parse(await page.locator("#payload-input").inputValue())).toMatchObject({
    route: "inspected_lane", recipient,
  });
  await page.locator("#bridge-route-input").fill("other_lane");
  await expect(summary).toContainText("Remote Domain is unknown");
});

test("rejects malformed or mismatched mirror_route views without replacing the last complete snapshot", async ({ page }) => {
  const mutations = [
    (view) => { view.response_json = ["1", "1", "1", "1"]; },
    (view) => { view.response_json.result[1] = 1; },
    (view) => { view.response_json.result[0] = "0"; },
    (view) => { view.payload.route = "other_lane"; },
    (view) => { view.response_json.contract_address = TESTNET_BRIDGE_ADDRESS; },
  ];
  let mutateView;
  await bootConsole(page, {
    bridgeInspectResponseFactory: ({ body }) => {
      const snapshot = bridgeSnapshot(body, "6");
      mutateView?.(snapshot.views[0]);
      return snapshot;
    },
  });
  await page.locator("#bridge-route-input").fill("inspected_lane");
  const refresh = page.locator("#refresh-bridge-snapshot");
  await refresh.click();
  await expect(page.locator("#bridge-summary")).toContainText("Bridge snapshot loaded");
  const preview = page.locator("#bridge-snapshot-preview");
  const snapshot = await preview.textContent();
  for (const mutation of mutations) {
    mutateView = mutation;
    await Promise.all([
      page.waitForResponse((response) => response.url().endsWith("/api/bridge/inspect")),
      refresh.click(),
    ]);
    await expect(page.locator("#bridge-summary")).toContainText("Expected a registered mirror_route result");
    await expect(preview).toHaveText(snapshot);
  }
});

test("validates codec-specific recipients and builds bridge requests from labeled fields", async ({ page }) => {
  await bootConsole(page);

  await page.locator("#bridge-action-select").selectOption("lock_to_remote");
  await page.locator("#bridge-route-input").fill("eth_lane");
  await page.locator("#bridge-remote-domain-input").fill("1");
  await page.locator("#build-bridge-request").click();

  await expect(page.locator("#bridge-validation-summary")).toContainText("Transfer Id is required for lock_to_remote.");
  await expect(page.locator("#bridge-validation-summary")).toContainText("Amount must be a canonical positive quantity string for lock_to_remote.");

  await page.locator("#bridge-transfer-input").fill("xor_eth_0001");
  await page.locator("#bridge-amount-input").fill("0.25");
  for (const recipient of ["not-an-evm-address", `0x${"0".repeat(40)}`]) {
    await page.locator("#bridge-recipient-input").fill(recipient);
    await page.locator("#build-bridge-request").click();
    await expect(page.locator("#bridge-validation-summary")).toContainText("nonzero 0x-prefixed 20-byte hex address");
  }

  await page.locator("#bridge-recipient-input").fill("0x1111111111111111111111111111111111111111");
  await page.locator("#build-bridge-request").click();

  await expect(page.locator("#bridge-summary")).toContainText("Built lock_to_remote from the bridge action form");
  await expect(page.locator("#contract-select")).toHaveValue("bridge.sccp_bridge");
  await expect(page.locator("#entrypoint-select")).toHaveValue("lock_to_remote");
  expect(JSON.parse(await page.locator("#payload-input").inputValue())).toEqual({
    route: "eth_lane",
    transfer: "xor_eth_0001",
    recipient: "0x1111111111111111111111111111111111111111",
    amount: "0.25",
  });

  await page.locator("#bridge-action-select").selectOption("register_bridge_asset");
  await page.locator("#bridge-asset-key-input").fill("xor");
  await page.locator("#bridge-asset-definition-input").fill("xor#universal");
  await page.locator("#bridge-home-domain-input").fill("0");
  await expect(page.locator("#bridge-decimals-input")).toHaveAttribute("readonly", "");
  await expect(page.locator("#bridge-decimals-input")).toHaveValue("9");
  await page.locator("#build-bridge-request").click();
  expect(JSON.parse(await page.locator("#payload-input").inputValue())).toEqual({
    asset_key: "xor",
    asset: "xor#universal",
    home_domain: "0",
    decimals: "9",
  });

  await page.locator("#bridge-action-select").selectOption("bind_asset_vault");
  await page.locator("#build-bridge-request").click();
  expect(JSON.parse(await page.locator("#payload-input").inputValue())).toEqual({
    asset_key: "xor",
    vault_account: "i105localbridgeoperator@universal",
  });

  await page.locator("#bridge-action-select").selectOption("activate_route");
  await page.locator("#build-bridge-request").click();
  expect(JSON.parse(await page.locator("#payload-input").inputValue())).toEqual({
    route: "eth_lane",
    asset_key: "xor",
    remote_domain: "1",
  });
});

test("resolves local XOR and rechecks the permanent binding when the catalog changes chain", async ({ page }) => {
  const catalog = createCatalog();
  const definition = {
    id: "fixture-xor",
    alias: "xor#universal",
    spec: { scale: 4 },
    alias_binding: { alias: "xor#universal", status: "permanent" },
  };
  await bootConsole(page, {
    catalog,
    assetDefinitionResponseFactory: () => ({ ok: true, upstream_status: 200, response_json: definition }),
  });
  await page.locator("#bridge-action-select").selectOption("register_bridge_asset");
  await page.locator("#bridge-asset-key-input").fill("xor");
  const selector = page.locator("#bridge-asset-definition-input");
  const build = page.locator("#build-bridge-request");
  await selector.fill("xor#universal");
  await expect(page.locator("#bridge-decimals-input")).toHaveValue("4");
  await build.click();
  await expect(page.locator("#payload-input")).toHaveValue(/"decimals": "4"/);

  catalog.environments[0].chain_fingerprint.chain = TAIRA_CHAIN_ID;
  await page.locator("#refresh-catalog").click();
  await expect(page.locator("#environment-summary")).toContainText(TAIRA_CHAIN_ID);
  await expect(page.locator("#bridge-decimals-input")).toHaveValue("");
  await build.click();
  const error = "Taira XOR must resolve to its exact permanent asset definition with scale 9.";
  await expect(page.locator("#bridge-validation-summary")).toContainText(error);

  definition.id = TAIRA_XOR_ASSET_DEFINITION_ID;
  definition.spec.scale = 9;
  definition.alias_binding.status = "leased_active";
  await selector.fill(definition.id);
  await page.locator("#bridge-asset-key-input").fill("xor-id");
  await build.click();
  await expect(page.locator("#bridge-validation-summary")).toContainText(error);
  await expect(page.locator("#bridge-decimals-input")).toHaveValue("");
  definition.alias_binding.status = "permanent";
  await build.click();
  await expect(page.locator("#bridge-decimals-input")).toHaveValue("9");
  expect(JSON.parse(await page.locator("#payload-input").inputValue())).toMatchObject({
    asset_key: "xor-id", asset: definition.id, decimals: "9",
  });
});

test("retains a same-identity bridge snapshot when a routed refresh is incomplete", async ({ page }) => {
  await bootConsole(page, {
    bridgeInspectResponseFactory: ({ body, attempt }) => attempt === 1
      ? bridgeSnapshot(body)
      : { ok: false, error: "incomplete routed read" },
  });

  await page.locator("#bridge-route-input").fill("eth_lane");
  await page.locator("#refresh-bridge-snapshot").click();
  await expect(page.locator("#bridge-summary")).toContainText("Bridge snapshot loaded");
  const completeSnapshot = await page.locator("#bridge-snapshot-preview").textContent();

  await page.locator("#refresh-bridge-snapshot").click();
  await expect(page.locator("#bridge-summary")).toContainText("retaining the last complete result");
  await expect(page.locator("#bridge-snapshot-preview")).toHaveText(completeSnapshot);
});

test("persists bridge bookmarks and signed transaction tracking across reloads", async ({ page }) => {
  const apiState = await bootConsole(page);

  await page.locator("#bridge-route-input").fill("eth_lane");
  await page.locator("#bridge-message-id-input").fill(LOOKUP_MESSAGE_ID);
  await page.locator("#bridge-transfer-input").fill("xor_eth_pause_0001");
  await page.locator("#bridge-asset-key-input").fill("xor");
  await page.locator("#bookmark-current-bridge").click();

  await expect(page.locator("#bookmark-route-select")).toContainText("eth_lane");
  await expect(page.locator("#bookmark-message-id-select")).toContainText(LOOKUP_MESSAGE_ID);

  await page.locator("#bridge-action-select").selectOption("pause_route");
  await page.locator("#build-bridge-request").click();
  await page.locator("#run-request").click();
  await expect(page.locator("#signed-confirmation-dialog")).toBeVisible();
  await page.locator("#signed-confirmation-dialog").getByRole("button", { name: "Cancel", exact: true }).click();
  await expect(page.locator("#request-status")).toContainText("Cancelled before submission");
  expect(apiState.requests).toHaveLength(0);

  await page.locator("#run-request").click();
  await confirmSignedCall(page);

  await expect(page.locator("#transaction-history-list")).toContainText(`tx_hash_hex: ${CALL_TX_HASH}`);
  await expect(page.locator("#transaction-history-list")).toContainText("Applied");
  await expect(page.locator("#transaction-history-list")).toContainText("Applied in block: 91");
  await expect(page.locator("#transaction-history-list")).toContainText("Resolved from: state");
  await expect.poll(() => apiState.statusLookups.length).toBeGreaterThan(0);
  expect(apiState.statusLookups.every((lookup) => lookup.scope === "global")).toBe(true);
  await expect.poll(() => apiState.bridgeInspects.length).toBeGreaterThan(0);
  await expect(page.locator("#bridge-snapshot-preview")).toContainText('"route": "eth_lane"');

  await page.reload();
  await expect(page.locator("#request-status")).toContainText("Loaded 3 environment(s)");
  await expect(page.locator("#bookmark-route-select")).toContainText("eth_lane");
  await expect(page.locator("#bookmark-message-id-select")).toContainText(LOOKUP_MESSAGE_ID);
  await expect(page.locator("#transaction-history-list")).toContainText(`tx_hash_hex: ${CALL_TX_HASH}`);
  await expect(page.locator("#transaction-history-list")).toContainText("Applied");
});

test("clears browser-local operator state in one action", async ({ page }) => {
  await bootConsole(page);

  await page.locator("#bridge-route-input").fill("eth_lane");
  await page.locator("#bridge-message-id-input").fill(LOOKUP_MESSAGE_ID);
  await page.locator("#bridge-transfer-input").fill("xor_eth_clear_0001");
  await page.locator("#bridge-asset-key-input").fill("xor");
  await page.locator("#bookmark-current-bridge").click();

  await page.locator("#proof-lookup-message-id-input").fill(LOOKUP_MESSAGE_ID);
  await page.locator("#lookup-sccp-all").click();
  await expect(page.locator("#proof-lookup-summary")).toContainText(`Loaded SCCP lookup for ${LOOKUP_MESSAGE_ID}`);

  await page.locator("#bridge-action-select").selectOption("pause_route");
  await page.locator("#build-bridge-request").click();
  await page.locator("#run-request").click();
  await confirmSignedCall(page);
  await expect(page.locator("#transaction-history-list")).toContainText(`tx_hash_hex: ${CALL_TX_HASH}`);
  await expect(page.locator("#bookmark-route-select")).toContainText("eth_lane");
  await expect(page.locator("#recent-proof-lookup-select")).toContainText(LOOKUP_MESSAGE_ID);

  await page.locator("#clear-operator-state").click();

  await expect(page.locator("#request-status")).toContainText("Cleared browser-local operator state.");
  await expect(page.locator("#request-preview")).toHaveText("{}");
  await expect(page.locator("#response-preview")).toHaveText("{}");
  await expect(page.locator("#payload-input")).toHaveValue("");
  await expect(page.locator("#transaction-history-list")).toContainText("No signed actions have been recorded in this browser yet.");
  await expect(page.locator("#bookmark-route-select")).not.toContainText("eth_lane");
  await expect(page.locator("#recent-proof-lookup-select")).not.toContainText(LOOKUP_MESSAGE_ID);
  await expect(page.locator("#proof-lookup-summary")).toContainText("Enter a 64-character lowercase nonzero message id");

  await expect.poll(() => readLocalStorageJson(page, RECENT_REQUESTS_KEY)).toEqual([]);
  await expect.poll(() => readLocalStorageJson(page, TRANSACTION_STATUSES_KEY)).toEqual({});
  await expect.poll(() => readLocalStorageJson(page, BRIDGE_BOOKMARKS_KEY)).toEqual({
    assetKeys: [],
    routes: [],
    transfers: [],
    messageIds: [],
  });
  await expect.poll(() => readLocalStorageJson(page, PROOF_LOOKUPS_KEY)).toEqual([]);
});

test("renders canonical bundle and message status from mocked SCCP responses", async ({ page }) => {
  await bootConsole(page);

  await page.locator("#bridge-route-input").fill("eth_lane");
  await page.locator("#bridge-message-id-input").fill(LOOKUP_MESSAGE_ID);
  await page.locator("#proof-lookup-message-id-input").fill(LOOKUP_MESSAGE_ID);
  await page.locator("#lookup-sccp-all").click();

  await expect(page.locator("#proof-lookup-summary")).toContainText(`Loaded SCCP lookup for ${LOOKUP_MESSAGE_ID}`);
  await expect(page.locator("#sccp-bundle-preview")).toContainText('"message_id":');
  await expect(page.locator("#sccp-message-status-preview")).toContainText('"direction": "outbound"');
  await expect(page.locator("#sccp-message-status-preview")).toContainText('"detail":');
  await expect(page.locator("#recent-proof-lookup-select")).toContainText(LOOKUP_MESSAGE_ID);

});

test("defers the automatic proof until a recorded outbound message is provable", async ({ page }) => {
  const proofRequests = [];
  page.on("request", (request) => {
    if (request.url().includes("/proof?")) proofRequests.push(request.url());
  });
  const outboundState = { state: "recorded", detail: { deadline_ms: 42000, provable: false } };
  await bootConsole(page, { outboundState });
  await page.locator("#proof-lookup-message-id-input").fill(LOOKUP_MESSAGE_ID);
  await page.locator("#lookup-sccp-all").click();
  await expect(page.locator("#proof-lookup-summary")).toContainText("Its proof is pending");
  await expect(page.locator("#sccp-message-status-preview")).toContainText('"provable": false');
  await expect(page.locator("#sccp-bundle-preview")).toHaveText("{}");
  await expect(page.locator("#recent-proof-lookup-select")).toContainText(LOOKUP_MESSAGE_ID);
  expect(proofRequests).toEqual([]);
  outboundState.detail.provable = true;
  await page.locator("#lookup-sccp-all").click();
  await expect(page.locator("#sccp-bundle-preview")).toContainText('"message_id":');
  await expect(page.locator("#sccp-message-status-preview")).toContainText('"provable": true');
  expect(proofRequests).toHaveLength(1);
});

test("looks up inbound messages without requesting an outbound proof", async ({ page }) => {
  const proofRequests = [];
  page.on("request", (request) => {
    if (request.url().includes("/proof?")) proofRequests.push(request.url());
  });
  await bootConsole(page, { messageDirection: "inbound" });
  await page.locator("#proof-lookup-message-id-input").fill(LOOKUP_MESSAGE_ID);
  await page.locator("#lookup-sccp-all").click();
  await expect(page.locator("#sccp-message-status-preview")).toContainText('"direction": "inbound"');
  expect(proofRequests).toEqual([]);
  await expect(page.locator("#sccp-bundle-preview")).toHaveText("{}");
});

async function installTrackerClock(page) {
  await page.clock.install();
  await page.addInitScript(() => {
    window.__SORASWAP_CONTRACT_CONSOLE_CONFIG__ = { transactionPollTimeoutMs: 30_000 };
  });
}

test("marks tracked transactions as timed out when no terminal status arrives", async ({ page }) => {
  await installTrackerClock(page);
  let applied = false;
  const apiState = await bootConsole(page, {
    statusResponseFactory: ({ hash }) => applied ? pipelineStatus(hash, "Applied") : ({
      ok: true,
      upstream_status: 200,
      status_kind: "Queued",
      status_scope: "global",
      status_resolved_from: "queue",
      response_json: {
        hash,
        status: { kind: "Queued" },
        scope: "global",
        resolved_from: "queue",
      },
    }),
  });

  await page.locator("#bridge-action-select").selectOption("pause_route");
  await page.locator("#bridge-route-input").fill("timeout_route");
  await page.locator("#build-bridge-request").click();
  await page.locator("#run-request").click();
  await confirmSignedCall(page);

  await expect(page.locator("#transaction-history-list")).toContainText(CALL_TX_HASH);
  await expect(page.locator("#transaction-history-list .status-pill")).toHaveText("Queued");
  await page.clock.fastForward(31_000);
  await expect(page.locator("#transaction-history-list")).toContainText("TimedOut");
  await expect(page.locator("#transaction-history-list")).toContainText("Tracking timed out before a terminal transaction status was returned.");
  await expect(page.locator("#transaction-summary")).toContainText("Timed out: 1");
  await expect.poll(() => apiState.statusLookups.length).toBeGreaterThan(0);
  expect(apiState.statusLookups.every((lookup) => lookup.scope === "global")).toBe(true);

  const trackedStatuses = await readLocalStorageJson(page, TRANSACTION_STATUSES_KEY);
  expect(trackedStatuses[CALL_TX_HASH].statusKind).toBe("TimedOut");
  expect(trackedStatuses[CALL_TX_HASH].terminal).toBe(true);
  expect(trackedStatuses[CALL_TX_HASH].timedOut).toBe(true);
  applied = true;
  await page.locator("#transaction-history-list").getByRole("button", { name: "Check status" }).click();
  await expect(page.locator("#transaction-history-list")).toContainText("Applied in block: 77");
  await expect(page.locator("#transaction-summary")).not.toContainText("Timed out");
  await expect(page.locator("#request-status")).toHaveClass(/success/);
  expect(apiState.requests).toHaveLength(1);
});

function pipelineStatus(hash, kind, source = "state", height = 77, scope = "global") {
  return {
    ok: true, upstream_status: 200, status_scope: scope, status_kind: kind,
    status_resolved_from: source, status_block_height: height,
    response_json: { hash, scope, status: { kind, block_height: height }, resolved_from: source },
  };
}

async function submitBridgePause(page) {
  await page.locator("#bridge-action-select").selectOption("pause_route");
  await page.locator("#bridge-route-input").fill("check_route");
  await page.locator("#build-bridge-request").click();
  await page.locator("#run-request").click();
  await confirmSignedCall(page);
}

test("times out a stalled console status read and manually checks the original hash without resubmitting", async ({ page }) => {
  await installTrackerClock(page);
  const apiState = await bootConsole(page);
  const checks = [];
  let stalled;
  await page.route("**/api/pipeline/transactions/status?*", (route) => {
    checks.push(Object.fromEntries(new URL(route.request().url()).searchParams));
    if (checks.length === 1) {
      stalled = route;
      return;
    }
    return fulfillJson(route, pipelineStatus(CALL_TX_HASH, "Applied"));
  });
  await submitBridgePause(page);
  const history = page.locator("#transaction-history-list");
  await expect.poll(() => checks.length).toBe(1);
  await expect(history).toContainText(CALL_TX_HASH);
  await page.clock.fastForward(31_000);
  await expect(history).toContainText("TimedOut", { timeout: 5000 });
  await expect.poll(() => stalled.request().failure(), { timeout: 5000 }).not.toBeNull();
  await expect(history).toContainText(CALL_TX_HASH);
  const statuses = await readLocalStorageJson(page, TRANSACTION_STATUSES_KEY);
  expect(statuses[CALL_TX_HASH]).toMatchObject({ timedOut: true, terminal: true });
  await history.getByRole("button", { name: "Check status" }).click();
  await expect(history).toContainText("Applied in block: 77");
  await stalled.fulfill({ json: pipelineStatus(CALL_TX_HASH, "Rejected") });
  await page.clock.fastForward(31_000);
  await expect(history).toContainText("Applied in block: 77");
  await expect(page.locator("#transaction-summary")).not.toContainText("Timed out");
  expect(checks).toEqual(Array(2).fill({ environment: "local", hash: CALL_TX_HASH, scope: "global" }));
  expect(apiState.requests).toHaveLength(1);
});

test("recovers a console call interrupted by a reload before any hash arrived", async ({ page }) => {
  const apiState = await bootConsole(page);
  let calls = 0;
  let release;
  const blocked = new Promise((resolve) => { release = resolve; });
  await page.route("**/api/call", async (route) => {
    calls += 1;
    await blocked;
    await route.abort();
  });
  const history = page.locator("#transaction-history-list");
  try {
    await submitBridgePause(page);
    await expect.poll(() => calls).toBe(1);
    await expect(history.locator(".status-pill")).toHaveText("Submitting");
    const requests = await readLocalStorageJson(page, RECENT_REQUESTS_KEY);
    expect(requests).toHaveLength(1);
    expect(JSON.stringify(requests)).not.toContain("check_route");
    await page.reload();
  } finally {
    release();
  }
  await expect(page.locator("#request-status")).toContainText("Loaded 3 environment(s)");
  await expect(history.locator(".status-pill")).toHaveText("Unconfirmed");
  await expect(history).toContainText("No verified hash received");
  await expect(history.getByRole("button", { name: "Check status" })).toHaveCount(0);
  await page.locator("#entrypoint-select").selectOption("pause_route");
  await page.locator("#payload-input").fill(JSON.stringify({ route: "check_route" }));
  await page.locator("#run-request").click();
  await expect(page.locator("#confirmation-warning")).toContainText("pause_route call has no verified hash");
  await page.locator("#signed-confirmation-dialog").getByRole("button", { name: "Cancel", exact: true }).click();
  await history.getByRole("button", { name: "Dismiss after checking history" }).click();
  await expect(history).toContainText("No signed actions have been recorded");
  expect(await readLocalStorageJson(page, RECENT_REQUESTS_KEY)).toEqual([]);
  expect(apiState.statusLookups).toEqual([]);
  expect(calls).toBe(1);
});

test("removes an unconfirmed console attempt after an explicit pre-submission failure", async ({ page }) => {
  const apiState = await bootConsole(page);
  await page.route("**/api/call", (route) => route.fulfill({
    status: 502, json: { ok: false, error_code: "contract_call_detached_signing_failed", error: "Draft expired" },
  }));
  await submitBridgePause(page);
  await expect(page.locator("#request-status")).toContainText("Call stopped before submission");
  await expect(page.locator("#response-preview")).toContainText("Draft expired");
  expect(await readLocalStorageJson(page, RECENT_REQUESTS_KEY)).toEqual([]);
  expect(apiState.statusLookups).toEqual([]);
});

test("cancels an in-flight console status read when the catalog changes chain", async ({ page }) => {
  const catalog = createCatalog();
  const local = catalog.environments[0];
  const original = local.chain_fingerprint.chain;
  const apiState = await bootConsole(page, { catalog });
  const history = page.locator("#transaction-history-list");
  let stalled;
  await page.route("**/api/pipeline/transactions/status?*", (route) => {
    stalled = route;
  }, { times: 1 });
  await submitBridgePause(page);
  await expect.poll(() => Boolean(stalled)).toBe(true);
  local.chain_fingerprint.chain = "replacement-chain";
  await page.locator("#refresh-catalog").click();
  await expect(history).toContainText("Status checks paused");
  await expect(history).toContainText(CALL_TX_HASH);
  await expect.poll(() => stalled.request().failure(), { timeout: 5000 }).not.toBeNull();
  await stalled.fulfill({ json: pipelineStatus(CALL_TX_HASH, "Rejected") });
  await expect(history).toContainText("Status checks paused");
  expect(apiState.statusLookups).toEqual([]);
  local.chain_fingerprint.chain = original;
  await page.locator("#refresh-catalog").click();
  await expect(history).toContainText("Applied in block: 91");
  expect(apiState.statusLookups).toEqual([{ environment: "local", hash: CALL_TX_HASH, scope: "global" }]);
  expect(apiState.requests).toHaveLength(1);
});

test("pauses pending status reads until the original chain, endpoint and signer are verified", async ({ page }) => {
  await page.addInitScript(() => {
    window.__SORASWAP_CONTRACT_CONSOLE_CONFIG__ = { transactionPollIntervalMs: 60000 };
  });
  const catalog = createCatalog();
  const local = catalog.environments[0];
  const apiState = await bootConsole(page, {
    catalog,
    statusResponseFactory: ({ hash, attempt }) => attempt === 1
      ? { ok: false, error: "Temporarily unavailable" } : pipelineStatus(hash, "Applied"),
  });
  const history = page.locator("#transaction-history-list");
  await submitBridgePause(page);
  await expect(history).toContainText("Poll Error");
  await expect(history.getByRole("button", { name: "Check status" })).toBeVisible();
  for (const [object, key, replacement] of [
    [local.chain_fingerprint, "chain", "replacement-chain"],
    [local, "torii_url", "http://127.0.0.1:8111"],
    [local.signer, "authority", "another-operator"],
  ]) {
    const value = object[key];
    object[key] = replacement;
    await page.reload();
    await expect(page.locator("#request-status")).toContainText("Loaded 3 environment(s)");
    await expect(history).toContainText(CALL_TX_HASH);
    await expect(history).toContainText("Status checks paused");
    await expect(history.getByRole("button", { name: "Check status" })).toHaveCount(0);
    expect(apiState.statusLookups).toHaveLength(1);
    object[key] = value;
  }
  await page.locator("#refresh-catalog").click();
  await expect(history).toContainText("Applied in block: 77");
  expect(apiState.statusLookups).toHaveLength(2);
  expect(apiState.requests).toHaveLength(1);
});

test("warns about an unresolved call on repeat review after reload and discards stale drafts on a network change", async ({ page }) => {
  await installTrackerClock(page);
  const apiState = await bootConsole(page, {
    statusResponseFactory: ({ hash }) => pipelineStatus(hash, "Queued", "queue"),
  });
  await submitBridgePause(page);
  await expect(page.locator("#transaction-history-list .status-pill")).toHaveText("Queued");
  await page.clock.fastForward(31_000);
  await expect(page.locator("#transaction-history-list")).toContainText("TimedOut");
  await page.reload();
  await expect(page.locator("#request-status")).toContainText("Loaded 3 environment(s)");
  await page.locator("#entrypoint-select").selectOption("pause_route");
  await page.locator("#payload-input").fill(JSON.stringify({ route: "check_route" }));
  await page.locator("#gas-limit-input").fill("3210000");
  await page.locator("#run-request").click();
  await expect(page.locator("#confirmation-warning")).toContainText(`${CALL_TX_HASH} is still unconfirmed`);
  await page.locator("#signed-confirmation-dialog").getByRole("button", { name: "Cancel", exact: true }).click();
  await expect(page.locator("#request-preview")).toContainText("check_route");
  await page.locator("#environment-select").selectOption("testnet");
  await expect(page.locator("#payload-input")).toHaveValue("");
  await expect(page.locator("#gas-limit-input")).toHaveValue("");
  await expect(page.locator("#request-preview")).toHaveText("{}");
  await expect(page.locator("#response-preview")).toHaveText("{}");
  expect(apiState.requests).toHaveLength(1);
});

test("requires matching global Applied state before confirming a call or refreshing the bridge", async ({ page }) => {
  await page.addInitScript(() => {
    window.__SORASWAP_CONTRACT_CONSOLE_CONFIG__ = { transactionPollIntervalMs: 30 };
  });
  let applied = false;
  const statuses = [
    pipelineStatus(CALL_TX_HASH, "Approved"),
    pipelineStatus(CALL_TX_HASH, "Committed"),
    pipelineStatus(CALL_TX_HASH, "Applied", "cache"),
    pipelineStatus(CALL_TX_HASH, "Applied", "state", 0),
    pipelineStatus(CALL_TX_HASH, "Rejected", "state", 77, "local"),
    pipelineStatus("ba".repeat(32), "Applied"),
  ];
  const apiState = await bootConsole(page, {
    statusResponseFactory: () => statuses.shift() || (applied
      ? pipelineStatus(CALL_TX_HASH, "Applied")
      : { ...pipelineStatus(CALL_TX_HASH, "Applied"), ok: false }),
  });
  const initialInspects = apiState.bridgeInspects.length;
  await submitBridgePause(page);
  await expect.poll(() => apiState.statusLookups.length).toBeGreaterThanOrEqual(7);
  await expect(page.locator("#transaction-history-list")).toContainText("Poll Error");
  await expect(page.locator("#request-status")).toHaveClass(/warning/);
  expect(apiState.bridgeInspects).toHaveLength(initialInspects);
  applied = true;
  await expect(page.locator("#transaction-history-list")).toContainText("Applied in block: 77");
  await expect(page.locator("#transaction-history-list")).not.toContainText("Poll Error");
  await expect(page.locator("#request-status")).toHaveClass(/success/);
  await expect.poll(() => apiState.bridgeInspects.length).toBe(initialInspects + 1);
  expect(apiState.requests).toHaveLength(1);
});

for (const kind of ["Rejected", "Expired"]) {
  test(`recovers an attempted call after interrupted submission and reports ${kind}`, async ({ page }) => {
    const apiState = await bootConsole(page);
    let calls = 0;
    const checked = [];
    await page.route("**/api/call", async (route) => {
      calls += 1;
      await route.fulfill({ status: 502, json: {
        ok: false, attempted_tx_hash: CALL_TX_HASH, tx_hash_hex: "ab".repeat(32), submitted: true,
        preparation: { secret: "never-save-this" },
      } });
    });
    await page.route("**/api/pipeline/transactions/status?*", async (route) => {
      checked.push(Object.fromEntries(new URL(route.request().url()).searchParams));
      if (checked.length === 1) {
        await route.fulfill({ status: 502, json: pipelineStatus(CALL_TX_HASH, "Applied") });
      } else {
        await route.fulfill({ json: pipelineStatus(CALL_TX_HASH, kind) });
      }
    });
    await submitBridgePause(page);
    const history = page.locator("#transaction-history-list");
    await expect(history).toContainText(`attempted_tx_hash: ${CALL_TX_HASH}`);
    await expect(history).toContainText("Poll Error");
    await expect(page.locator("#request-status")).toContainText("Submission unconfirmed");
    expect(JSON.stringify(await readLocalStorageJson(page, TRANSACTION_STATUSES_KEY))).not.toContain("never-save-this");
    await history.getByRole("button", { name: "Check status" }).click();
    await expect(history.locator(".status-pill")).toHaveText(kind);
    await expect(page.locator("#request-status")).toHaveClass(/error/);
    await expect(history).not.toContainText("Poll Error");
    expect(checked).toEqual(Array(2).fill({ environment: "local", hash: CALL_TX_HASH, scope: "global" }));
    expect(calls).toBe(1);
    expect(apiState.bridgeInspects).toHaveLength(0);
  });
}

test("does not restore cleared tracking from a late status response", async ({ page }) => {
  const apiState = await bootConsole(page);
  let stalled;
  await page.route("**/api/pipeline/transactions/status?*", (route) => {
    stalled = route;
  });
  await submitBridgePause(page);
  await expect.poll(() => Boolean(stalled)).toBe(true);
  await page.locator("#clear-operator-state").click();
  await expect.poll(() => stalled.request().failure(), { timeout: 5000 }).not.toBeNull();
  await stalled.fulfill({ json: pipelineStatus(CALL_TX_HASH, "Applied") });
  await expect(page.locator("#transaction-summary")).toContainText("Tracked transactions: 0");
  await expect(page.locator("#request-status")).toContainText("Cleared browser-local operator state.");
  expect(await readLocalStorageJson(page, TRANSACTION_STATUSES_KEY)).toEqual({});
  expect(apiState.bridgeInspects).toHaveLength(0);
});

test("keeps older unresolved calls available after the local history limit and reload", async ({ page }) => {
  const prior = "de".repeat(32);
  const apiState = await bootConsole(page);
  await page.evaluate(({ requestsKey, statusesKey, hash }) => {
    const scopeKey = currentReadIdentity();
    const records = Array.from({ length: 30 }, (_, index) => ({
      id: String(index), actionType: "contract_call", environment: "local", submitted: true, scopeKey,
      createdAtMs: Date.now() - index, txHashHex: index === 29 ? hash : null,
    }));
    localStorage.setItem(requestsKey, JSON.stringify(records));
    localStorage.setItem(statusesKey, JSON.stringify({
      [hash]: { environment: "local", scopeKey, terminal: true, timedOut: true, statusKind: "TimedOut" },
    }));
  }, { requestsKey: RECENT_REQUESTS_KEY, statusesKey: TRANSACTION_STATUSES_KEY, hash: prior });
  await page.reload();
  await expect(page.locator("#request-status")).toContainText("Loaded 3 environment(s)");
  await submitBridgePause(page);
  await expect(page.locator("#request-status")).toContainText("Call applied");
  await page.reload();
  const old = page.locator(".record-card").filter({ hasText: prior });
  await old.getByRole("button", { name: "Check status" }).click();
  await expect(old.locator(".status-pill")).toHaveText("Applied");
  expect(apiState.requests).toHaveLength(1);
  expect(apiState.statusLookups.map((item) => item.hash)).toEqual([CALL_TX_HASH, prior]);
});
