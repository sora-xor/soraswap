const { test, expect } = require("@playwright/test");
const { spawn } = require("child_process");
const readline = require("readline");
const path = require("path");

const SELECTED_ENVIRONMENT_KEY = "soraswap.trader.selectedEnvironment.v1";
const AUTHORITY_BY_ENVIRONMENT_KEY = "soraswap.trader.authorityByEnvironment.v1";
const LIVE_MODE_ENABLED_KEY = "soraswap.trader.liveModeEnabled.v1";
const TAIRA_CHAIN_ID = "fc56984b-2be7-431d-840e-21514d1883f0";
const TAIRA_XOR_ASSET_DEFINITION_ID = "6TEAJqbb8oEPmLncoNiMRbLEK6tw";

let fixtureServer;
let fixtureServerUrl;

async function startFixtureServer(options = {}) {
  const serverPath = path.join(__dirname, "run_trader_fixture_server.py");
  const child = spawn("python3", [serverPath], {
    cwd: path.join(__dirname, ".."),
    env: {
      ...process.env,
      ...(options.env || {}),
    },
    stdio: ["ignore", "pipe", "pipe"],
  });

  child.stderr.on("data", (chunk) => {
    process.stderr.write(chunk);
  });

  const rl = readline.createInterface({ input: child.stdout });
  const metadata = await new Promise((resolve, reject) => {
    const timeout = setTimeout(() => {
      reject(new Error("timed out waiting for fixture trader server"));
    }, 15000);

    rl.once("line", (line) => {
      clearTimeout(timeout);
      try {
        resolve(JSON.parse(line));
      } catch (error) {
        reject(error);
      }
    });

    child.once("exit", (code) => {
      clearTimeout(timeout);
      reject(new Error(`fixture trader server exited early with code ${code}`));
    });
  });

  return { child, metadata };
}

async function stopFixtureServer(child) {
  if (!child || child.killed) {
    return;
  }
  await new Promise((resolve) => {
    const timer = setTimeout(() => {
      child.kill("SIGKILL");
    }, 5000);
    child.once("exit", () => {
      clearTimeout(timer);
      resolve();
    });
    child.kill("SIGTERM");
  });
}

async function expectNoHorizontalOverflow(page) {
  const dimensions = await page.evaluate(() => ({
    viewportWidth: document.documentElement.clientWidth,
    scrollWidth: document.documentElement.scrollWidth,
  }));
  expect(dimensions.scrollWidth).toBeLessThanOrEqual(dimensions.viewportWidth + 1);
}

async function workspaceColumnCount(page) {
  return page.evaluate(() => {
    const columns = window.getComputedStyle(document.querySelector(".workspace")).gridTemplateColumns;
    return columns.split(" ").filter(Boolean).length;
  });
}

async function readLocalStorageJson(page, key) {
  return page.evaluate((storageKey) => {
    const raw = window.localStorage.getItem(storageKey);
    return raw === null ? null : JSON.parse(raw);
  }, key);
}

async function readLocalStorageItems(page, keys) {
  return page.evaluate((storageKeys) => (
    Object.fromEntries(storageKeys.map((key) => [key, window.localStorage.getItem(key)]))
  ), keys);
}

async function confirmSignedCall(page) {
  const dialog = page.locator("#signed-confirmation-dialog");
  await expect(dialog).toBeVisible();
  await expect(dialog).toContainText("Confirm Call");
  await expect(dialog).toContainText("Confirm signed call");
  await dialog.getByRole("button", { name: "Confirm signed call" }).click();
  await expect(dialog).toBeHidden();
}

async function submitTraderAction(page) {
  const submit = page.locator("#trade-submit");
  const preview = await page.locator("#trade-preview").textContent();
  await expect(submit).toBeEnabled();
  await expect(submit).toHaveAttribute("title", "");
  const dialog = page.locator("#signed-confirmation-dialog");
  for (let attempt = 0; attempt < 3; attempt += 1) {
    await submit.click();
    try {
      await expect(dialog, `confirmation did not open for preview: ${preview}`).toBeVisible({ timeout: 1500 });
      break;
    } catch (error) {
      if (attempt === 2) {
        throw error;
      }
      await expect(submit).toBeEnabled();
    }
  }
  await expect(dialog).toContainText("Confirm Call");
  await expect(dialog).toContainText("Confirm signed call");
  await dialog.getByRole("button", { name: "Confirm signed call" }).click();
  await expect(dialog).toBeHidden();
}

test.beforeAll(async () => {
  const started = await startFixtureServer();
  fixtureServer = started.child;
  fixtureServerUrl = started.metadata.url;
});

test.afterAll(async () => {
  await stopFixtureServer(fixtureServer);
});

test("keeps the trader cockpit viewport-safe on mobile", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto(fixtureServerUrl);

  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await expectNoHorizontalOverflow(page);
  await expect(page.locator("#module-grid")).not.toContainText("T+");
  await expect(page.locator("#module-grid")).toContainText("UTC");
  const railPositions = await page.evaluate(() => ({
    actionTop: document.querySelector(".action-rail").getBoundingClientRect().top,
    leftTop: document.querySelector(".left-rail").getBoundingClientRect().top,
    centerTop: document.querySelector(".center-stage").getBoundingClientRect().top,
  }));
  expect(railPositions.actionTop).toBeLessThan(railPositions.leftTop);
  expect(railPositions.actionTop).toBeLessThan(railPositions.centerTop);

  await page.locator("#authority-input").fill(`i105${"x".repeat(420)}@universal`);
  await expectNoHorizontalOverflow(page);
});

test("keeps mobile trader input focused through typing and refresh and shows precision errors", async ({ page }) => {
  await page.setViewportSize({ width: 360, height: 800 });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  const amount = page.getByLabel("Spend Base Amount");
  const submit = page.locator("#trade-submit");
  const validation = page.locator("#trade-validation");
  await amount.selectText();
  await page.keyboard.type("0.123");
  expect(await amount.inputValue()).toBe("0.123");
  await expect(amount).toBeFocused();
  await expect(amount).toHaveAttribute("inputmode", "decimal");
  await page.evaluate(() => refreshWorkspace({ reloadCatalog: false }));
  await expect(amount).toBeFocused();
  await page.keyboard.type("4567891");
  await expect(amount).toHaveValue("0.1234567891");
  await expect(submit).toBeDisabled();
  await expect(validation).toBeVisible();
  await expect(validation).toContainText("XOR scale of 9 fractional digits");
  await expect(submit).toHaveAccessibleDescription(/XOR scale of 9 fractional digits/);
  await expectNoHorizontalOverflow(page);
  await page.keyboard.press("Backspace");
  await expect(submit).toBeEnabled();
  await expect(validation).toBeHidden();
  await expect(page.locator("#trade-preview")).toContainText('"amount_in": "0.123456789"');
  await submit.click();
  await expect(page.locator("#signed-confirmation-dialog")).toContainText('"amount_in": "0.123456789"');
  await page.keyboard.press("Escape");
  await expect(page.locator("#signed-confirmation-dialog")).toBeHidden();
  await expect(page.locator("#trade-result")).toContainText("Cancelled before submission");
  await expect(submit).toBeFocused();
});

test("keeps typed identifiers and signed amounts exact across action changes", async ({ page }) => {
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  const products = page.locator("#module-grid");
  await products.getByRole("button", { name: /Batch Auction/i }).click();
  const order = page.getByLabel("Order ID");
  await order.selectText();
  await page.keyboard.press("Backspace");
  await expect(page.locator("#trade-preview")).toContainText('"order_id": ""');
  await expect(page.locator("#trade-validation")).toContainText("Order ID is required.");
  await expect(page.locator("#trade-submit")).toBeDisabled();
  await page.keyboard.type("Order-1234");
  await expect(order).toBeFocused();
  await expect(page.locator("#trade-preview")).toContainText('"order_id": "Order-1234"');
  await products.getByRole("button", { name: /^Perps/i }).click();
  const size = page.getByLabel("Signed Size");
  await size.selectText();
  await page.keyboard.type("-");
  await expect(page.locator("#trade-submit")).toBeDisabled();
  await page.keyboard.type("9007199254740993");
  await expect(size).toBeFocused();
  await expect(page.locator("#trade-preview")).toContainText('"size": "-9007199254740993"');
  await expect(page.locator("#trade-submit")).toBeEnabled();
  await products.getByRole("button", { name: /Batch Auction/i }).click();
  await expect(order).toHaveValue("Order-1234");
  await products.getByRole("button", { name: /^Margin/i }).click();
  await page.getByLabel("Account Key").fill("");
  await expect(page.locator("#trade-preview")).toContainText('"account_key": ""');
  await expect(page.locator("#trade-validation")).toContainText("Account Key is required.");
  await expect(page.locator("#trade-submit")).toBeDisabled();
});

test("blocks trading with a retained workspace after failed reads and rechecks an open review", async ({ page }) => {
  let failure = "";
  let calls = 0;
  await page.route("**/api/call", async (route) => {
    calls += 1;
    await route.abort();
  });
  await page.route("**/api/contracts/rollups/trader/account?*", async (route) => {
    if (!failure) return route.continue();
    const response = await route.fetch();
    const json = await response.json();
    if (failure === "other") json.response_json.authority = "other-wallet";
    else json.incomplete = true;
    await route.fulfill({ response, json });
  });
  await page.goto(fixtureServerUrl);
  const banner = page.locator("#status-banner");
  const submit = page.locator("#trade-submit");
  await expect(banner).toContainText("Loaded 3 executed fills");
  await page.locator("#live-toggle").click();
  await submit.click();
  failure = "incomplete";
  await page.evaluate(() => refreshWorkspace({ reloadCatalog: false }));
  await expect(banner).toContainText("Retaining the last complete workspace");
  await expect(page.locator("#history-count")).toHaveText("3");
  await confirmSignedCall(page);
  await expect(page.locator("#trade-result")).toContainText("Refresh the workspace successfully");
  await expect(submit).toBeDisabled();
  failure = "other";
  await page.locator("#refresh-workspace").click();
  await expect(banner).toContainText("different authority");
  await expect(submit).toBeDisabled();
  failure = "";
  await page.locator("#refresh-workspace").click();
  await expect(submit).toBeEnabled();
  await page.locator("#authority-input").fill("other-wallet");
  await expect(submit).toHaveAttribute("title", /configured signer/);
  expect(calls).toBe(0);
});

test("keeps the last complete trader data when a rollup is partial or disagrees with its account", async ({ page }) => {
  await page.goto(fixtureServerUrl);
  const banner = page.locator("#status-banner");
  const position = page.locator("#metric-open-position");
  const submit = page.locator("#trade-submit");
  await expect(banner).toContainText("Loaded 3 executed fills");
  await page.locator("#live-toggle").click();
  const previous = await position.textContent();
  for (const [endpoint, change] of [
    ["swaps/fills", (data) => { delete data.items; }],
    ["swaps/fills", (data) => { data.items = []; }],
    ["swaps/fills", (data) => { data.items.pop(); }],
    ["swaps/candles", (data) => { data.items = null; }],
    ["swaps/candles", (data) => { delete data.items[0].close; }],
    ["trader/activity", (data) => { data.items = {}; }],
    ["trader/account", (data) => { delete data.metrics.openQuoteAmount; }],
    ["trader/account", (data) => { data.historyHead += 1; }],
    ["swaps/fills", (data) => { data.quote_asset_id = "unrelated"; }],
    ["swaps/fills", (data) => { data.items[0].trader = "other-account"; }],
  ]) {
    const url = `**/api/contracts/rollups/${endpoint}?*`;
    await page.route(url, async (route) => {
      const response = await route.fetch();
      const json = await response.json();
      change(json.response_json);
      await route.fulfill({ response, json });
    }, { times: 1 });
    await page.evaluate(() => refreshWorkspace({ reloadCatalog: false }));
    expect(await banner.textContent(), endpoint).toContain("Retaining the last complete workspace");
    await expect(submit).toBeDisabled();
    await expect(position).toHaveText(previous);
    await expect(page.locator("#history-count")).toHaveText("3");
  }
  await page.evaluate(() => refreshWorkspace({ reloadCatalog: false }));
  await expect(banner).toContainText("Loaded 3 executed fills");
  await expect(submit).toBeEnabled();
});

test("refuses a confirmed call if the delayed trade history belongs to a different pair", async ({ page }) => {
  let calls = 0;
  await page.route("**/api/call", (route) => {
    calls += 1;
    return route.abort();
  });
  await page.goto(fixtureServerUrl);
  const banner = page.locator("#status-banner");
  const submit = page.locator("#trade-submit");
  await expect(banner).toContainText("Loaded 3 executed fills");
  await page.locator("#live-toggle").click();
  await submit.click();
  let resume;
  const blocked = new Promise((resolve) => { resume = resolve; });
  const fillsUrl = "**/api/contracts/rollups/swaps/fills?*";
  await page.route(fillsUrl, async (route) => {
    const response = await route.fetch();
    const json = await response.json();
    json.response_json.base_asset_id = "unrelated";
    await blocked;
    await route.fulfill({ response, json });
  }, { times: 1 });
  const pending = page.waitForRequest(fillsUrl);
  await page.evaluate(() => { void refreshWorkspace({ reloadCatalog: false }); });
  await pending;
  await confirmSignedCall(page);
  expect(calls).toBe(0);
  resume();
  await page.evaluate(() => state.workspaceRefresh);
  expect(await banner.textContent()).toContain("different trading pairs");
  await expect(page.locator("#trade-result")).toContainText("Refresh the workspace successfully");
  await expect(submit).toBeDisabled();
  await page.evaluate(() => refreshWorkspace({ reloadCatalog: false }));
  await expect(submit).toBeEnabled();
  expect(calls).toBe(0);
});

test("invalidates a failed catalog and does not carry cached trader state to a new chain", async ({ page }) => {
  let broken = false;
  let switched = false;
  await page.route("**/api/catalog", async (route) => {
    if (broken) return route.abort();
    const response = await route.fetch();
    const json = await response.json();
    if (switched) json.environments[0].chain_fingerprint.chain = "another-chain";
    await route.fulfill({ response, json });
  });
  await page.route("**/api/contracts/rollups/swaps/fills?*", (route) => switched
    ? route.fulfill({ json: { ok: false, error: "New chain unavailable" } })
    : route.continue());
  await page.goto(fixtureServerUrl);
  const banner = page.locator("#status-banner");
  const submit = page.locator("#trade-submit");
  await expect(banner).toContainText("Loaded 3 executed fills");
  await page.locator("#live-toggle").click();
  const amount = page.getByLabel("Spend Base Amount");
  const gas = page.locator("#trade-gas-limit-input");
  await amount.fill("754");
  await gas.fill("3400000");
  await page.evaluate(() => refreshWorkspace());
  await expect(amount).toHaveValue("754");
  await expect(gas).toHaveValue("3400000");
  broken = true;
  await page.locator("#refresh-workspace").click();
  await expect(banner).toContainText("Retaining the last complete workspace");
  await page.evaluate(() => refreshWorkspace({ reloadCatalog: false }));
  await expect(submit).toBeDisabled();
  broken = false;
  switched = true;
  await page.locator("#refresh-workspace").click();
  await expect(banner).toContainText("New chain unavailable");
  await expect(page.locator("#history-count")).toHaveText("-");
  await expect(amount).toHaveValue("100");
  await expect(gas).toHaveValue("1500000");
  await expect(submit).toBeDisabled();
});

test("requires a fresh TWAMM height before review and after confirmation without moving the approved slot", async ({ page }) => {
  let height = 4200;
  let calls = 0;
  await page.route("**/api/status/blocks?*", (route) => route.fulfill({
    json: { ok: Boolean(height), block_height: height },
  }));
  await page.route("**/api/call", async (route) => {
    calls += 1;
    await route.abort();
  });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await page.locator("#live-toggle").click();
  await page.locator("#module-grid").getByRole("button", { name: /DLMM Hooks/i }).click();
  const mode = page.locator("#trade-mode-bar").getByRole("button", { name: "TWAMM", exact: true });
  const start = page.getByLabel("Start Slot");
  const submit = page.locator("#trade-submit");
  await mode.click();
  await expect(start).toHaveValue("4212");
  await page.getByLabel("Input Is Base").fill("2");
  await expect(submit).toHaveAttribute("title", "Input Is Base must be 0 or 1.");
  await page.getByLabel("Input Is Base").fill("1");
  await page.getByLabel("Slice In").fill("1000.0000000000000000000000000001");
  await expect(submit).toHaveAttribute("title", "Slice In must not exceed Total In.");
  await page.getByLabel("Slice In").fill("1000");
  await expect(submit).toBeEnabled();
  height = null;
  await submit.click();
  await expect(submit).toHaveAttribute("title", /verify the current block height/);
  await expect(page.locator("#signed-confirmation-dialog")).toBeHidden();
  height = 4220;
  await mode.click();
  await expect(start).toHaveValue("4232");
  await submit.click();
  await expect(page.locator("#confirmation-payload")).toContainText('"start_slot": "4232"');
  height = 4232;
  await confirmSignedCall(page);
  await expect(page.locator("#trade-result")).toContainText("after the current height 4232");
  await expect(start).toHaveValue("4232");
  await expect(submit).toBeDisabled();
  expect(calls).toBe(0);
});

test("renders exact fractional fills and flags missing inventory basis", async ({ page }) => {
  const amountIn = "0.3000000000000000000000000001";
  const amountOut = "9007199254740993.25";
  const minOut = "0.0000000000000000000000000001";
  await page.route("**/api/contracts/rollups/swaps/fills?*", (route) => route.fulfill({
    json: { ok: true, response_json: { ok: true, history_head: 10, items: [{
      trader: new URL(route.request().url()).searchParams.get("authority"),
      recordId: 10, side: "sell", inputIsBase: 0, amountIn, amountOut, minOut, price: 3e16,
    }] } },
  }));
  await page.route("**/api/contracts/rollups/trader/account?*", async (route) => {
    const response = await route.fetch();
    const json = await response.json();
    const account = json.response_json;
    account.fillCount = 1;
    account.historyHead = 10;
    account.metrics = {
      avgEntry: null, avgExit: 3e16, openQuoteAmount: 0, totalBaseSpent: 0,
      totalBaseRealized: Number(amountOut), lastPrice: 3e16, avgCushionRatio: null,
      realizedPnlBase: null, totalPnlBase: null, unrealizedPnlBase: null, winRate: null,
    };
    account.modules = account.modules.filter((card) => card.key !== "swaps");
    await route.fulfill({ response, json });
  });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 1 executed fill", { timeout: 15000 });
  await expect(page.locator("#journal-body")).toContainText(amountIn);
  await expect(page.locator("#journal-body")).toContainText("9,007,199,254,740,993.25 XOR");
  await expect(page.locator("#journal-body td[title]")).toHaveAttribute("title", `Min out ${minOut} XOR`);
  await expect(page.locator("#recent-fills")).toContainText(`Sold ${amountIn} USDT`);
  for (const field of ["metric-realized-pnl", "metric-total-pnl", "insight-unrealized-pnl", "insight-win-rate"]) {
    await expect(page.locator(`#${field}`)).toHaveText("Unknown");
  }
  await expect(page.locator("#insight-note")).toContainText("cost basis");
  await expect(page.locator("#module-grid").getByRole("button", { name: /Swaps/i })).toContainText("Unknown");
  await expectNoHorizontalOverflow(page);
});

test("rejects a numeric wire quantity instead of showing a rounded fill", async ({ page }) => {
  await page.route("**/api/contracts/rollups/swaps/fills?*", (route) => route.fulfill({
    json: { ok: true, response_json: { ok: true, items: [{
      recordId: 1, inputIsBase: 1, amountIn: 0.5, amountOut: "0.4985", minOut: "0.49",
    }] } },
  }));
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("invalid amountIn quantity");
  await expect(page.locator("#recent-fills")).toContainText("No fills loaded yet.");
});

async function mockEmptySwapHistory(page) {
  // Torii omits asset identifiers from both rollups when there are no visible fills.
  await page.route("**/api/contracts/rollups/trader/account?*", (route) => route.fulfill({
    json: { ok: true, response_json: {
      ok: true, historyHead: 0, fillCount: 0, activity: [],
      metrics: {
        avgEntry: null, avgExit: null, openQuoteAmount: 0, realizedPnlBase: 0,
        unrealizedPnlBase: null, totalPnlBase: null, totalBaseSpent: 0, totalBaseRealized: 0,
        lastPrice: null, winRate: null, avgCushionRatio: null,
      },
    } },
  }));
  await page.route("**/api/contracts/rollups/swaps/**", (route) => route.fulfill({
    json: { ok: true, response_json: { ok: true, history_head: 0, scanned: 0, items: [] } },
  }));
}

async function mockTairaCatalog(page) {
  await page.route("**/api/catalog", async (route) => {
    const response = await route.fetch();
    const catalog = await response.json();
    catalog.environments[0].chain_fingerprint.chain = TAIRA_CHAIN_ID;
    await route.fulfill({ response, json: catalog });
  });
}

test("loads the deployed trading pair before a wallet's first swap", async ({ page }) => {
  await mockEmptySwapHistory(page);
  const routerViews = [];
  page.on("request", (request) => {
    if (new URL(request.url()).pathname === "/api/view") {
      const body = request.postDataJSON();
      if (body.entrypoint === "router_assets") {
        routerViews.push(body);
      }
    }
  });

  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 0 executed fills");
  await expect(page.locator("#pair-symbol")).toHaveText("XOR / USDT");
  await expect(page.locator("#history-head")).toHaveText("0");
  await expect(page.locator("#trade-submit")).toBeEnabled();
  expect(routerViews[0]).toMatchObject({
    contract_address: await page.locator("#router-address").textContent(),
    authority: await page.locator("#authority-input").inputValue(),
  });
  await page.getByLabel("Minimum Quote Out").fill("0.1234567");
  await expect(page.locator("#trade-submit")).toBeDisabled();
  await expect(page.locator("#trade-submit")).toHaveAttribute(
    "title",
    "Minimum Quote Out exceeds the current USDT scale of 6 fractional digits.",
  );
});

test("uses active aliases for opaque router IDs and checks Taira XOR before the first swap", async ({ page }) => {
  await mockEmptySwapHistory(page);
  await mockTairaCatalog(page);
  const quoteId = "6TEAJqbb8oEPmLncoNiMRbLEK6tx";
  const base = {
    id: TAIRA_XOR_ASSET_DEFINITION_ID,
    alias: "xor#universal",
    spec: { scale: 9 },
    alias_binding: { alias: "xor#universal", status: "permanent" },
  };
  const quote = {
    id: quoteId,
    alias: "usdt#soraswap.universal",
    spec: { scale: 6 },
    alias_binding: { alias: "usdt#soraswap.universal", status: "leased_active" },
  };
  let baseDefinition = base;
  await page.route("**/api/view", (route) => {
    if (route.request().postDataJSON().entrypoint !== "router_assets") {
      return route.continue();
    }
    return route.fulfill({ json: { ok: true, response_json: { result: [baseDefinition.id, quoteId] } } });
  });
  await page.route("**/api/assets/definitions/*", (route) => {
    const selector = new URL(route.request().url()).pathname.split("/").pop();
    const definition = selector === quoteId ? quote : selector === baseDefinition.id ? baseDefinition : null;
    return definition ? route.fulfill({ json: { ok: true, response_json: definition } }) : route.continue();
  });

  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 0 executed fills");
  await expect(page.locator("#pair-symbol")).toHaveText("XOR / USDT");
  await expect(page.locator("#trade-submit")).toBeEnabled();
  await page.getByLabel("Spend Base Amount").fill("0.1234567891");
  await expect(page.locator("#trade-submit")).toHaveAttribute(
    "title",
    "Spend Base Amount exceeds the current XOR scale of 9 fractional digits.",
  );

  for (const override of [
    { id: "6TEAJqbb8oEPmLncoNiMRbLEK6ty" },
    { spec: { scale: 8 } },
    { alias_binding: { ...base.alias_binding, status: "leased_active" } },
    { alias_binding: { ...base.alias_binding, alias: "other#universal" } },
  ]) {
    baseDefinition = { ...base, ...override };
    await page.reload();
    await expect(page.locator("#status-banner")).toContainText(
      "Base Taira XOR must resolve to its exact permanent asset definition with scale 9.",
    );
    await expect(page.locator("#trade-submit")).toBeDisabled();
  }
});

async function mockLaunchpadViews(page) {
  const views = {
    factory_config: ["owner", "guardian", "factory", "seed", "0"],
    mirror_sale: ["1", "0.75", "0.5", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"],
    sale_config: ["usdt#soraswap.universal", "xor#universal", "treasury", "1.5", "100", "260.75", "5000", "7000"],
    mirror_allocation: ["0", "0", "0", "0", "0"],
  };
  await page.route("**/api/view", (route) => {
    const { entrypoint, contract_address: address } = route.request().postDataJSON();
    if (!address.includes("fixturelaunchpad")) return route.continue();
    const result = views[entrypoint];
    return route.fulfill({ json: result ? { ok: true, response_json: { result } } : { ok: false } });
  });
  return views;
}

test("distinguishes Launchpad withdrawal mode, activation and missing sale data", async ({ page }) => {
  await mockEmptySwapHistory(page);
  const views = await mockLaunchpadViews(page);
  views.factory_config[4] = "1";
  views.mirror_allocation = ["1", "0.75", "0.5", "0", "0"];
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 0 executed fills");
  await page.locator("#live-toggle").click();
  const card = page.locator("#module-grid").getByRole("button", { name: /Launchpad/i });
  await expect(card.locator(".status-chip")).toHaveText("Withdrawal only");
  await expect(card.locator(".module-metric").filter({ hasText: "Allocation" })).toContainText("0.5");
  views.factory_config[4] = "0";
  views.mirror_sale.splice(3, 2, "1", "1");
  await page.locator("#refresh-workspace").click();
  await expect(card.locator(".status-chip")).toHaveText("Unseeded");
  views.mirror_sale[5] = "1";
  await page.locator("#refresh-workspace").click();
  await expect(card.locator(".status-chip")).toHaveText("Seeded");
  views.mirror_sale = null;
  await page.locator("#refresh-workspace").click();
  await expect(card).toContainText("Summary unavailable");
  await expect(card).not.toContainText("Raised 0");
});

test("checks Launchpad contribution terms before review and again before signing", async ({ page }) => {
  const views = await mockLaunchpadViews(page);
  let height = 4990;
  let calls = 0;
  await page.route("**/api/status/blocks?*", (route) => route.fulfill({
    json: { ok: true, block_height: height },
  }));
  await page.route("**/api/call", (route) => {
    calls += 1;
    return route.abort();
  });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await page.locator("#live-toggle").click();
  await page.locator("#module-grid").getByRole("button", { name: /Launchpad/i }).click();
  const submit = page.locator("#trade-submit");
  const result = page.locator("#trade-result");
  const details = page.locator("#confirmation-detail-list");
  await submit.click();
  await expect(page.locator("#signed-confirmation-dialog")).toBeVisible();
  await expect(details).toContainText("260 xor#universal");
  await expect(details).toContainText("173.333333 usdt#soraswap.universal");
  await expect(details).toContainText("1.5");
  views.factory_config[4] = "1";
  await confirmSignedCall(page);
  await expect(result).toContainText("withdrawal only");
  views.factory_config[4] = "0";
  views.mirror_sale[1] = "0.7500000000000000000000000001";
  await submit.click();
  await expect(result).toContainText("hard cap");
  views.mirror_sale[1] = "0.75";
  views.mirror_allocation = ["1", "0.75", "0.5", "0", "0"];
  await submit.click();
  await expect(result).toContainText("already exists");
  views.mirror_allocation = ["0", "0", "0", "0", "0"];
  height = 4998;
  await submit.click();
  await expect(details).toBeVisible();
  // At 4999 a newly signed payment can first land in block 5000.
  height = 4999;
  await confirmSignedCall(page);
  await expect(result).toContainText("contribution window");
  await page.locator("#trade-mode-bar").getByRole("button", { name: "Close Due" }).click();
  await submit.click();
  await expect(result).toContainText("Close Due starts at block 5000");
  views.factory_config[4] = "1";
  height = 5000;
  await submit.click();
  await expect(details).toContainText("Claim start block");
  await expect(details.locator("dd")).toContainText(["5000"]);
  views.mirror_sale[3] = "1";
  await confirmSignedCall(page);
  await expect(result).toContainText("already closed");
  views.mirror_sale[3] = "0";
  views.factory_config[4] = "0";
  await page.locator("#trade-mode-bar").getByRole("button", { name: "Contribute" }).click();
  height = 4990;
  await submit.click();
  await expect(details).toBeVisible();
  views.sale_config[3] = "1.6";
  await confirmSignedCall(page);
  await expect(result).toContainText("sale terms changed");
  views.mirror_sale = null;
  await submit.click();
  await expect(result).toContainText("mirror_sale");
  await expect(page.locator("#signed-confirmation-dialog")).toBeHidden();
  expect(calls).toBe(0);
});

test("keeps the original Launchpad allocation ID after a lost response without storing or resending it", async ({ page }) => {
  await page.setViewportSize({ width: 360, height: 740 });
  await mockLaunchpadViews(page);
  let calls = 0;
  await page.route("**/api/call", (route) => {
    calls++;
    return route.abort();
  });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await page.locator("#live-toggle").click();
  await page.locator("#module-grid").getByRole("button", { name: /Launchpad/i }).click();
  const allocation = page.getByLabel("Allocation", { exact: true });
  const original = "東/round-7-" + "a".repeat(140);
  await allocation.fill(original);
  await submitTraderAction(page);
  const result = page.locator("#trade-result");
  await expect(result).toContainText("No verified hash");
  await expect(result).toContainText("Allocation ID for seed-alpha");
  await allocation.fill("different-id");
  await expect(result.locator(".contribution-reference code")).toHaveText(original);
  await page.evaluate(() => {
    Object.defineProperty(navigator, "clipboard", {
      value: { writeText: async (text) => { window.copiedAllocation = text; } },
    });
  });
  const copy = result.getByRole("button", { name: "Copy allocation ID" });
  await copy.click();
  await expect(result).toContainText("Allocation ID copied");
  expect(await page.evaluate(() => window.copiedAllocation)).toBe(original);
  await page.evaluate(() => { navigator.clipboard.writeText = async () => { throw new Error("denied"); }; });
  await copy.click();
  await expect(result).toContainText("copy it manually");
  await expectNoHorizontalOverflow(page);
  expect(await page.evaluate(() => JSON.stringify([sessionStorage, localStorage]))).not.toContain(original);
  await page.locator("#trade-submit").click();
  await expect(page.locator("#confirmation-warning")).toContainText(original);
  await page.locator("#signed-confirmation-dialog").getByRole("button", { name: "Cancel", exact: true }).click();
  await page.reload();
  await expect(result).toContainText("No verified hash");
  await expect(result).not.toContainText(original);
  await expect(copy).toHaveCount(0);
  expect(calls).toBe(1);
});

test("floors exact Launchpad contributions and rechecks both token definitions", async ({ page }) => {
  const views = await mockLaunchpadViews(page);
  views.sale_config = ["sale-id", "pay#soraswap", "treasury", "3", "100", "9007199254740994", "5000", "7000"];
  const sale = { id: "sale-id", spec: { scale: 2 } };
  const payment = {
    id: "payment-id", spec: { scale: 3 }, alias: "pay#soraswap",
    alias_binding: { alias: "pay#soraswap", status: "permanent" },
  };
  let calls = 0;
  await page.route("**/api/assets/definitions/*", (route) => {
    const selector = decodeURIComponent(new URL(route.request().url()).pathname.split("/").at(-1));
    const definition = selector === "sale-id" ? sale : selector === payment.alias ? payment : null;
    if (!definition) return route.continue();
    return route.fulfill({ json: { ok: true, response_json: definition } });
  });
  await page.route("**/api/call", (route) => {
    calls += 1;
    return route.abort();
  });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await page.locator("#live-toggle").click();
  await page.locator("#module-grid").getByRole("button", { name: /Launchpad/i }).click();
  const submit = page.locator("#trade-submit");
  const amount = page.getByLabel("Payment Amount");
  const result = page.locator("#trade-result");
  const details = page.locator("#confirmation-detail-list");
  await amount.fill("9007199254740993.125");
  await submit.click();
  await expect(details).toBeVisible();
  await expect(details).toContainText("9007199254740993.125 pay#soraswap");
  await expect(details).toContainText("3002399751580331.04 sale-id (rounded down)");
  await expect(details).toContainText("Expected allocation");
  // This precision change leaves the quote and the payment valid and unchanged.
  payment.spec.scale = 4;
  await confirmSignedCall(page);
  await expect(result).toContainText("sale terms changed");
  await amount.fill("0.00001");
  await submit.click();
  await expect(result).toContainText("4 fractional digits");
  await amount.fill("0.02");
  await submit.click();
  await expect(result).toContainText("rounds down to zero");
  await amount.fill("3");
  await submit.click();
  await expect(details).toContainText("1 sale-id");
  await expect(details).not.toContainText("rounded down");
  sale.spec.scale = 0;
  await confirmSignedCall(page);
  await expect(result).toContainText("sale terms changed");
  await amount.fill("2.99");
  await submit.click();
  await expect(result).toContainText("rounds down to zero");
  sale.spec.scale = payment.spec.scale = null;
  await amount.fill("0.0000000000000000000000000004");
  await submit.click();
  await expect(details).toContainText("0.0000000000000000000000000001 sale-id");
  payment.id = "different-payment-id";
  await confirmSignedCall(page);
  await expect(result).toContainText("sale terms changed");
  sale.id = "another-sale-id";
  await submit.click();
  await expect(result).toContainText("does not match sale-id");
  sale.id = "sale-id";
  views.sale_config[3] = "0.0000000000000000000000000001";
  views.sale_config[5] = "2" + "0".repeat(126);
  await amount.fill("1" + "0".repeat(126));
  await submit.click();
  await expect(result).toContainText("exceeds the contract quantity range");
  await expect(page.locator("#signed-confirmation-dialog")).toBeHidden();
  expect(calls).toBe(0);
});

async function openLaunchpadPayout(page, action) {
  await mockLaunchpadViews(page);
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await page.locator("#live-toggle").click();
  await page.locator("#module-grid").getByRole("button", { name: /Launchpad/i }).click();
  const rail = page.locator("#trade-mode-bar");
  await rail.getByRole("button", { name: action, exact: true }).click();
  const record = {
    AllocationSale: "other-sale", AllocationPaymentAmount: "6", AllocationSaleAmount: "4",
    AllocationClaimed: "0", AllocationRefunded: "0",
    SaleAsset: "usdt#soraswap.universal", PaymentAsset: "xor#universal",
    Closed: "1", Successful: "1", Seeded: "1", SeedDeadlineSlot: "10",
    ClaimStartSlot: "100", ClaimEndSlot: "103", ClaimInventory: "4",
  };
  const fixture = { height: 103, reads: [], blocks: 0, calls: [], record };
  await page.route("**/api/launchpad/allocation", (route) => {
    const { authority, allocation, contract_address, environment } = route.request().postDataJSON();
    fixture.reads.push(allocation);
    if (fixture.error) return route.fulfill({ status: 400, json: { ok: false, error: fixture.error } });
    return route.fulfill({ json: { ok: true, environment, contract_address, allocation,
      state: { AllocationBuyer: authority, ...record } } });
  });
  await page.route("**/api/status/blocks?*", (route) => {
    fixture.blocks++;
    return route.fulfill({ json: { ok: true, block_height: fixture.height } });
  });
  await page.route("**/api/call", (route) => {
    fixture.calls.push(route.request().postDataJSON());
    return route.fulfill({ status: 400, json: { ok: false, error: "Stopped by fixture" } });
  });
  return { fixture, record, rail, submit: page.locator("#trade-submit"), result: page.locator("#trade-result"),
    details: page.locator("#confirmation-detail-list") };
}

test("reviews the named Launchpad allocation and rechecks exact amounts for claims and refunds", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  const { fixture, record, rail, submit, result, details } = await openLaunchpadPayout(page, "Claim");
  const tick = "0.0000000000000000000000000001";
  const paid = "9007199254740993.125";
  const purchased = "9007199254740993.0000000000000000000000000002";
  Object.assign(record, { AllocationPaymentAmount: paid, AllocationSaleAmount: purchased,
    AllocationClaimed: "9007199254740993", SaleAsset: "sale-token", PaymentAsset: "payment-token" });
  await page.getByLabel("Allocation", { exact: true }).fill("other-allocation");
  await submit.click();
  await expect(details).toBeVisible();
  await expect(details).toContainText("other-allocation");
  await expect(details).toContainText("other-sale");
  await expect(details).toContainText(purchased);
  await expect(details).toContainText("0.0000000000000000000000000002 sale-token");
  await expect(details).toContainText(paid + " payment-token");
  await expect(details).not.toContainText(/seed-alpha|xor#universal/);
  await expectNoHorizontalOverflow(page);
  const panel = page.locator("#signed-confirmation-dialog .confirmation-panel");
  expect(await panel.evaluate((node) => node.scrollWidth - node.clientWidth)).toBeLessThanOrEqual(1);
  record.AllocationClaimed = "9007199254740993.0000000000000000000000000001";
  await confirmSignedCall(page);
  await expect(result).toContainText("allocation changed");
  await submit.click();
  await expect(details).toContainText(tick + " sale-token");
  record.AllocationClaimed = purchased;
  await confirmSignedCall(page);
  await expect(result).toContainText("fully claimed");
  await rail.getByRole("button", { name: "Refund", exact: true }).click();
  await page.getByLabel("Allocation", { exact: true }).fill("other-allocation");
  record.AllocationClaimed = tick;
  await submit.click();
  await expect(result).toContainText("cannot be refunded after a claim");
  Object.assign(record, { AllocationClaimed: "0", Successful: "0", Seeded: "0" });
  delete record.SeedDeadlineSlot;
  fixture.blocks = 0;
  await submit.click();
  await expect(details).toContainText("Sale closed below its soft cap");
  await expect(details).toContainText(paid + " payment-token");
  record.AllocationRefunded = "1";
  await confirmSignedCall(page);
  await expect(result).toContainText("already refunded");
  await rail.getByRole("button", { name: "Claim", exact: true }).click();
  await submit.click();
  await expect(result).toContainText("already refunded");
  expect(fixture.reads).toEqual(Array(8).fill("other-allocation"));
  expect(fixture.blocks).toBe(0);
  expect(fixture.calls).toEqual([]);
});

test("stops Launchpad exits for unknown, mismatched or incomplete allocation records", async ({ page }) => {
  const { fixture, record, submit, result, details } = await openLaunchpadPayout(page, "Refund");
  const id = page.getByLabel("Allocation", { exact: true });
  for (const invalid of ["東".repeat(86), "two words", "invalid@id", "x\u202ey", "e\u0301"]) {
    await id.fill(invalid);
    await expect(submit).toBeDisabled();
  }
  await id.fill("東".repeat(85));
  await expect(submit).toBeEnabled();
  expect(fixture.reads).toEqual([]);
  fixture.error = "This allocation does not exist.";
  await submit.click();
  await expect(result).toContainText("allocation does not exist");
  fixture.error = "";
  record.AllocationBuyer = "other-account";
  await submit.click();
  await expect(result).toContainText("signing account");
  delete record.AllocationBuyer;
  record.AllocationClaimed = "5";
  await submit.click();
  await expect(result).toContainText("Invalid Launchpad allocation amounts");
  record.AllocationClaimed = "0";
  record.Seeded = 0;
  await submit.click();
  await expect(result).toContainText("Invalid Launchpad allocation or sale");
  record.Seeded = "0";
  delete record.SeedDeadlineSlot;
  await submit.click();
  await expect(result).toContainText("Invalid Launchpad sale schedule");
  record.SeedDeadlineSlot = "103";
  await submit.click();
  await expect(result).toContainText("refunds start at block 104");
  fixture.height = 104;
  await submit.click();
  await expect(details).toContainText("Seeding deadline passed");
  record.PaymentAsset = "another-token";
  await confirmSignedCall(page);
  await expect(result).toContainText("allocation changed");
  await submit.click();
  await expect(details).toContainText("another-token");
  fixture.error = "Could not verify the exact Launchpad state response.";
  await confirmSignedCall(page);
  await expect(result).toContainText("No signed call was sent");
  await expect(result).toContainText(fixture.error);
  await expect(page.locator("#signed-confirmation-dialog")).toBeHidden();
  expect(fixture.calls).toEqual([]);
});

test("floors Launchpad vesting to token precision and accepts advancing blocks only while the claim is covered", async ({ page }) => {
  const { fixture, record, submit, result, details } = await openLaunchpadPayout(page, "Claim");
  fixture.height = 100;
  await submit.click();
  await expect(result).toContainText("Next unlock at block 101");
  fixture.height = 101;
  record.AllocationClaimed = "0.125";
  await submit.click();
  await expect(details).toContainText("1.208333 usdt#soraswap.universal");
  await expect(details).toContainText("101. You receive");
  fixture.height = 102;
  record.ClaimInventory = "2";
  await confirmSignedCall(page);
  await expect(result).toContainText("insufficient claim inventory");
  record.ClaimInventory = "4";
  await submit.click();
  await expect(details).toContainText("2.541666 usdt#soraswap.universal");
  fixture.height = 101;
  await confirmSignedCall(page);
  await expect(result).toContainText("allocation changed");
  expect(fixture.calls).toEqual([]);
  await submit.click();
  await expect(details).toContainText("1.208333 usdt#soraswap.universal");
  fixture.height = 103;
  await confirmSignedCall(page);
  await expect.poll(() => fixture.calls.length).toBe(1);
  expect(fixture.calls[0].payload).toEqual({ allocation: "alloc-alpha" });
});

test("uses the exact Launchpad sale asset for partial vesting and rejects a precision change", async ({ page }) => {
  const { fixture, record, submit, result, details } = await openLaunchpadPayout(page, "Claim");
  fixture.height = 101;
  record.SaleAsset = "opaque-sale-asset";
  const definition = { id: "different-asset", spec: { scale: null } };
  await page.route("**/api/assets/definitions/opaque-sale-asset?*", (route) =>
    route.fulfill({ json: { ok: true, response_json: definition } }));
  await submit.click();
  await expect(result).toContainText("does not match opaque-sale-asset");
  definition.id = record.SaleAsset;
  await submit.click();
  await expect(details).toContainText("1.3333333333333333333333333333 opaque-sale-asset");
  fixture.height = 102;
  definition.spec.scale = 6;
  await confirmSignedCall(page);
  await expect(result).toContainText("allocation changed");
  expect(fixture.calls).toEqual([]);

  record.SaleAsset = "launch#soraswap";
  definition.alias = record.SaleAsset;
  definition.alias_binding = { alias: record.SaleAsset, status: "leased_active" };
  let reads = 0;
  await page.route("**/api/assets/definitions/launch%23soraswap?*", (route) => {
    reads += 1;
    return route.fulfill({ json: { ok: true, response_json: definition } });
  });
  await submit.click();
  await expect(details).toContainText("2.666666 launch#soraswap");
  definition.id = "different-token-same-scale";
  await confirmSignedCall(page);
  await expect(result).toContainText("allocation changed");
  expect(fixture.calls).toEqual([]);
  expect(reads).toBe(2);

  fixture.height = 103;
  await submit.click();
  await expect(details).toContainText("4 launch#soraswap");
  await confirmSignedCall(page);
  await expect.poll(() => fixture.calls.length).toBe(1);
  expect(reads).toBe(2);
});

test("keeps fractional quantities and nonzero farm stakes in contract view summaries", async ({ page }) => {
  // Torii supplies account metrics without preformatted product cards.
  await mockEmptySwapHistory(page);
  const tick = "0.0000000000000000000000000001";
  const views = {
    hub_config: ["usdt", "usdc", "kusd", "n3x#soraswap.universal", "vault", "100", "100", "3334", "3333", "3333"],
    mirror_state: ["1", "0.25", "0.125", "0.5", "0.875", "100", "100", "0", "0", "3334", "3333", "3333"],
    farm_config: ["lp#soraswap.universal", "xor#universal", "treasury", "0.125"],
    farm_state: ["10", "10", "0", "0"],
    mirror_position: ["1", "0.75", tick, "9007199254740993.25", "0.75", "1", "9007199254740993.25", "0.125"],
    factory_config: ["owner", "guardian", "factory", "seed", "0"],
    mirror_sale: ["1", "0.75", "0.5", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"],
    sale_config: ["sale", "payment", "treasury", "1.5", "0.4", "0.9", "1", "2"],
    mirror_allocation: ["1", "0.75", "0.5", "0.125", "0"],
    manager_config: ["usdt", "cover", "oracle", "0", "2", "301", "3", "10", "30"],
    automation_state: ["1", "301", "3", "10", "0", "0", "0"],
    policy_state: ["1", "1", "2", "0.55", "1", "2", "3.25", "0.1", "1", "1", "2", "0"],
  };
  await page.route("**/api/contracts/events?*", (route) => {
    const address = new URL(route.request().url()).searchParams.get("contract_address");
    const payload = address.includes("fixturecover") ? { policy_id: "2" }
      : address.includes("fixtureauction") ? { side: "1", amount: "0.123456", limit_tick: "5" }
        : address.includes("fixturerwa") ? { shares: "1.25", nav_per_share: "0.375" } : null;
    if (!payload) return route.continue();
    return route.fulfill({ json: { ok: true, response_json: { items: [{ payload }] } } });
  });
  await page.route("**/api/view", (route) => {
    const { entrypoint, contract_address: address } = route.request().postDataJSON();
    const result = address.includes("fixtureoptfactory") ? {
      factory_config: ["usdt", "options", "oracle", "0", "2", "1", "1", "1", "0"],
      automation_state: ["1", "1", "1", "1", "0", "0", "0"],
      series_state: ["1", "1", "10", "100", "10000", "1", "1000", "0", "0", "0"],
      position_state: ["1", "12", "1", "1", "0.075", "0.625", "1", "0", "0"],
    }[entrypoint] : views[entrypoint];
    return result ? route.fulfill({ json: { ok: true, response_json: { result } } }) : route.continue();
  });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 0 executed fills", { timeout: 15000 });
  const modules = page.locator("#module-grid");
  const basket = modules.getByRole("button", { name: /n3x/i });
  await expect(basket).toContainText("0.875 N3X");
  await expect(basket).toContainText("Basket 0.25 USDT / 0.125 USDC / 0.5 KUSD");
  const farm = modules.getByRole("button", { name: /Farms/i });
  await expect(farm).toContainText("Yielding");
  await expect(farm).toContainText("0.75 LP");
  await expect(farm).toContainText(`${tick} XOR`);
  await expect(farm).toContainText("9,007,199,254,740,993.25 XOR");
  await expect(page.locator("#module-radar")).toContainText("0.75 staked");
  const sale = modules.getByRole("button", { name: /Launchpad/i });
  await expect(sale).toContainText("Raised 0.75 / 0.9");
  await expect(sale).toContainText("Sold 0.5");
  await expect(sale).toContainText("Claimed 0.125");
  await expect(modules.getByRole("button", { name: /Cover/i })).toContainText("Payout 0.55");
  await expect(modules.getByRole("button", { name: /Options/i })).toContainText("Premium 0.075");
  await expect(modules.getByRole("button", { name: /Batch Auction/i })).toContainText("0.123456 quote");
  await expect(modules.getByRole("button", { name: /RWA/i })).toContainText("1.25 shares · 0.375 NAV");
  await expectNoHorizontalOverflow(page);
});

test("matches raw trader events to product filters and preserves fractional exposures", async ({ page }) => {
  const tick = "0.0000000000000000000000000001";
  const events = [
    ["fixturen3x", "deposit_and_mint", { usdt_in: "0.1", usdc_in: "0.2", kusd_in: tick }],
    ["fixturen3x", "burn_and_redeem", { n3x_amount: "0.375" }],
    ["fixturefarms", "stake", { amount: "9007199254740993.25" }],
    ["fixturelaunchpad", "contribute_recorded", { payment_amount: "0.11", sale_amount: "0.22" }],
    ["fixtureoptfactory", "buy_shout", { notional: "0.33" }],
    ["fixturecover", "register_policy", { policy_id: "27", covered_notional: "0.44", payout_amount: "0.55" }],
    ["fixturerouter", "swap_executed", {
      record_id: "311", input_is_base: "0", amount_in: "0.5", amount_out: "0.4985", min_out: tick,
    }],
  ];
  await page.route("**/api/contracts/rollups/trader/activity?*", async (route) => {
    const catalog = await (await page.request.get(`${fixtureServerUrl}/api/catalog`)).json();
    const contracts = catalog.environments[0].contracts;
    const items = events.map(([address, event_kind, payload], index) => ({
      contract_address: contracts.find((contract) => contract.contract_address.includes(address)).contract_address,
      timestamp_ms: 1700000000000 - index,
      execution_hash_hex: `hash-${index}`,
      event_kind,
      payload,
    }));
    await route.fulfill({ json: { ok: true, response_json: { ok: true, items } } });
  });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("7 recent product actions", { timeout: 15000 });
  const activity = page.locator("#activity-body");
  await expect(activity).toContainText("0.3000000000000000000000000001 basket in");
  await expect(activity).toContainText(`0.1 USDT · 0.2 USDC · ${tick} KUSD`);
  await expect(activity).toContainText("0.375 N3X");
  await expect(activity).toContainText("9,007,199,254,740,993.25");
  await expect(activity).toContainText("0.11 pay · 0.22 sale");
  await expect(activity).toContainText("Contributed to sale");
  await expect(activity).toContainText("0.33 notional");
  await expect(activity).toContainText("Sold quote");
  await expect(activity).toContainText("0.5 USDT → 0.4985 XOR");
  await expect(activity).toContainText(`Fill #311 · Min out ${tick} XOR`);
  await page.locator("#activity-filter-bar").getByRole("button", { name: /Cover/i }).click();
  await expect(activity.locator("tr")).toHaveCount(1);
  await expect(activity).toContainText("0.44 covered · 0.55 payout");
  await expect(activity).toContainText("Policy #27");
  await expect(activity).toContainText("hash-5");
});

test("scopes the exact XOR identity guard to canonical Taira", async ({ page }) => {
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");

  await mockTairaCatalog(page);

  const xorDefinitionRoute = "**/api/assets/definitions/xor%23universal?*";
  await Promise.all([page.waitForResponse(xorDefinitionRoute), page.reload()]);
  await expect(page.locator("#status-banner")).toContainText(
    "Base Taira XOR must resolve to its exact permanent asset definition with scale 9.",
  );

  await page.route(xorDefinitionRoute, async (route) => {
    await route.fulfill({
      status: 200,
      contentType: "application/json",
      body: JSON.stringify({
        ok: true,
        response_json: {
          id: TAIRA_XOR_ASSET_DEFINITION_ID,
          alias: "xor#universal",
          spec: { scale: 9 },
          alias_binding: {
            alias: "xor#universal",
            status: "permanent",
            bound_at_ms: 1,
          },
        },
      }),
    });
  });

  await Promise.all([page.waitForResponse(xorDefinitionRoute), page.reload()]);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
});

test("keeps the action submit reachable in the 1280px cockpit", async ({ page }) => {
  await page.setViewportSize({ width: 1280, height: 720 });
  await page.goto(fixtureServerUrl);

  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  expect(await workspaceColumnCount(page)).toBe(3);
  await expect(page.locator("#trade-submit")).toBeInViewport();
  await page.locator("#trade-submit").click();
  await expect(page.locator("#signed-confirmation-dialog")).toBeVisible();
  await page.locator("#signed-confirmation-dialog").getByRole("button", { name: "Cancel", exact: true }).click();
  await expect(page.locator("#trade-result")).toContainText("Cancelled before submission");
});

test("requires two cover slots to arm a policy and observe a breach", async ({ page }) => {
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await page.locator("#module-grid").getByRole("button", { name: /Cover/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "register_policy"');
  const term = page.getByLabel("Term (slots)");
  const submit = page.locator("#trade-submit");
  await page.getByLabel("Breach Duration (slots)").fill("1");
  await term.fill("1");
  await expect(submit).toBeDisabled();
  await expect(submit).toHaveAttribute("title", "Term (slots) must be at least 2.");
  await term.fill("2");
  await expect(submit).toBeEnabled();
  await expect(page.locator("#trade-preview")).toContainText('"term_slots": "2"');
  await expect(page.locator("#trade-preview")).toContainText('"breach_duration_slots": "1"');
});

test("bounds trader inputs by fractional digits and signed 512-bit mantissa", async ({ page }) => {
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  const limit = 1n << 511n;
  const scaled = (mantissa) => String(mantissa).replace(/(\d{28})$/, ".$1");
  const submit = page.locator("#trade-submit");
  const preview = page.locator("#trade-preview");
  await page.locator("#module-grid").getByRole("button", { name: /Cover/i }).click();
  for (const [label, key] of [["Upper Bound", "upper_bound"], ["Payout Amount", "payout_amount"]]) {
    const input = page.getByLabel(label);
    await input.fill(`0.${"0".repeat(28)}1`);
    await expect(submit).toBeDisabled();
    await expect(submit).toHaveAttribute("title", /28 fractional digits/);
    await input.fill(scaled(limit));
    await expect(submit).toBeDisabled();
    await expect(submit).toHaveAttribute("title", /512-bit/);
    await input.fill(scaled(limit - 1n));
    await expect(submit).toBeEnabled();
    await expect(preview).toContainText(`"${key}": "${scaled(limit - 1n)}"`);
  }
  await page.locator("#module-grid").getByRole("button", { name: /Perps/i }).click();
  const size = page.getByLabel("Signed Size");
  for (const invalid of [limit, -limit - 1n]) {
    await size.fill(String(invalid));
    await expect(submit).toBeDisabled();
    await expect(submit).toHaveAttribute("title", /512-bit/);
  }
  for (const valid of [limit - 1n, -limit]) {
    await size.fill(String(valid));
    await expect(submit).toBeEnabled();
    await expect(preview).toContainText(`"size": "${valid}"`);
  }
});

test("does not submit or confirm invalid trader mutations", async ({ page }) => {
  const callRequests = [];
  await page.route("**/api/call", async (route) => {
    callRequests.push(JSON.parse(route.request().postData() || "{}"));
    await route.continue();
  });

  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");

  await page.locator("#trade-gas-limit-input").fill("0");
  await expect(page.locator("#trade-submit")).toBeDisabled();
  await expect(page.locator("#trade-submit")).toHaveAttribute("title", "Gas limit must be a positive integer.");
  await expect(page.locator("#trade-validation")).toHaveText("Gas limit must be a positive integer.");
  await expect(page.locator("#signed-confirmation-dialog")).toBeHidden();
  expect(callRequests).toHaveLength(0);

  await page.locator("#trade-gas-limit-input").fill("123.5");
  await expect(page.locator("#trade-submit")).toBeDisabled();
  await expect(page.locator("#trade-submit")).toHaveAttribute("title", "Gas limit must be a positive integer.");
  await page.locator("#trade-gas-limit-input").fill("50000001");
  await expect(page.locator("#trade-submit")).toBeDisabled();
  await expect(page.locator("#trade-submit")).toHaveAttribute("title", "Gas limit must not exceed 50000000.");
  await page.locator("#trade-gas-limit-input").fill("50000000");
  await expect(page.locator("#trade-submit")).toBeEnabled();
  await page.locator("#trade-gas-limit-input").fill("");
  await expect(page.locator("#trade-submit")).toBeEnabled();
  await expect(page.locator("#trade-preview")).toContainText('"gas_limit": "auto"');

  await page.locator("#trade-gas-limit-input").fill("100000");
  await page.getByLabel("Spend Base Amount").fill("0.1234567891");
  await expect(page.locator("#trade-submit")).toBeDisabled();
  await expect(page.locator("#trade-submit")).toHaveAttribute(
    "title",
    "Spend Base Amount exceeds the current XOR scale of 9 fractional digits.",
  );

  await page.getByLabel("Spend Base Amount").fill("0.123456789");
  await page.getByLabel("Minimum Quote Out").fill("0.1234567");
  await expect(page.locator("#trade-submit")).toBeDisabled();
  await expect(page.locator("#trade-submit")).toHaveAttribute(
    "title",
    "Minimum Quote Out exceeds the current USDT scale of 6 fractional digits.",
  );

  await page.getByLabel("Spend Base Amount").fill("0.5000");
  await page.getByLabel("Minimum Quote Out").fill("0.40");
  await expect(page.locator("#trade-preview")).toContainText('"amount_in": "0.5"');
  await expect(page.locator("#trade-preview")).toContainText('"min_out": "0.4"');
  await expect(page.locator("#trade-submit")).toBeEnabled();
  await page.locator("#trade-submit").click();
  await expect(page.locator("#signed-confirmation-dialog")).toBeVisible();
  await page.keyboard.press("Escape");
  await expect(page.locator("#signed-confirmation-dialog")).toBeHidden();
  await expect(page.locator("#trade-result")).toContainText("Cancelled before submission");
  expect(callRequests).toHaveLength(0);
});

test("sanitizes sensitive fields in trader confirmation JSON", async ({ page }) => {
  await page.goto(fixtureServerUrl);

  const sanitizedJson = await page.evaluate(() => JSON.stringify(sanitizeJsonForDisplay({
    amount_in: 90,
    private_key: "snake-secret",
    "private-key": "dash-secret",
    nested: {
      "private key": "space-secret",
      privateKey: "camel-secret",
      secret: "nested-secret",
      mnemonic: "seed words",
      apiKey: "api-key-secret",
      authorization: "bearer-secret",
      password: "password-secret",
      passphrase: "passphrase-secret",
      visible: "safe-visible-value",
    },
  })));

  expect(sanitizedJson).toContain("safe-visible-value");
  expect(sanitizedJson).not.toContain("snake-secret");
  expect(sanitizedJson).not.toContain("dash-secret");
  expect(sanitizedJson).not.toContain("space-secret");
  expect(sanitizedJson).not.toContain("camel-secret");
  expect(sanitizedJson).not.toContain("nested-secret");
  expect(sanitizedJson).not.toContain("seed words");
  expect(sanitizedJson).not.toContain("api-key-secret");
  expect(sanitizedJson).not.toContain("bearer-secret");
  expect(sanitizedJson).not.toContain("password-secret");
  expect(sanitizedJson).not.toContain("passphrase-secret");
});

test("accepts only current proxy status and transaction hash fields", async ({ page }) => {
  await page.goto(fixtureServerUrl);

  const result = await page.evaluate(() => {
    const txHashHex = "ab".repeat(32);
    const errorMessage = (callback) => {
      try {
        callback();
        return null;
      } catch (error) {
        return error instanceof Error ? error.message : String(error);
      }
    };

    return {
      canonicalStatus: requireCurrentPipelineStatusKind({ status_kind: "Queued" }),
      canonicalHash: requireCurrentTransactionHash({ tx_hash_hex: txHashHex }),
      stringStatusError: errorMessage(() => requireCurrentPipelineStatusKind({
        response_json: { status: "Queued" },
      })),
      nestedStatusError: errorMessage(() => requireCurrentPipelineStatusKind({
        response_json: { content: { status: { kind: "Queued" } } },
      })),
      responseHashError: errorMessage(() => requireCurrentTransactionHash({
        response_json: { tx_hash_hex: txHashHex },
      })),
      entrypointHashError: errorMessage(() => requireCurrentTransactionHash({
        entrypoint_hash: txHashHex,
      })),
    };
  });

  expect(result.canonicalStatus).toBe("Queued");
  expect(result.canonicalHash).toBe("ab".repeat(32));
  expect(result.stringStatusError).toContain("current status_kind");
  expect(result.nestedStatusError).toContain("current status_kind");
  expect(result.responseHashError).toContain("current tx_hash_hex");
  expect(result.entrypointHashError).toContain("current tx_hash_hex");
});

function pipelineStatus(hash, kind, source = "state", height = 77, scope = "global") {
  return {
    ok: true, upstream_status: 200, status_scope: scope, status_kind: kind,
    status_resolved_from: source, status_block_height: height,
    response_json: { hash, scope, status: { kind, block_height: height }, resolved_from: source },
  };
}

test("keeps a confirmed receipt through a cancelled review and a pre-submission failure", async ({ page }) => {
  const first = "ae".repeat(32);
  const next = "be".repeat(32);
  let calls = 0;
  const checks = [];
  await page.route("**/api/call", (route) => {
    calls += 1;
    if (calls === 2) return route.fulfill({
      status: 502, json: { ok: false, error_code: "contract_call_simulation_failed", error: "Simulation failed" },
    });
    return route.fulfill({ json: { ok: true, submitted: true, tx_hash_hex: calls === 1 ? first : next } });
  });
  await page.route("**/api/pipeline/transactions/status?*", (route) => {
    const hash = new URL(route.request().url()).searchParams.get("hash");
    checks.push(hash);
    return route.fulfill({ json: pipelineStatus(hash, "Applied") });
  });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await page.locator("#live-toggle").click();
  const result = page.locator("#trade-result");
  const earlier = page.locator("#earlier-trades");
  await submitTraderAction(page);
  await expect(result).toContainText("applied in committed block 77");
  await page.locator("#trade-submit").click();
  await expect(result).toHaveText("Reviewing trade…");
  await expect(earlier).toContainText(first);
  await expect(page.locator("#confirmation-warning")).toBeHidden();
  await page.locator("#signed-confirmation-dialog").getByRole("button", { name: "Cancel", exact: true }).click();
  await expect(result).toContainText("Cancelled before submission");
  await expect(earlier.getByRole("heading", { name: "Earlier transactions" })).toBeVisible();
  await expect(earlier).toContainText(first, { timeout: 5000 });
  await expect(earlier).toContainText("applied in committed block 77");
  expect(calls).toBe(1);
  await submitTraderAction(page);
  await expect(result).toContainText("stopped before submission. Simulation failed");
  await expect(result).toHaveClass(/error/);
  await expect(earlier).toContainText(first);
  await submitTraderAction(page);
  await expect(result).toContainText(next);
  await expect(result).toContainText("applied in committed block 77");
  await expect(earlier).toBeHidden();
  expect(checks).toEqual([first, next]);
  expect(calls).toBe(3);
});

test("shows every unresolved trade at review even after an intervening action and reload", async ({ page }) => {
  const hash = "af".repeat(32);
  let calls = 0;
  let checks = 0;
  await page.route("**/api/call", (route) => {
    calls += 1;
    if (calls === 2) return route.abort();
    return route.fulfill({ json: { ok: true, submitted: true, tx_hash_hex: hash } });
  });
  await page.route("**/api/pipeline/transactions/status?*", (route) => {
    checks += 1;
    return route.abort();
  });
  await page.setViewportSize({ width: 360, height: 720 });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await submitTraderAction(page);
  await expect(page.locator("#trade-result")).toContainText("Status unavailable");
  await page.locator("#trade-mode-bar").getByRole("button", { name: "Sell Quote" }).click();
  await submitTraderAction(page);
  await expect(page.locator("#trade-result")).toContainText("No verified hash received");
  await page.reload();
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await page.locator("#trade-submit").click();
  const warning = page.locator("#confirmation-warning");
  await expect(warning).toContainText(hash, { timeout: 5000 });
  await expect(warning).toContainText("Buy Quote");
  await expect(warning).toContainText("Sell Quote submission has no verified hash");
  await expectNoHorizontalOverflow(page);
  await page.locator("#signed-confirmation-dialog").getByRole("button", { name: "Cancel", exact: true }).click();
  expect(calls).toBe(2);
  expect(checks).toBe(1);
});

test("times out stalled status reads and retries only the original trade hash", async ({ page }) => {
  const hash = "be".repeat(32);
  let calls = 0;
  const checks = [];
  const stalled = [];
  await page.clock.install();
  await page.route("**/api/call", (route) => {
    calls += 1;
    return route.fulfill({ json: { ok: true, submitted: true, tx_hash_hex: hash } });
  });
  await page.route("**/api/pipeline/transactions/status?*", (route) => {
    checks.push(new URL(route.request().url()).searchParams.get("hash"));
    if (checks.length <= 2) {
      stalled.push(route);
      return;
    }
    return route.fulfill({ json: pipelineStatus(hash, "Applied") });
  });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await page.locator("#live-toggle").click();
  await submitTraderAction(page);
  const result = page.locator("#trade-result");
  const retry = result.getByRole("button", { name: "Check status" });
  for (let index = 1; index <= 2; index++) {
    await expect.poll(() => checks.length).toBe(index);
    await expect(result).toContainText("Checking global status");
    await expect(retry).toBeDisabled();
    await page.clock.fastForward(46_000);
    await expect(result).toContainText("Status check timed out", { timeout: 5000 });
    await expect(result).toContainText(hash);
    await expect(retry).toBeEnabled();
    await retry.click();
  }
  await expect(result).toContainText("applied in committed block 77");
  for (const route of stalled) {
    await route.fulfill({ json: pipelineStatus(hash, "Rejected") });
  }
  await expect(result).toContainText("applied in committed block 77");
  expect(checks).toEqual([hash, hash, hash]);
  expect(calls).toBe(1);
});

test("abandons a slow status read after switching accounts and keeps the hash available", async ({ page }) => {
  const hash = "ed".repeat(32);
  let calls = 0;
  let checks = 0;
  let stale;
  await page.route("**/api/call", (route) => {
    calls += 1;
    return route.fulfill({ json: { ok: true, submitted: true, tx_hash_hex: hash } });
  });
  await page.route("**/api/pipeline/transactions/status?*", (route) => {
    if (++checks === 1) {
      stale = route;
      return;
    }
    return route.fulfill({ json: pipelineStatus(hash, "Expired") });
  });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await page.locator("#live-toggle").click();
  const account = page.locator("#authority-input");
  const original = await account.inputValue();
  const result = page.locator("#trade-result");
  await submitTraderAction(page);
  await expect.poll(() => checks).toBe(1);
  await account.fill("other-authority");
  await expect(result).not.toContainText(hash);
  await account.fill(original);
  await expect(result).toContainText(hash);
  const retry = result.getByRole("button", { name: "Check status" });
  await expect(retry).toBeEnabled({ timeout: 5000 });
  await stale.fulfill({ json: pipelineStatus(hash, "Applied") });
  await retry.click();
  await expect(result).toContainText("expired");
  expect(checks).toBe(2);
  expect(calls).toBe(1);
});

test("retains an accepted trade after poll failure and checks only matching global state", async ({ page }) => {
  const hash = "ca".repeat(32);
  let calls = 0;
  const checks = [];
  const statuses = [
    { ok: false, upstream_status: 404, status_kind: "NotFound", status_scope: "global" },
    { ...pipelineStatus(hash, "Applied"), ok: false },
    pipelineStatus("fa".repeat(32), "Applied"),
    pipelineStatus(hash, "Rejected", "state", 77, "local"),
    pipelineStatus(hash, "Approved"),
    pipelineStatus(hash, "Committed"),
    pipelineStatus(hash, "Applied", "cache"),
    pipelineStatus(hash, "Applied", "state", 0),
    pipelineStatus(hash, "Applied"),
  ];
  await page.route("**/api/call", async (route) => {
    calls += 1;
    await route.fulfill({ json: { ok: true, submitted: true, tx_hash_hex: hash } });
  });
  await page.route("**/api/pipeline/transactions/status?*", async (route) => {
    checks.push(Object.fromEntries(new URL(route.request().url()).searchParams));
    const json = statuses.shift();
    await route.fulfill({ json, status: checks.length === 2 ? 502 : 200 });
  });
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  const authority = await page.locator("#authority-input").inputValue();
  const environment = await page.locator("#environment-select").inputValue();
  await submitTraderAction(page);
  const result = page.locator("#trade-result");
  await expect(result).toContainText(hash);
  await page.locator("#trade-gas-limit-input").fill("2000000");
  await expect(page.locator("#trade-submit")).toBeDisabled();
  await expect(result).toContainText("Status unavailable");
  await expectNoHorizontalOverflow(page);
  await page.locator("#trade-submit").click();
  await expect(page.locator("#confirmation-warning")).toContainText(hash);
  await page.locator("#signed-confirmation-dialog").getByRole("button", { name: "Cancel", exact: true }).click();
  await expect(result).toContainText("Cancelled before submission");
  await expect(result).toContainText(hash);
  await page.reload();
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await expect(result).toContainText(hash);
  await page.locator("#authority-input").fill("other-wallet");
  await expect(result).not.toContainText(hash);
  await page.locator("#authority-input").fill(authority);
  const retry = result.getByRole("button", { name: "Check status" });
  for (let index = 3; index <= 9; index += 1) {
    await retry.click();
    await expect.poll(() => checks.length).toBe(index);
    if (index < 9) {
      await expect(retry).toBeVisible();
      await expect(result).not.toHaveClass(/success|error/);
    }
  }
  await expect(result).toHaveClass(/success/);
  await expect(result).toContainText(hash);
  await expect(result).toContainText("applied in committed block 77");
  await expect(retry).toBeHidden();
  expect(calls).toBe(1);
  expect(checks).toEqual(Array(9).fill({ environment, hash, scope: "global" }));
});

test("keeps a pending trade usable and warns before reload when this tab cannot save it", async ({ page }) => {
  const hash = "dc".repeat(32);
  let calls = 0;
  let checks = 0;
  await page.route("**/api/call", (route) => {
    calls += 1;
    return route.fulfill({ json: { ok: true, submitted: true, tx_hash_hex: hash } });
  });
  await page.route("**/api/pipeline/transactions/status?*", (route) => {
    checks += 1;
    return checks === 1 ? route.abort() : route.fulfill({ json: pipelineStatus(hash, "Applied") });
  });
  await page.setViewportSize({ width: 360, height: 672 });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await page.evaluate(() => {
    const setItem = Storage.prototype.setItem;
    Storage.prototype.setItem = function (key, value) {
      if (key === "soraswap.trader.pendingTrades.v1") throw new DOMException("Full", "QuotaExceededError");
      return setItem.call(this, key, value);
    };
  });
  await submitTraderAction(page);
  const result = page.locator("#trade-result");
  const warning = page.locator("#trade-storage-warning");
  await expect(result).toContainText("Status unavailable");
  await expect(result).toContainText(hash);
  await expect(warning).toContainText("Copy the hash before reloading");
  await expect(page.locator("#clear-trader-warning")).toBeVisible();
  await expect(page.locator("#clear-trader-state")).toHaveAccessibleDescription(/removes pending reminders/);
  await expectNoHorizontalOverflow(page);
  await page.locator("#trade-submit").click();
  await expect(page.locator("#confirmation-warning")).toContainText(hash);
  await page.getByRole("button", { name: "Cancel", exact: true }).click();
  await expect(warning).toBeVisible();
  await result.getByRole("button", { name: "Check status" }).click();
  await expect(result).toContainText("applied in committed block 77");
  await expect(warning).toBeHidden();
  await expect(page.locator("#clear-trader-warning")).toBeHidden();
  await expect(page.locator("#clear-trader-state")).toHaveAccessibleDescription("");
  expect(calls).toBe(1);
  expect(checks).toBe(2);
});

test("explains hashless recovery and unsuccessful clearing when tab storage is denied", async ({ page }) => {
  let calls = 0;
  await page.addInitScript(() => {
    Object.defineProperty(window, "sessionStorage", {
      get() { throw new DOMException("Blocked", "SecurityError"); },
    });
  });
  await page.route("**/api/call", (route) => {
    calls += 1;
    return route.abort();
  });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  const warning = page.locator("#trade-storage-warning");
  await expect(warning).toContainText("could not load trade reminders");
  await submitTraderAction(page);
  await expect(page.locator("#trade-result")).toContainText("No verified hash received");
  await expect(warning).toContainText("Note the action and time before reloading");
  await page.locator("#clear-trader-state").click();
  await expect(page.locator("#status-banner")).toContainText("Could not clear saved trade reminders");
  await expect(warning).toContainText("may return on reload");
  expect(calls).toBe(1);
});

test("keeps both pending trade hashes through reload and rechecks each without submitting", async ({ page }) => {
  const hashes = ["a1".repeat(32), "b2".repeat(32)];
  let calls = 0;
  const checks = [];
  await page.route("**/api/call", async (route) => {
    await route.fulfill({ json: { ok: true, submitted: true, tx_hash_hex: hashes[calls++] } });
  });
  await page.route("**/api/pipeline/transactions/status?*", async (route) => {
    const hash = new URL(route.request().url()).searchParams.get("hash");
    checks.push(hash);
    if (checks.length <= 2) await route.abort();
    else await route.fulfill({ json: pipelineStatus(hash, hash === hashes[0] ? "Applied" : "Expired") });
  });
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  const latest = page.locator("#trade-result");
  const earlier = page.locator("#earlier-trades");
  for (const hash of hashes) {
    await submitTraderAction(page);
    await expect(latest).toContainText(hash);
    await expect(latest).toContainText("Status unavailable");
  }
  await expect(earlier).toContainText(hashes[0]);
  await page.evaluate(() => {
    const key = "soraswap.trader.pendingTrades.v1";
    const entries = JSON.parse(sessionStorage.getItem(key));
    Object.assign(entries[0].receipt, {
      attempted: false, label: "Trade confirmed", outcome: { kind: "Applied", blockHeight: 41 },
    });
    sessionStorage.setItem(key, JSON.stringify(entries));
  });
  await page.reload();
  await expect(earlier).toContainText(hashes[0]);
  await expect(earlier).not.toContainText("Trade confirmed");
  await expect(latest).toContainText(hashes[1]);
  for (const card of [earlier, latest]) {
    await expect(card).toContainText("Restored hash");
    await expect(card).toContainText("submission unconfirmed");
  }
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await page.locator("#live-toggle").click();
  const failCatalog = (route) => route.abort();
  await page.route("**/api/catalog", failCatalog);
  await page.locator("#refresh-workspace").click();
  await expect(page.locator("#status-banner")).toContainText("Retaining the last complete workspace");
  for (const card of [earlier, latest]) {
    await expect(card).toContainText("Refresh the deployment catalog before checking status");
    await expect(card.getByRole("button", { name: "Check status" })).toBeDisabled();
  }
  expect(checks).toEqual(hashes);
  await page.unroute("**/api/catalog", failCatalog);
  await page.locator("#refresh-workspace").click();
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await expectNoHorizontalOverflow(page);
  // An applied trade refreshes the account. Another receipt remains checkable
  // while that read is pending, but the ticket must wait for fresh positions.
  let accountRefresh;
  await page.route("**/api/contracts/rollups/trader/account?*", (route) => {
    accountRefresh = route;
  }, { times: 1 });
  await earlier.getByRole("button", { name: "Check status" }).click();
  await expect(earlier).toContainText("applied in committed block 77");
  await expect.poll(() => Boolean(accountRefresh)).toBe(true);
  await expect(page.locator("#trade-submit")).toBeDisabled();
  await latest.getByRole("button", { name: "Check status" }).click();
  await expect(latest).toContainText("expired");
  await accountRefresh.continue();
  await expect(page.locator("#trade-submit")).toBeEnabled();
  expect(checks).toEqual([...hashes, ...hashes]);
  expect(calls).toBe(2);
  expect(await page.evaluate(() => sessionStorage.getItem("soraswap.trader.pendingTrades.v1"))).toBeNull();
});

test("recovers a missing trader response after reload without replaying or polling a hashless call", async ({ page }) => {
  let calls = 0;
  const checks = [];
  await page.route("**/api/call", async (route) => {
    calls += 1;
    await route.abort();
  });
  await page.route("**/api/pipeline/transactions/status?*", async (route) => {
    checks.push(route.request().url());
    await route.abort();
  });
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  const authority = await page.locator("#authority-input").inputValue();
  await page.getByLabel("Spend Base Amount").fill("123.654");
  await submitTraderAction(page);
  const result = page.locator("#trade-result");
  await expect(result).toContainText("No verified hash received");
  const pending = await page.evaluate(() => sessionStorage.getItem("soraswap.trader.pendingTrades.v1"));
  expect(pending).not.toContain("123.654");
  expect(JSON.parse(pending)[0].receipt).toEqual({ label: expect.any(String), startedAtMs: expect.any(Number) });
  await page.reload();
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await expect(result).toContainText("submission unconfirmed");
  await expect(result.getByRole("button", { name: "Check status" })).toHaveCount(0);
  await expectNoHorizontalOverflow(page);
  await page.locator("#trade-submit").click();
  await expect(page.locator("#confirmation-warning")).toContainText("submission has no verified hash");
  await page.locator("#signed-confirmation-dialog").getByRole("button", { name: "Cancel", exact: true }).click();
  await page.locator("#authority-input").fill("other-wallet");
  await expect(result).not.toContainText("submission unconfirmed");
  await page.locator("#authority-input").fill(authority);
  await result.getByRole("button", { name: "Dismiss after checking activity" }).click();
  await expect(result).toContainText("No transaction was cancelled");
  expect(await page.evaluate(() => sessionStorage.getItem("soraswap.trader.pendingTrades.v1"))).toBeNull();
  expect(checks).toEqual([]);
  expect(calls).toBe(1);
});

test("clears a trader attempt when the proxy explicitly fails before submission", async ({ page }) => {
  await page.route("**/api/call", (route) => route.fulfill({
    status: 502, json: { ok: false, error_code: "contract_call_simulation_failed", error: "Simulation failed" },
  }));
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await submitTraderAction(page);
  await expect(page.locator("#trade-result")).toContainText("stopped before submission. Simulation failed");
  expect(await page.evaluate(() => sessionStorage.getItem("soraswap.trader.pendingTrades.v1"))).toBeNull();
});

test("never repeats a delayed dispatch or restores a cleared trader receipt", async ({ page }) => {
  let release;
  const blocked = new Promise((resolve) => { release = resolve; });
  const hash = "fd".repeat(32);
  let calls = 0;
  const checks = [];
  await page.route("**/api/call", async (route) => {
    calls += 1;
    await blocked;
    await route.fulfill({ json: { ok: true, submitted: true, tx_hash_hex: hash } });
  });
  await page.route("**/api/pipeline/transactions/status?*", async (route) => {
    checks.push(route.request().url());
    await route.fulfill({ json: pipelineStatus(hash, "Applied") });
  });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await submitTraderAction(page);
  await expect.poll(() => calls).toBe(1);
  const pending = await page.evaluate(() => sessionStorage.getItem("soraswap.trader.pendingTrades.v1"));
  expect(JSON.parse(pending)[0].receipt).toEqual({ label: expect.any(String), startedAtMs: expect.any(Number) });
  await page.locator("#trade-gas-limit-input").fill("2000000");
  await expect(page.locator("#trade-submit")).toBeDisabled();
  await page.locator("#clear-trader-state").click();
  const completed = page.waitForResponse("**/api/call");
  release();
  await completed;
  await expect(page.locator("#trade-result")).not.toContainText(hash);
  expect(await page.evaluate(() => sessionStorage.getItem("soraswap.trader.pendingTrades.v1"))).toBeNull();
  expect(checks).toHaveLength(0);
  expect(calls).toBe(1);
});

for (const outcome of ["Rejected", "Expired"]) {
  test(`checks the locally verified attempted trade after interruption and handles ${outcome}`, async ({ page }) => {
    const hash = "af".repeat(32);
    let calls = 0;
    const checks = [];
    await page.route("**/api/call", async (route) => {
      calls += 1;
      await route.fulfill({ status: 502, json: {
        ok: false, attempted_tx_hash: hash, tx_hash_hex: "bd".repeat(32), error: "Lost admission response",
      } });
    });
    await page.route("**/api/pipeline/transactions/status?*", async (route) => {
      checks.push(new URL(route.request().url()).searchParams.get("hash"));
      if (checks.length === 1) await route.abort();
      else await route.fulfill({ json: pipelineStatus(hash, outcome) });
    });
    await page.goto(fixtureServerUrl);
    await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
    await submitTraderAction(page);
    const result = page.locator("#trade-result");
    await expect(result).toContainText("submission unconfirmed");
    await expect(result).toContainText(hash);
    await result.getByRole("button", { name: "Check status" }).click();
    await expect(result).toHaveClass(/error/);
    await expect(result).toContainText(outcome.toLowerCase());
    await expect(result).toContainText(hash);
    expect(checks).toEqual([hash, hash]);
    expect(calls).toBe(1);
  });
}

test("reports a failed preference removal while still clearing the other trader keys", async ({ page }) => {
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await page.locator("#live-toggle").click();
  await page.evaluate((blocked) => {
    const remove = Storage.prototype.removeItem;
    Storage.prototype.removeItem = function (key) {
      if (key === blocked) throw new DOMException("Blocked", "SecurityError");
      return remove.call(this, key);
    };
  }, AUTHORITY_BY_ENVIRONMENT_KEY);
  await page.locator("#clear-trader-state").click();
  await expect(page.locator("#status-banner")).toContainText("Could not clear every saved trader preference");
  await expect(page.locator("#trade-result")).toContainText("No trade receipt to display");
  expect(await readLocalStorageJson(page, AUTHORITY_BY_ENVIRONMENT_KEY)).not.toBeNull();
  expect(await readLocalStorageJson(page, LIVE_MODE_ENABLED_KEY)).toBeNull();
  expect(await readLocalStorageJson(page, SELECTED_ENVIRONMENT_KEY)).toBeNull();
});

test("clears browser-local trader preferences in one action", async ({ page }) => {
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");

  const environmentName = await page.locator("#environment-select").inputValue();
  const authority = "i105clear_trader_state@universal";
  const amount = page.getByLabel("Spend Base Amount");
  const gas = page.locator("#trade-gas-limit-input");
  await amount.fill("870");
  await gas.fill("3800000");
  await page.locator("#authority-input").fill(authority);
  await expect(amount).toHaveValue("100");
  await expect(gas).toHaveValue("1500000");
  await expect.poll(() => readLocalStorageJson(page, AUTHORITY_BY_ENVIRONMENT_KEY)).toEqual({
    [environmentName]: authority,
  });
  await expect.poll(() => readLocalStorageJson(page, SELECTED_ENVIRONMENT_KEY)).toBe(environmentName);

  await page.locator("#live-toggle").click();
  await expect(page.locator("#live-status")).toHaveText("Paused");
  await expect.poll(() => readLocalStorageJson(page, LIVE_MODE_ENABLED_KEY)).toBe(false);

  await amount.fill("260");
  await gas.fill("2700000");
  await page.locator("#clear-trader-state").click();

  await expect(page.locator("#status-banner")).toContainText("Cleared browser-local trader state.");
  await expect(page.locator("#authority-input")).toHaveValue("");
  await expect(amount).toHaveValue("100");
  await expect(gas).toHaveValue("1500000");
  await expect(page.locator("#trade-submit")).toBeDisabled();
  await expect(page.locator("#trade-submit")).toHaveAttribute(
    "title",
    "Enter an authority to load trader state and submit actions.",
  );
  await expect(page.locator("#recent-fills")).toContainText("No fills loaded yet.");
  await expect(page.locator("#live-toggle")).toHaveText("Pause Live");

  await expect.poll(() => readLocalStorageItems(page, [
    SELECTED_ENVIRONMENT_KEY,
    AUTHORITY_BY_ENVIRONMENT_KEY,
    LIVE_MODE_ENABLED_KEY,
  ])).toEqual({
    [SELECTED_ENVIRONMENT_KEY]: null,
    [AUTHORITY_BY_ENVIRONMENT_KEY]: null,
    [LIVE_MODE_ENABLED_KEY]: null,
  });
});

test("renders capped large history windows without layout overflow", async ({ page }) => {
  const started = await startFixtureServer({
    env: {
      SORASWAP_TRADER_FIXTURE_EXTRA_FILLS: "180",
    },
  });
  const requests = [];
  page.on("request", (request) => {
    const requestUrl = new URL(request.url());
    if (requestUrl.pathname.startsWith("/api/contracts/rollups/")) {
      requests.push({
        path: requestUrl.pathname,
        query: Object.fromEntries(requestUrl.searchParams.entries()),
      });
    }
  });

  try {
    await page.setViewportSize({ width: 1440, height: 900 });
    await page.goto(started.metadata.url);

    await expect(page.locator("#status-banner")).toContainText("Loaded 120 executed fills");
    await expect(page.locator("#history-count")).toHaveText("120");
    await expect(page.locator("#recent-fills .fill-card")).toHaveCount(6);
    await expect(page.locator("#journal-body tr")).toHaveCount(120);
    await expect(page.locator("#activity-body tr")).toHaveCount(28);
    await expect(page.locator("#chart-empty")).toBeHidden();
    await expectNoHorizontalOverflow(page);

    const queryFor = (path) => requests.find((request) => request.path === path)?.query || {};
    expect(queryFor("/api/contracts/rollups/trader/account")).toEqual({
      authority: "i105fixturetrader@universal",
      environment: "fixture",
    });
    expect(queryFor("/api/contracts/rollups/swaps/fills").limit).toBe("120");
    expect(queryFor("/api/contracts/rollups/swaps/candles")).toMatchObject({
      bucket_secs: "900",
      limit: "96",
    });
    expect(queryFor("/api/contracts/rollups/trader/activity").limit).toBe("28");
  } finally {
    await stopFixtureServer(started.child);
  }
});

test("previews a perps funding claim with only the exact position ID", async ({ page }) => {
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills", { timeout: 15000 });
  await page.locator("#module-grid").getByRole("button", { name: /Perps/i }).click();
  await page.locator("#trade-mode-bar").getByRole("button", { name: "Claim Funding" }).click();
  await expect(page.locator("#trade-fields")).toContainText("owner of a closed or liquidated position");
  const position = page.getByLabel("Position ID");
  const submit = page.locator("#trade-submit");
  await expect(submit).toBeDisabled();
  for (const invalid of ["0", "-1", "7.5"]) {
    await position.fill(invalid);
    await expect(submit).toBeDisabled();
  }
  await position.fill("9007199254740993");
  await expect(submit).toBeEnabled();
  const preview = JSON.parse(await page.locator("#trade-preview").innerText());
  expect(preview.entrypoint).toBe("claim_funding_owed");
  expect(preview.contract_address).toContain("fixtureperps");
  expect(preview.payload).toEqual({ position_id: "9007199254740993" });
});

test("renders the trader cockpit and submits a routed swap through the real Python server", async ({ page }) => {
  // This flow submits a full sequence of actions across products.
  test.slow();
  // Payouts use the Python server's state records. Mock the remaining sale views.
  const launchpadViews = await mockLaunchpadViews(page);
  const callRequests = [];
  const submitAndCheckReceipt = async () => {
    const index = callRequests.length;
    const { entrypoint } = JSON.parse(await page.locator("#trade-preview").textContent());
    await submitTraderAction(page);
    await expect.poll(() => callRequests.length).toBe(index + 1);
    expect(callRequests[index].entrypoint).toBe(entrypoint);
    await expect(page.locator("#trade-result")).toContainText("committed");
  };
  await page.route("**/api/call", async (route) => {
    callRequests.push(JSON.parse(route.request().postData() || "{}"));
    await route.continue();
  });
  await page.goto(fixtureServerUrl);

  await expect(page.locator("#status-banner")).toContainText("Loaded 3 executed fills");
  await expect(page.locator("#live-status")).toHaveText("Live");
  await expect(page.locator("#router-contract-label")).toContainText("dlmm.dlmm_router");
  await expect(page.locator("#router-call-access")).toContainText("Enabled");
  await expect(page.locator("#pair-symbol")).toContainText("XOR / USDT");
  await expect(page.locator("#history-head")).toHaveText("4");
  await expect(page.locator("#history-count")).toHaveText("3");
  await expect(page.locator("#recent-fills")).toContainText("Bought");
  await expect(page.locator("#recent-fills")).toContainText("Sold");
  await expect(page.locator("#module-radar")).toContainText("n3x");
  await expect(page.locator("#module-radar")).toContainText("Perps");
  await expect(page.locator("#module-grid")).toContainText("Batch Auction");
  await expect(page.locator("#module-grid")).toContainText("Launchpad");
  await expect(page.locator("#module-grid")).toContainText("Options");
  await expect(page.locator("#module-grid")).toContainText("Cover");
  await expect(page.locator("#module-grid")).toContainText("Intents");
  await expect(page.locator("#module-grid")).toContainText("Vaults");
  await expect(page.locator("#module-grid")).toContainText("Escrow");
  await expect(page.locator("#module-grid")).toContainText("Operators");
  await expect(page.locator("#module-grid")).toContainText("Margin");
  await expect(page.locator("#module-grid")).toContainText("RWA");
  await expect(page.locator("#module-grid")).toContainText("DLMM Hooks");
  await expect(page.locator("#journal-body")).toContainText("Buy Quote");
  await expect(page.locator("#journal-body")).toContainText("Sell Quote");
  await expect(page.locator("#activity-body")).toContainText("Minted n3x");
  await expect(page.locator("#activity-body")).toContainText("Opened perp");
  await expect(page.locator("#activity-body")).toContainText("Bought quote");
  await expect(page.locator("#focus-title")).toHaveText("Swaps");
  await expect(page.locator("#metric-avg-entry")).not.toHaveText("-");
  await expect(page.locator("#metric-total-pnl")).not.toHaveText("-");
  await expect(page.locator("#chart-empty")).toBeHidden();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "route_swap"');
  await expect(page.locator("#module-grid")).not.toContainText("T+");

  await page.locator("#module-grid").getByRole("button", { name: /Perps/i }).click();
  await expect(page.locator("#focus-title")).toHaveText("Perps");
  await expect(page.locator("#focus-feed")).toContainText("Opened perp");
  await expect(page.locator("#trade-title")).toHaveText("Perps Rails");
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "open_position"');
  await expect(page.locator("#trade-preview")).toContainText('"requested_leverage_bps": "40000"');
  await expect(page.locator("#trade-preview")).not.toContainText('"position_id"');
  await page.getByLabel("Signed Size").fill("-520");
  await expect(page.locator("#trade-preview")).toContainText('"size": "-520"');
  await expect(page.locator("#trade-submit")).toBeEnabled();
  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Modify$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "modify_position"');
  await expect(page.locator("#trade-preview")).toContainText('"position_id": "7"');
  await expect(page.locator("#trade-preview")).toContainText('"requested_leverage_bps": "40000"');
  await page.getByLabel("Signed Size Delta").fill("-40");
  await page.getByLabel("Signed Margin Delta").fill("-10");
  await expect(page.locator("#trade-submit")).toBeEnabled();
  await expect(page.locator("#activity-body")).toContainText("Opened perp");
  await expect(page.locator("#activity-body")).not.toContainText("Minted n3x");

  await page.locator("#activity-filter-bar").getByRole("button", { name: /All products/i }).click();
  await expect(page.locator("#activity-body")).toContainText("Minted n3x");
  await expect(page.locator("#activity-body")).toContainText("Opened perp");

  await page.locator("#module-grid").getByRole("button", { name: /Swaps/i }).click();
  await expect(page.locator("#trade-title")).toHaveText("Route Swap");
  await page.getByLabel("Spend Base Amount").fill("90.123456");
  await page.getByLabel("Minimum Quote Out").fill("80");
  await page.locator("#trade-submit").click();
  await expect(page.locator("#signed-confirmation-dialog")).toBeVisible();
  await expect(page.locator("#signed-confirmation-dialog")).toContainText("fixture");
  await expect(page.locator("#signed-confirmation-dialog")).toContainText("route_swap");
  await page.locator("#signed-confirmation-dialog").getByRole("button", { name: "Cancel", exact: true }).click();
  await expect(page.locator("#trade-result")).toContainText("Cancelled before submission");
  expect(callRequests).toHaveLength(0);

  await submitTraderAction(page);
  await expect.poll(() => callRequests.length).toBe(1);
  expect(callRequests[0].payload).toEqual({
    amount_in: "90.123456",
    input_is_base: "1",
    min_out: "80",
  });

  await expect(page.locator("#trade-result")).toContainText("committed");
  await expect(page.locator("#status-banner")).toContainText("Loaded 4 executed fills");
  await expect(page.locator("#history-head")).toHaveText("5");
  await expect(page.locator("#history-count")).toHaveText("4");
  await expect(page.locator("#recent-fills")).toContainText("Bought 83.123456 USDT");
  await expect(page.locator("#journal-body")).toContainText("83.123456 USDT");
  await expect(page.locator("#activity-body")).toContainText("90.123456 XOR → 83.123456 USDT");
  await expect(page.locator("#activity-body")).toContainText("Fill #5 · Min out 80 USDT");

  await page.locator("#module-grid").getByRole("button", { name: /Batch Auction/i }).click();
  await expect(page.locator("#trade-title")).toHaveText("Epoch Auction");
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "submit_order"');
  await expect(page.locator("#trade-preview")).toContainText('"side": "1"');
  await submitAndCheckReceipt();
  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Settle$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "settle_order"');

  await page.locator("#module-grid").getByRole("button", { name: /^n3x/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "deposit_and_mint"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ usdt_in: "3334", usdc_in: "3333", kusd_in: "3333" });

  await page.locator("#module-grid").getByRole("button", { name: /Launchpad/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "contribute_recorded"');
  await page.getByLabel("Payment Amount").fill("259.995");
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ sale: "seed-alpha", allocation: "alloc-alpha", payment_amount: "259.995" });
  await expect(page.locator("#trade-result .contribution-reference code")).toHaveText("alloc-alpha");

  launchpadViews.mirror_allocation = ["1", "259.995", "173.33", "0", "0"];
  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Claim$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "claim_allocation"');
  await expect(page.locator("#trade-preview")).toContainText('"allocation": "alloc-alpha"');
  await expect(page.locator("#trade-preview")).not.toContainText('"sale"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ allocation: "alloc-alpha" });
  await expect(page.locator("#trade-result .contribution-reference")).toHaveCount(0);

  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Close Due$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "close_due_sale"');
  // Advance to the mocked sale's first claim block for both checks.
  await page.route("**/api/status/blocks?*", (route) => route.fulfill({
    json: { ok: true, block_height: 5000 },
  }), { times: 2 });
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ sale: "seed-alpha" });

  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Refund$/i }).click();
  launchpadViews.mirror_allocation = ["1", "90", "60", "0", "0"];
  await page.getByLabel("Allocation", { exact: true }).fill("alloc-refund");
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "refund_allocation"');
  await expect(page.locator("#trade-preview")).toContainText('"allocation": "alloc-refund"');
  await expect(page.locator("#trade-preview")).not.toContainText('"sale"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ allocation: "alloc-refund" });

  await page.locator("#module-grid").getByRole("button", { name: /Options/i }).click();
  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Write$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "fund_series_collateral"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ series_id: "12", amount: "1000" });

  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Buy Shout$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "buy_shout"');
  await expect(page.locator("#trade-preview")).not.toContainText('"position_id"');
  await expect(page.locator("#trade-preview")).not.toContainText('"premium_paid"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ series_id: "12", notional: "220" });

  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Exercise Shout$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "exercise_shout_position"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ position_id: "77" });

  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Settle Expired$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "settle_expired_position"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ position_id: "77" });

  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Withdraw Collateral$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "withdraw_series_collateral"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ series_id: "12", amount: "100" });

  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Close Series$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "close_series"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ series_id: "12" });

  await page.locator("#module-grid").getByRole("button", { name: /Cover/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "register_policy"');
  await expect(page.locator("#trade-preview")).not.toContainText('"policy_id"');
  await expect(page.locator("#trade-preview")).not.toContainText('"monitoring_window_slots"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({
    lower_bound: "9000",
    upper_bound: "11000",
    payout_amount: "260",
    term_slots: "7200",
    breach_duration_slots: "10",
    required_observations: "2",
    covered_notional: "1100",
    premium_paid: "32",
  });

  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Claim$/i }).click();
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ policy_id: "5" });

  await page.locator("#module-grid").getByRole("button", { name: /Intents/i }).click();
  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Fill$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "fill_intent"');
  await submitAndCheckReceipt();

  await page.locator("#module-grid").getByRole("button", { name: /Vaults/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "deposit"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ vault_id: "n3x-savings", amount: "250" });
  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Redeem$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "request_redeem"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ vault_id: "n3x-savings", request_id: "redeem-1", shares: "40" });
  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Claim$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "claim_redeem"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ request_id: "redeem-1" });

  await page.locator("#module-grid").getByRole("button", { name: /Escrow/i }).click();
  await expect(page.locator("#trade-title")).toHaveText("Conditional Escrow");
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "open_escrow"');
  await submitAndCheckReceipt();
  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Accept$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "accept_escrow"');
  await submitAndCheckReceipt();

  await page.locator("#module-grid").getByRole("button", { name: /Operators/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "bond"');
  await submitAndCheckReceipt();

  await page.locator("#module-grid").getByRole("button", { name: /^Margin/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "deposit_collateral"');
  await submitAndCheckReceipt();
  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Approve$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "approve_exposure"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ market_id: "perps-btc", account_key: "alice", max_exposure: "300" });

  await page.locator("#module-grid").getByRole("button", { name: /RWA/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "issue_lot"');
  await submitAndCheckReceipt();
  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Redeem$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "request_redemption"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({
    market_id: "tbill-1", redemption_id: "r-1", shares: "250", min_payout: "25250",
  });

  await page.locator("#module-grid").getByRole("button", { name: /DLMM Hooks/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "place_limit_order"');
  // The fixture chain is far above height 1. The start slot follows the committed height read
  // through `/api/status/blocks`: 12 blocks past it.
  const chainHeightResponse = page.waitForResponse((response) => response.url().includes("/api/status/blocks"));
  await page.locator("#trade-mode-bar").getByRole("button", { name: /^TWAMM$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "schedule_twamm"');
  const chainHeight = (await (await chainHeightResponse).json()).block_height;
  expect(chainHeight).toBeGreaterThan(4200);
  const startSlotInput = page.locator("#trade-fields label").filter({ hasText: "Start Slot" }).locator("input");
  await expect(startSlotInput).toHaveValue(String(chainHeight + 12));
  await startSlotInput.fill(String(chainHeight));
  await expect(page.locator("#trade-submit")).toBeDisabled();
  await expect(page.locator("#trade-submit")).toHaveAttribute(
    "title",
    `Start Slot must be after the current height ${chainHeight}: the order starts at or after the block that includes it.`,
  );
  await startSlotInput.fill(String(chainHeight + 12));
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({
    order_id: "twamm-1",
    input_is_base: "1",
    total_in: "1000",
    slice_in: "100",
    min_total_out: "950",
    interval_slots: "2",
    start_slot: String(chainHeight + 12),
  });
  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Claim TWAMM$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "claim_twamm"');
  await page.locator("#trade-mode-bar").getByRole("button", { name: /^Remove Stale$/i }).click();
  await expect(page.locator("#trade-preview")).toContainText('"entrypoint": "remove_stale_twamm"');
  await submitAndCheckReceipt();
  expect(callRequests.at(-1).payload).toEqual({ order_id: "twamm-1" });
});

test("reads every chart point by keyboard, keeps the reading open and marks only later fills", async ({ page }) => {
  // Earlier tests add swaps to the shared fixture. Show its first fills only.
  let shown = 2;
  await page.route("**/api/contracts/rollups/**", async (route) => {
    const response = await route.fetch();
    const json = await response.json();
    const rollup = json.response_json;
    const { pathname } = new URL(route.request().url());
    if (pathname.endsWith("/swaps/fills")) {
      rollup.items = rollup.items.sort((left, right) => left.recordId - right.recordId).slice(0, shown).reverse();
    } else if (pathname.endsWith("/swaps/candles")) {
      rollup.items = [];
    } else if (pathname.endsWith("/trader/account")) {
      rollup.fillCount = shown;
    }
    await route.fulfill({ response, json });
  });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText("Loaded 2 executed fills");
  const tip = page.locator("#chart-tip");
  await expect(tip).toBeHidden();
  await page.locator("#chart-frame").focus();
  await page.keyboard.press("ArrowRight");
  await expect(tip).toContainText("98 USDT");
  await expect(tip).toContainText("1.0204 XOR");
  await expect(page.locator(".fill-card.fresh")).toHaveCount(0);

  shown = 3;
  await page.evaluate(() => refreshWorkspace({ reloadCatalog: false }));
  await expect(page.locator(".fill-card")).toHaveCount(3);
  await expect(page.locator(".fill-card.fresh")).toHaveCount(1);
  await expect(tip).toBeVisible();
  await expect(tip).toContainText("98 USDT");

  await page.keyboard.press("ArrowRight");
  await page.keyboard.press("ArrowRight");
  await expect(tip).toContainText("Sold");
  await expect(tip).toContainText("1.1333 XOR");
  await page.keyboard.press("Escape");
  await expect(tip).toBeHidden();

  // Marks run left to right in the order the fills happened.
  const marks = await page.locator(".chart-fill").evaluateAll((items) => items.map((item) => Number(item.getAttribute("cx"))));
  expect(new Set(marks).size).toBe(3);
  expect(marks).toEqual([...marks].sort((left, right) => left - right));
});

for (const [width, height] of [[1280, 720], [390, 844]]) {
  test(`keeps Pause Live under the pointer when the press itself starts a refresh at ${width}px`, async ({ page }) => {
    await page.setViewportSize({ width, height });
    await page.goto(fixtureServerUrl);
    const banner = page.locator("#status-banner");
    await expect(banner).toContainText("Loaded");
    await page.locator("#authority-input").fill("i105a@universal");
    const toggle = page.locator("#live-toggle");
    await toggle.scrollIntoViewIfNeeded();
    const before = await toggle.boundingBox();
    await page.mouse.move(before.x + before.width / 2, before.y + before.height / 2);
    // Leaving the authority field commits it, which replaces the status text mid-press.
    await page.mouse.down();
    await expect(banner).toContainText("Loaded 0 executed fills");
    const after = await toggle.boundingBox();
    await page.mouse.up();
    await expect(page.locator("#live-status")).toHaveText("Paused");
    expect(Math.abs(after.y - before.y)).toBeLessThan(4);
  });
}

test("keeps trading usable without 3D and with motion switched off", async ({ page }) => {
  await page.addInitScript(() => {
    const getContext = HTMLCanvasElement.prototype.getContext;
    HTMLCanvasElement.prototype.getContext = function (type, ...options) {
      return type === "webgl2" ? null : getContext.call(this, type, ...options);
    };
  });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText(/Loaded \d+ executed fills/);
  await expect(page.locator(".chart-fill").first()).toBeVisible();
  await expect(page.locator("#chart-scene")).toBeHidden();
  await expect(page.locator("#module-grid .module-card")).toHaveCount(15);

  const motion = page.getByRole("button", { name: "Motion", exact: true });
  await expect(motion).toHaveAttribute("aria-pressed", "true");
  await motion.click();
  await expect(motion).toHaveAttribute("aria-pressed", "false");
  expect(await page.evaluate(() => document.getAnimations().length)).toBe(0);
  await page.locator("#trade-submit").click();
  await expect(page.locator("#signed-confirmation-dialog")).toBeVisible();
  await page.keyboard.press("Escape");
  await expect(page.locator("#trade-result")).toContainText("Cancelled before submission");
});

test("reaches the last product in the left rail without scrolling the page", async ({ page }) => {
  await page.setViewportSize({ width: 1280, height: 720 });
  await page.goto(fixtureServerUrl);
  await expect(page.locator("#status-banner")).toContainText(/Loaded \d+ executed fills/);
  const last = page.locator("#module-radar .radar-row").last();
  await last.scrollIntoViewIfNeeded();
  await last.click();
  await expect(page.locator("#focus-title")).toHaveText("DLMM Hooks");
  await expect(page.locator("#trade-kicker")).toHaveText("DLMM Hooks");
  expect(await page.evaluate(() => window.scrollY)).toBe(0);
});
